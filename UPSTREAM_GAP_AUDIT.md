# Upstream completeness-gap audit

Comparison baseline:

- Original: [`alexoltean61/hybrid_logic_lean`](https://github.com/alexoltean61/hybrid_logic_lean),
  commit `5ce7b680763fd7fed1404f294478757bb52dea18`
- Revisited: `catskillsresearch/hybrid_logic_lean_revisited`

## Structural comparison

Both repositories have the same 16 files under `Hybrid/`:

`Form`, `Substitutions`, `Tautology`, `Proof`, `Truth`, `ListUtils`,
`ProofUtils`, `Soundness`, `RenameBound`, `FormCountable`, `Lindenbaum`,
`LanguageExtension`, `ExistenceLemma`, `CompletedModel`, `Completeness`, and
`Util`.

This makes them architectural continuations of the same formalization, but not
line-for-line copies differing only at one theorem. Porting, proof repair, and
replacement of brittle encodings changed supporting code throughout the tree.

## Original unresolved occurrences

The comparison baseline contains 41 active named declarations with
`sorry` or `admit` across nine modules. Two additional abandoned declarations
with holes occur inside a commented-out `ExistenceLemma` block.

| Original module | Active hole-bearing declarations |
|---|---:|
| `Hybrid/Tautology.lean` | 13 |
| `Hybrid/Substitutions.lean` | 9 |
| `Hybrid/ProofUtils.lean` | 1 |
| `Hybrid/RenameBound.lean` | 3 |
| `Hybrid/FormCountable.lean` | 3 |
| `Hybrid/Lindenbaum.lean` | 2 |
| `Hybrid/LanguageExtension.lean` | 8 |
| `Hybrid/ExistenceLemma.lean` | 1 |
| `Hybrid/Completeness.lean` | 1 |

The revisited `Hybrid/` tree contains no `sorry` or `admit`.

### Direct same-statement closures

- `Tautology`: `hs_taut`, `neg_intro`, `conj_intro`,
  `conj_intro_hs`, `iff_intro`, `iff_elim_l`, `iff_elim_r`, `iff_rw`,
  `iff_imp`, `disj_intro_l`, `disj_intro_r`, `disj_elim`, and `mp_help`.
- `RenameBound`: `replace_neg` and `replace_bound_depth`.
- `ProofUtils`: `iff_subst` (changed from `theorem` to a proof-producing
  definition, with the same result type).
- `FormCountable`: `prime_2_3`, `guns`, and `of_brixton`.
- `ExistenceLemma`: `l313'`.

### Same conclusions with substantial new scaffolding

- `Substitutions`: `bulk_subst_impl`, `list_noms_impl_r`,
  `list_noms_impl_l`, `odd_box`, `odd_bind`, `odd_conj`, and
  `odd_conj_rev`; `List.to_odd` and `List.odd_to` were changed to explicit
  functions.
- `RenameBound.substable_after_replace` now follows from a new `no_bind`
  invariant rather than the abandoned case analysis.
- `LindenbaumWitnessed` and `ExtendedLindenbaumLemma` retain their principal
  statements but use new structural even/odd freshness lemmas.
- The `LanguageExtension.total_*` lemmas retain their mathematical
  conclusions, while `pf_extended` now uses a substantial new
  alien-elimination and syntactic-conservativity layer.

### Architectural replacements

- The commented `Set.list_wit` / `set_family` / `succesor_set` route was
  replaced by the data-carrying `wcond` / `succ_seed` construction and
  `diamond_succ_mcs`.
- `CompletedModel` had no direct holes in the upstream file, but required
  extensive rewiring to consume the completed successor construction and
  establish `TruthLemma`.

## Exact headline-statement comparison

Oltean's final placeholder was:

```lean
theorem Completeness :
  ∀ (Γ : Set (Form N)) (φ : Form N), Γ ⊨ φ → Γ ⊢ φ
```

The checked revisited construction is:

```lean
noncomputable def Completeness (hN : N.Nonempty) :
  ∀ (Γ : Set (Form N)) (φ : Form N), Γ ⊨ φ → Γ ⊢ φ
```

Palomar compares the propositional wrapper:

```lean
theorem CompletenessTheorem (hN : N.Nonempty) :
  ∀ (Γ : Set (Form N)) (φ : Form N),
    Γ ⊨ φ → Nonempty (Γ ⊢ φ)
```

Thus the revisited work closes the implemented completeness construction for
nonempty nominal types. It does not literally prove Oltean's broader
placeholder for an empty nominal type. The `Nonempty` around derivability in
the Palomar wrapper reflects that `Γ ⊢ φ` is a Type of proof objects rather
than a proposition.

## Attribution boundary

Inherited from Oltean:

- syntax and substitution framework;
- Kripke semantics;
- Hilbert proof system;
- soundness;
- the principal completeness architecture and substantial scaffolding.

Contributed by the revisited work:

- migration from the 2023 nightly through current Lean/mathlib;
- checked replacements for the 41 active unresolved declarations;
- repaired structural freshness, language-extension, Lindenbaum, and
  witnessed-successor machinery;
- assembly of the qualified final completeness result.

Detailed mathematical and per-lemma discussion appears in `arxiv.md`.
