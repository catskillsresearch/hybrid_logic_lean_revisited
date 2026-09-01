# Provenance and attribution

`hybrid_logic_lean_revisited` continues Alex Oltean's Lean project
[`hybrid_logic_lean`](https://github.com/alexoltean61/hybrid_logic_lean).
The local comparison baseline is upstream commit
`5ce7b680763fd7fed1404f294478757bb52dea18`.
Oltean's repository formalized the syntax, substitutions, Kripke semantics,
Hilbert proof system, and soundness theorem for hybrid logic `L(∀)`, and
provided substantial scaffolding toward completeness.

The checked-out upstream development contains 41 active declarations with
`sorry`/`admit` across nine modules: `Tautology`, `Substitutions`, `ProofUtils`,
`RenameBound`, `FormCountable`, `Lindenbaum`, `LanguageExtension`,
`ExistenceLemma`, and `Completeness`. They cover supporting tautologies and
substitution lemmas, bound-variable renaming, language extension and
conservativity, countability, the extended Lindenbaum construction, the
witnessed-successor existence construction, and the final completeness proof.
Two additional abandoned declarations with holes occur inside commented-out
`ExistenceLemma` scaffolding. This repository ports the development to Lean
4.33.1 and replaces all active holes with checked terms. Its Palomar headline is
`CompletenessTheorem`, the propositional form of the completed result
`Γ ⊨ φ → Γ ⊢ φ` under an explicit `N.Nonempty` hypothesis. Oltean's final
placeholder stated completeness without that hypothesis; the current proof
therefore closes the implemented construction for nonempty nominal types
rather than silently claiming an exact statement match.

The two repositories are intentionally close continuations of the same code
base and retain the same 16-module core architecture. They are not
line-for-line identical: migration, replacement of brittle encodings, and the
supporting proofs required substantial edits throughout that core. Inherited
declarations and proof architecture remain Oltean's work; the claim here is
the migration, repairs, and completed proofs—not an independent
reimplementation or authorship of the original formalization.

The mathematical construction follows Patrick Blackburn and Miroslava
Tzakova, “Hybrid Completeness,” *Logic Journal of the IGPL*
6(4):625–650, 1998. The structural fresh-name suggestion using a disjoint sum
`N ⊕ ℕ` is attributed to Bud Mishra. Detailed proof history and credit appear
in `arxiv.md` and `NOTICE`.

The upstream repository was published without an explicit license. Rights in
the inherited code remain with Alex Oltean. New separable work is offered
under Apache-2.0 as described in `LICENSE` and `NOTICE`.

Lean code and packaging were produced with AI assistance under Lars Warren
Ericson's direction and review. The human author retains responsibility for
the mathematical claims and submitted artifact.
