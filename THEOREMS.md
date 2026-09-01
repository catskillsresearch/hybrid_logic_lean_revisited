# Principal theorem index

## Palomar headline

- `CompletenessTheorem` — `Hybrid/Completeness.lean`

  Strong completeness for hybrid logic `L(∀)`: for a nonempty nominal set,
  semantic consequence implies the existence of a Hilbert derivation. This is
  the propositional wrapper around the proof-producing `Completeness`
  definition and closes the final completeness hole in Alex Oltean's
  [`hybrid_logic_lean`](https://github.com/alexoltean61/hybrid_logic_lean).

## Inherited headline

- `Soundness` — `Hybrid/Soundness.lean`

  Syntactic consequence implies semantic consequence. This theorem was already
  present in Oltean's original project and is not claimed here as newly proved.

## Completed supporting construction

The final theorem depends on repaired or completed results across:

- `Hybrid/Tautology.lean`
- `Hybrid/Substitutions.lean`
- `Hybrid/RenameBound.lean`
- `Hybrid/FormCountable.lean`
- `Hybrid/Lindenbaum.lean`
- `Hybrid/LanguageExtension.lean`
- `Hybrid/ExistenceLemma.lean`
- `Hybrid/CompletedModel.lean`
- `Hybrid/Completeness.lean`

The original versions of these modules contained `sorry` or `admit`
placeholders. The revisited `Hybrid/` tree is sorry-free.
