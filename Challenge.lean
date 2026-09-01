/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson.
-/
import Mathlib

/-!
# Hybrid logic L(∀): Palomar statement of record

This Mathlib-only module records the strong completeness claim completed in
`hybrid_logic_lean_revisited`. Alex Oltean's original project
<https://github.com/alexoltean61/hybrid_logic_lean> formalized the syntax,
semantics, proof system, and soundness, but left completeness and its supporting
construction unfinished. The completed theorem makes the construction's
nonempty-nominal hypothesis explicit.

The `sorry`s are deliberate Palomar challenge holes. `Solution.lean` imports
the sorry-free development.
-/

structure PROP where
  letter : Nat
deriving DecidableEq, Repr

structure SVAR where
  letter : Nat
deriving DecidableEq, Repr

structure NOM (N : Set ℕ) where
  letter : N
deriving DecidableEq, Repr

inductive Form (N : Set ℕ) where
  | bttm : Form N
  | prop : PROP → Form N
  | svar : SVAR → Form N
  | nom : NOM N → Form N
  | impl : Form N → Form N → Form N
  | box : Form N → Form N
  | bind : SVAR → Form N → Form N
deriving DecidableEq, Repr

/-- Semantic consequence in Oltean's Kripke semantics. -/
def Entails {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) : Prop := by
  sorry

/-- Derivability from a set in Oltean's Hilbert system. -/
def SyntacticConsequence {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) : Type := by
  sorry

/-- Strong completeness for hybrid logic `L(∀)`. -/
theorem CompletenessTheorem {N : Set ℕ} (hN : N.Nonempty) :
    ∀ (Γ : Set (Form N)) (φ : Form N),
      Entails Γ φ → Nonempty (SyntacticConsequence Γ φ) := by
  sorry
