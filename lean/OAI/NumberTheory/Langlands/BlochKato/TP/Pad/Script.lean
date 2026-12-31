module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Expr

/-! # Letter requirements on the infinite axes -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

/-- Script requirements.

On the n-th display the charges are restricted to the displayed axes.
Only equations whose letters all have level ≤ n are required.
For example one can take as letter level a number of axes sufficient
to display that letter. -/
structure Script (P : Type) [Zero P] where
  T : Type
  charge : T → Cost P
  level : T → ℕ
  eqn : Set (Spec.Word T)

def Script.eqnAt {P : Type} [Zero P] (s : Script P) (n : ℕ) : Set (Spec.Word s.T) :=
  {p | p ∈ s.eqn ∧ ∀ t ∈ p.vars, s.level t ≤ n}

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
