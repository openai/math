module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking.Returns
public import OAI.NumberTheory.Langlands.Base.Regular

/-! # Seed condition for BX

Concretely provided by F/T with literal archives as companions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

variable [HaveSun] {B : Base}

/-- Sufficient condition for selection joint with a companion marking. -/
structure Recipe (T : PlaceTower) (C : GField → ℝ) (u : Basis) (b : Marking B) : Prop where
  exhausts : b.Exhausts
  finite (E : Set Nat.Primes) (h : Initial E) :
    ∃ (A : Base) (_ : A.Regular) (_ : Full A.R)
      (a : Marking A) (P : Roll A T C u (.wide E)),
      a.Returns b ∧ P.Valid a E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
