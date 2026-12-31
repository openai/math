module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Theater
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Source
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Install

/-!
# Theater with a prescribed archive
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel BX
open scoped PF.PrimeCentral

def BoundTheater [HaveSun] (C : GField → ℝ) : Prop :=
  ∀ (B : Base) [B.Valid] κ, B.R.EC κ →
  ∀ [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    (T : PlaceTower) u
    {s : OC.Scale} {d : OC.Realization s B} (I : ∀ p, OC.PrimeAct d p),
    (∀ p, (I p).Law T) →
    let b : Archive B := fun p => install (I p)
    b.Valid ∧
    ∀ E, Initial E →
    ∃ (A : Base) (_ : A.Regular) (_ : Full A.R)
        (m : Map B.R A.R) (h : B.Preserves A m)
        (a : Archive A) (P : Roll A T C u (.wide E)),
      m.Strong ∧ Trimmed A.R ∧ A.R.SizeLE κ ∧
      a.Valid ∧ Archive.Across h b a ∧ P.Valid a.marking E

class HaveBoundTheater : Prop where
  bound [HaveSun] : ∃ C, (∀ F, 0 ≤ C F) ∧ BoundTheater C

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
