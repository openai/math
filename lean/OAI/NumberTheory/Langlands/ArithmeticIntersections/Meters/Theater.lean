module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Roll
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Across
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Paint
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Theater: statement before selection

A finite measured-prime realization in the small form used for BX.
Joint includes literal motions of the archive.

Larger version and F/T supplements in other modules.
Closure target `haveTheater`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Reel BX

/-- The finite measured-prime realization works with constant function `C`. -/
def Theater [HaveSun] (C : GField → ℝ) : Prop :=
  ∀ (B : Base) [B.Valid] κ, B.R.EC κ →
  ∀ T u, ∃ b : Archive B, b.Valid ∧
  ∀ E, Initial E →
  ∃ (A : Base) (_ : A.Regular) (_ : Full A.R)
      (m : Map B.R A.R) (h : B.Preserves A m)
      (a : Archive A) (P : Roll A T C u (.wide E)),
    m.Strong ∧ Trimmed A.R ∧ A.R.SizeLE κ ∧
    a.Valid ∧ Archive.Across h b a ∧ P.Valid a.marking E

class HaveTheater : Prop where
  theater [HaveSun] : ∃ C, (∀ F, 0 ≤ C F) ∧ Theater C

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
