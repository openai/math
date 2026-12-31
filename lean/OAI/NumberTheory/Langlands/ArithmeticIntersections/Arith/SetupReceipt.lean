module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SetupFlag
public import OAI.NumberTheory.Langlands.Search.Receipt
import OAI.NumberTheory.Langlands.Row.GenericMetric

/-!
# Receipt on a neutral dimension-one arithmetic row
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Search

variable {R : Arith} [HaveSun] [Full R] {V : Type} {p : V → R.Place} {A : Row R.B}

theorem setup_receipt [LMS.JTheory.{0}] (h : (R.setup p).StrongTheory)
    (ha : A.bdl.Neutral) (hd : A.dim = 1) :
    Receipt (R.setup p) A.bdl.degree A.toScore where
  neutral := R.neutral_degree ha
  mass := (Sb.rk_top _).trans hd
  zero := A.toScore_zero
  dist_eq x y := (Row.dist_toScore x y).trans (by rw [hd, Real.sqrt_one, one_mul])
  surj := A.toScore.surjective
  law x := by
    simpa [hd] using A.diffLaw_toScore x 0
  cone := (h.degrees ha).cone
  good := (h.degrees ha).good
  head u x hx := by
    have : x = A.ofScore (.ind u) := A.toScore.injective (hx.trans (Row.toScore_ofScore _).symm)
    rw [this]
    change _ = -R.rowCost _
    rw [rowCost_ind, hd, inv_one, EReal.coe_one, one_mul, neg_neg]
    rfl
  flag := setup_flag h ha

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
