module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Good.CutLaw

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac
open ArithmeticIntersections CategoryTheory.Langlands.Prolongation

variable [Serre.Available.{0}] {R : Arith} {H : Ac.{0}}
  [Abel H] [Measured H] [Tensor H] [TensorMeasured H] [LengthComplete H]
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t} {used : Set Nat.Primes}

theorem RR.len_cut (h : c.RR) (hc : c.Good used)
    {w : ℝ} (hw : 0 < w) {A : H} (S : Sb (i A)) :
    (len H).sb (c.cut hw S) = R.capacity w S.obj := by
  rw [← h.capacity, ← (length H).iso (hc.readCut hw S), length_inc,
    ENNReal.toReal_ofReal ((len H).nonneg _)]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
