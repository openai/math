module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR

/-!
# Package of kernel and cokernel estimates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation

open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t}

structure Upper (c : Cohom i t) : Prop where
  h0 : ∀ w X, length H (c.H0 w X) ≤ ENNReal.ofReal (R.capacity w X)
  h1 : ∀ w X, length H (c.H1 w X) ≤ ENNReal.ofReal (R.capacity w X - R.chi w X)

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
