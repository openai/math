module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CohomBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Capacity

/-! Riemann–Roch property for a cohomology datum. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open CategoryTheory.Langlands

open scoped Ac ENNReal
open ArithmeticIntersections

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith} {i : TFun H R.C} {t : CohomTape H}

/-- The capacity and Euler characteristic formulas. -/
structure RR (c : Cohom i t) : Prop where
  finite0 : ∀ w X, Prolongation.length H (c.H0 w X) ≠ ∞
  finite1 : ∀ w X, Prolongation.length H (c.H1 w X) ≠ ∞
  capacity : ∀ w X, (Prolongation.length H (c.H0 w X)).toReal = R.capacity w X
  chi : ∀ w X, (Prolongation.length H (c.H0 w X)).toReal -
    (Prolongation.length H (c.H1 w X)).toReal = R.chi w X

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
