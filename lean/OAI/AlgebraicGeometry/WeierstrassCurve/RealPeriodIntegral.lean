module

public import OAI.AlgebraicGeometry.WeierstrassCurve.CompleteSquare
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The real period in Weierstrass coordinates

Integrate the absolute value of `dx / (2y + a₁x + a₃)` over all the
real branches. This includes every connected component of the real
curve. A vertical tangent contributes zero at its x coordinate.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.WeierstrassCurve

open OAI.AlgebraicGeometry _root_.WeierstrassCurve

open MeasureTheory

variable (W : WeierstrassCurve ℝ)

/-- The y coordinates of the real points above `x`. -/
abbrev RealFiber (x : ℝ) := {y : ℝ // W.toAffine.Equation x y}

/-- Sum the absolute Weierstrass differential over one fiber. At a vertical
tangent the summand is zero by convention. -/
def omegaDensity (x : ℝ) : ℝ :=
  ∑' y : W.RealFiber x, |W.omegaDenom x y.val|⁻¹

/-- The integral of the absolute Weierstrass differential. -/
def omegaIntegral : ℝ := ∫ x, W.omegaDensity x ∂volume

end OAI.AlgebraicGeometry.WeierstrassCurve

end
