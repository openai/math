module

public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Bose measure

Measure used for integrating profiles in the Bose pressure formula.
See the manuscript §8, in particular the section "The Bose measure".
-/

public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real MeasureTheory
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

/-- We use a 3D radial density whose projection onto a coordinate axis agrees
with the target marginal density `g : x ↦ 1 / (4 t² sinh²(x/(2t)))`. Specifically
`kernel t r = -g'(r)/(2πr)` for `r > 0`, `t > 0`. -/
@[expose] def kernel (t r : ℝ) : ℝ :=
  cosh (r / (2 * t)) / (8 * π * t ^ 3 * r * sinh (r / (2 * t)) ^ 3)

/-- Associated density for projection onto the plane (integrate out last coordinate). -/
@[expose] def density (t : ℝ) (p : Plane) : ENNReal :=
  ∫⁻ z : ℝ, ENNReal.ofReal (kernel t (√(‖p‖ ^ 2 + z ^ 2)))

end BoseMeasure

/-- Bose integration measure at scale `t > 0`. This is `νₜ` in the manuscript,
in particular `bose 1` corresponds to `ν`. Defined to be zero for nonpositive scales. -/
def bose (t : ℝ) : Measure Plane :=
  if 0 < t then volume.withDensity (BoseMeasure.density t) else 0

theorem BoseMeasure.bose_def {t : ℝ} (ht : 0 < t) :
    bose t = volume.withDensity (BoseMeasure.density t) :=
  ite_eq_left ht

theorem bose_of_nonpos {t : ℝ} (ht : t ≤ 0) : bose t = 0 :=
  ite_eq_right ht.not_gt

end OAI.NumberTheory.ExtendedRiemannHypothesis
