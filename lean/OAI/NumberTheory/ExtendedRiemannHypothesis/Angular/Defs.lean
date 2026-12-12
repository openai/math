module
public import OAI.NumberTheory.Transcendence.Tensor.Price
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Two measures on the momentum plane

`angular` (μ) is supported on the unit circle; `radial` (Λ) uses in addition
the distance `r > 0` from the origin with measure `dr/r²`.
Both definitions use the Euclidean `Plane` itself as carrier, to ease writing
integrals and comparing piecewise linear profiles there.
-/

public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

/-- Half arc length on the unit circle in the momentum plane. -/
def angular : Measure Plane :=
  (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val

lemma angular_def :
    angular = (2 : ENNReal)⁻¹ • (volume : Measure Plane).toSphere.map Subtype.val := by
  unfold angular
  rfl

instance : IsFiniteMeasure angular :=
  Measure.smul_finite _ (by simp)

/-- The distance variable's measure in Λ. -/
@[expose] def rayMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioi 0)).withDensity (fun r => ENNReal.ofReal ((r ^ 2)⁻¹))

/-- Λ: half arc length times `dr/r²` in polar coordinates. -/
def radial : Measure Plane :=
  (angular.prod rayMeasure).map (fun x => x.2 • x.1)

lemma radial_def : radial = (angular.prod rayMeasure).map (fun x => x.2 • x.1) := by
  unfold radial
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
