module

public import OAI.NumberTheory.Langlands.Mean.Integral
public import OAI.NumberTheory.Langlands.UFrame.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Loeb convention at both sampling levels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open _root_.MeasureTheory Filter
open scoped Topology

theorem loeb_extends {I : Type*} {U : UFrame I} [U.CI] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Mean (X i)} {ν : ∀ i, Measure (X i)}
    [∀ i, IsProbabilityMeasure (ν i)] (h : ∀ i, (μ i).Extends (ν i))
    (s : ∀ i, Set (X i)) (hs : ∀ i, NullMeasurableSet (s i) (ν i)) :
    Tendsto (fun i => (ν i).real (s i)) U.f
      (𝓝 ((U.loeb μ).real (U.internalSet s))) := by
  refine (U.tendsto_loeb_real μ s).congr (fun i => ?_)
  unfold Mean.mass
  rw [h i _ ((HasBound.const _).indicator _) (aemeasurable_const.indicator₀ (hs i)),
    integral_indicator₀ (hs i)]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
