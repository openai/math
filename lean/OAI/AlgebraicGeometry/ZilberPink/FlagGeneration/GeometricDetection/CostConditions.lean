module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.UniformSeeds

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Uniform estimates for families of period variations
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric GrowthBounds

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι} {n : ℕ → FI}

/-- Growth bounds and regular filtration gauges of bounded cost.
Together with calibration data these give uniform estimates. -/
structure UniformCost (V : ∀ m, PeriodVariation B (n m)) : Prop where
  shift : ShiftPrices V
  prices : VariationBounds V
  upper : Moderate V
  gauges : BoundExists fun t =>
    ∀ m (x : B.H.Pt), ∃ g e, (V m).Adapts g e ∧ IsUnit (g.map x) ∧
      WithinBound ⟨m,.two⟩ (g,e) t
