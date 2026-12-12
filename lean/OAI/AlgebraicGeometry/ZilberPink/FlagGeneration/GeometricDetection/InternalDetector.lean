module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorData
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.TangentPlots

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Internal detectors with standard bounds
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

section
variable [M : World] [Arith M]

abbrev InternalDetector (X : InternalSystem) {n : Ix} (Y : EstimateFamily n) := ★(DetectorData X Y)

abbrev PlotFamily (S : Scale) (X : InternalSystem) := Derivation ℚ S.K S.K → ★(Plot X.X.H)

structure TangentStage (S : Scale) (X : InternalSystem) (s : Head X) (v : S.Pick → Jump X) (g : PlotFamily S X) : Prop where
  stage : Availability.Stage S X s v
  listen : TangentPlots X s S.K g

namespace InternalDetector

variable {X : InternalSystem} {n : Ix} {Y : EstimateFamily n} (w : InternalDetector X Y)

abbrev pass (s : Head X) : Y.Mark := ☆(w.pass s)
abbrev give (v : Jump X) : Y.Step := ☆(w.give v)

inductive SatisfiesBounds (m d : ℕ) (s : Head X) : Prop where
  | mk (k : ★ℕ) (std : Standard k)
      (satisfiesBounds : ☆(w.SatisfiesBounds ⬡((m:★ℕ)) ⬡((d:★ℕ)) k s))

end InternalDetector

inductive InternalFamily (X : InternalSystem) : Prop where
  | mk (d : ℕ → ℕ)
      (bounded_detectors : ∀ m s, ∃ (n : Ix) (Y : EstimateFamily n) (w : InternalDetector X Y), w.SatisfiesBounds m (d m) s)

end
