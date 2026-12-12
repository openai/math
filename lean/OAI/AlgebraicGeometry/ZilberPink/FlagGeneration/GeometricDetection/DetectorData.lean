module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.BoundedDetector
public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcInput

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# A geometric detector at a marked point
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open GrowthBounds

structure DetectorData (X : SystemData) {n : FI} (Y : HodgeEstimate n.α) where
  j : Pass X.X.H Y.hall
  π : (Y.c.panel.pull j).Map X.X.V
  u : Y.ι
  t : Y.ι
  [dec : DecidableEq Y.ι]

namespace DetectorData

variable {X : SystemData} {n : FI} {Y : HodgeEstimate n.α} (w : DetectorData X Y)

abbrev pass (s : X.X.H.Mark) : Y.hall.Mark := w.j.lift s

abbrev give (v : EmbeddingReturn X.X.H) : EmbeddingReturn Y.hall := v.pass w.j

/-- Detector data of cost at most `d` with a uniform overhead `k`. -/
structure SatisfiesBounds (m d k : ℕ) (s : X.X.H.Mark) : Prop where
  boundedDetector : letI := w.dec; BoundedDetector X.X w.j Y.G w.u w.t m d w.π
  boundedGauge : BoundedGauge X.X w.j d Y.q Y.V (w.pass s) Y.g Y.e
  good : Y.Good d
  region_eq : Y.S = region X.X w.j
  card : Fintype.card Y.ι ≤ k
  flower : Y.flower.Ready (max d k)
  pins (z : ℂ) : Y.flower.Pin z → ∃ a ∈ coordinateStage X.X k, X.X.H.eval s a = z

end DetectorData

def BoundedFamily (X : SystemData) (m d k : ℕ) : Prop :=
  ∀ s, ∃ (n : FI) (Y : HodgeEstimate n.α) (w : DetectorData X Y),
    w.SatisfiesBounds m d k s
