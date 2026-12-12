module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ProgramDepth
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.HodgeDetectors
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Cost bounds for geometric detectors and filtration gauges
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport HodgeMetric GrowthBounds Period
open OAI.NumberTheory.Transcendence.Groups (FI)

variable {i : FI} (X : AffineSystem i)
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι] {B : BoundaryPair E ι}

variable (j : Pass X.H B.D)
variable {n : Type} [DecidableEq n] [Fintype n]

def region : Set B.D.Mark := j.lift '' {s | X.Here s}

/-- Chosen flag gauge at a point. -/
structure BoundedGauge (d q : ℕ) (W : PeriodVariation B n) (y : B.D.Mark)
    (g : Matrix n n B.A) (e : n → ℤ) : Prop where
  adapts : W.Adapts g e
  unit : IsUnit (g.map (faceVal B y))
  allowance : HeightBound.withinBound .two q g
  programBounds (r s) : ProgramBounds X j d (g r s)
  grade (r) : (e r).natAbs ≤ d

variable [DecidableEq ι] [Tangent.Current] {b : NearbyMark B}

/-- A detector at width `m` with cost at most `d`. -/
structure BoundedDetector (G : VariationBase B) (u t : ι)
    (m d : ℕ) {W : PeriodVariation B n} {c : BoundaryVariation b W}
    (p : (c.panel.pull j).Map X.V) : Prop where
  cp : G.center none = 1
  one (x) : B.face.coord (j.pt x) u = 1
  finds : HodgeTest m G u t p
  rank : Fintype.card n ≤ d
  weight : W.w.natAbs ≤ d
  ell : W.pairing.L ≤ d
  betti : HeightBound.withinBound .two d p.β
  loops (l) : l ∈ G.loops → HeightBound.withinBound .two d (W.betti G.cp G.cp l)
  deRham (r s) : p.dR r s ∈ coordinateStage X d
  form (i r s) : ProgramBounds X j d (W.ω i r s)
  pol (r s) : ProgramBounds X j d (W.J r s)
  coords (i : ι) : j.ψ (B.face.X i) ∈ coordinateStage X d
  bulk : ∃ l ≤ d, ∀ s, HodgeMetric.bulk B (j.lift s) ≤ (2 + ‖X.place s‖)^l
  cuspEstimate : ∃ k ≤ d, ∃ q ≤ d,
    CuspEstimate (region X j) c q k ∧
    ∀ y, ∃ g e, BoundedGauge X j d q W y g e
  precise : m = 0 → ∃ k ≤ d, Precise (region X j) c k
