module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Interior.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Switch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Expansion.ExpansionAnchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic

/-!
# Dashboard: stationary and approximate assumptions

`EBase` and `ClosedZone` package conventions for stationary fields and
core widths. `ESeries` gives calendar tickets in E: the local reduced
Einstein equation holds only **approximately**. There is also an
approximate matching condition with the chamber I prototype, in the
radial buffer. In particular it's the
**station in A** for which we require actual vacuum through a margin of
the pre region (this is at the fold for deck compatibility), not the
prototype.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false
noncomputable section

open Set Filter World PDE
open scoped Topology ContDiff Matrix.Norms.Elementwise
open BaseStation ECore

class IBase [BaseStation] : Prop where
  sliced (p : V 4) : rad (sp p) < 0.1304 → Sliced (i p)
  out (p : V 4) : rad (sp p) = 0.1303 → ∀ v : V 4, 0 < v 0 →
    bil (i p) v v ≤ 0 → 0 < sp p ⬝ᵥ sp v
  temporal (p : V 4) : radClock (sp p) ∈ Icc 0 1 →
    ∀ v, (Cone.ofSlice (i p)).causal v → v ≠ 0 →
      0 < fderiv ℝ (fun q => switch q 0) p v

class ISeries [Target] [BaseStation] [BiSeries] : Prop where
  limit (p : V 4) : rad (sp p) < 0.1304 →
    TendsCAt (reserve Target.r) atTop BiSeries.i i p
  slow (p : V 4) : rad (sp p) < 0.1304 →
    SlowCAt (atTop : Filter ℕ) (fun n => n) BiSeries.i p

class EBase [Target] [BaseStation] [BiGauge] [ECore] : Prop where
  cd : ContDiff ℝ (reserve Target.r) e
  sliced (p) : Sliced (e p)
  per : PerOn univ e
  smooth : ContDiff ℝ ∞ BiGauge.e
  per_s : PerOn univ BiGauge.e
  time_s : Function.Periodic BiGauge.e (tx P 0)
  radial (p : V 4) : radClock (sp p) ∈ Icc 0 1 →
    ∀ v, (Cone.ofSlice (e p)).causal v → v ≠ 0 →
      0 < fderiv ℝ (fun q => rad (sp q)) p v
  clearance_pos : 0 < clearance
  lower (t : ℝ) (x : V 3) : rad x = 1 → radiusAt 1 + clearance ≤ Γ.r (t, x)

class ClosedZone [BaseStation] [BiGauge] [ECore] : Prop where
  upper (t : ℝ) (x : V 3) : rad x = 1 → Γ.r (t, x) + 3 * clearance ≤ stop
  vac (p : V 4) : p 0 = 0 → rim < rad (sp p) → Γ.gap p < 3 * clearance →
    Coord.ricci ge p = 0 ∧ Ein.C BiGauge.e ge p = 0

/-- The local gauge prescriptions agree through the overlap.

It suffices to ask that they give the same gauge condition at a
point there, as a predicate on metrics through first order, whenever
both chart representations have good slicing. -/
class Compatible [BiGauge] : Prop where
  gauge (p : V 4) (h : V 4 → Mat 4 4) :
    radClock (sp p) ∈ Icc (-0.5) 2 →
    ContDiffAt ℝ 1 h (switch p) →
    (∀ᶠ q in 𝓝 (switch p), Sliced (h q)) →
    Sliced (Coord.pullback switch h p) →
    Ein.C BiGauge.i h (switch p) = 0 →
    Ein.C BiGauge.e (Coord.pullback switch h) p = 0

/-- Calendar index to use in expansion cycle k. Positive cycles
are an artificial extension: freeze the index at launch. -/
def pageIndex (n : ℕ) (k : ℤ) : ℕ := n + (-k).toNat

/-- A target for expansion errors. Think of an inverse power of
the current year (as opposed to *cycle*) number. It goes to zero
with depth. -/
def slack [BiSeries] (n : ℕ) := BiSeries.δ n 0

class Depth [BaseStation] [BiSeries] : Prop where
  pos (n) : 0 < slack n
  anti : Antitone slack
  tends : Tendsto slack atTop (𝓝 0)
  ratio : Tendsto (fun n => slack n / slack (n+1)) atTop (𝓝 1)
  frozen (n t) : BiSeries.δ n t = slack (pageIndex n (cycle P t))

open Interior.Scene in
/-- Relation to interior wavelengths, needed for the error budgets. -/
class Speed [BiSeries] [Interior.Scene] : Prop where
  q_pos : 0 < q
  h_pos : ∀ᶠ n in atTop, 0 < h n
  h_small : Tendsto h atTop (𝓝 0)
  h_slow : Slow (atTop : Filter ℕ) (fun n => n) (fun n => (h n)⁻¹)
  cost (a : ℝ) : 0 < a → Tendsto (fun n => h n ^ a / slack n ^ 2) atTop (𝓝 0)

/-- Pull an undrifted normalized I field through the
coordinate switch, normalizing again on the E side. -/
def overlap (i : V 4 → Mat 4 4) (p : V 4) : Mat 4 4 :=
  Real.exp (-2 * radClock (sp p)) • Coord.pullback switch i p

variable [Target] [BaseStation] [BiGauge] [BiSeries] [ECore]

def order2 := reserve Target.r - 2

/-- The E profiles are assessed per-cycle.
We require profiles converging to the station. We needn't ask
for a rate here: instead it is the step between consecutive
profiles which is required small compared to our targets. -/
structure IsBook (b : ℕ → V 4 → Mat 4 4) : Prop where
  page (n : ℕ) (p : V 4) :
    BiSeries.e n p = b (pageIndex n (cycle P (p 0))) p
  reg (n) : ContDiff ℝ (reserve Target.r) (b n)
  per (n) : PerOn univ (b n)
  time (n) : Function.Periodic (b n) (tx P 0)
  symm (n p) : (b n p).IsSymm
  limit (p) : TendsCAt (reserve Target.r) atTop b e p
  step (p) : TendsCAt order2 atTop
    (fun n q => (slack n ^ 2)⁻¹ • (b (n+1) q - b n q)) 0 p
  matches_cost (p : V 4) : radClock (sp p) ∈ Icc (-0.5) 2 →
    TendsCAt order2 atTop
      (fun n q => (slack n ^ 2)⁻¹ • (overlap (BiSeries.i n) q - b n q)) 0 p
  residual : ∃ w > 0, ∀ p ∈ Metric.thickening w K,
    TendsCAt order2 atTop
      (fun n q => (slack n ^ 2)⁻¹ • Ein.F BiGauge.e (expanding 0 (b n)) q)
      0 p

/-- Ticket hypothesis. `BiSeries.e` uses the profiles piecewise;
the actual fields will improve on this, in particular ensuring
regularity across seams. -/
class ESeries : Prop where
  witness : ∃ b, IsBook b

/-- Pin test region. -/
class PinChoice where
  K : Set (V 3)

/-- The periodic tickets detune at the pin.
The approximate profile in this test uses one ticket per cycle. -/
class PinDetunes [PinChoice] : Prop where
  detunes : Expansion.Detunes P PinChoice.K e src BiSeries.e BiSeries.δ

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
