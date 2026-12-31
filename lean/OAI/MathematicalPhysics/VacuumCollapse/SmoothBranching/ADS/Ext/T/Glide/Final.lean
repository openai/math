module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideEcho
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Kit

/-!
# Finalizing the quiet metric

ADS `tglide`, `par`. After preparations involving feedback, and on
a private disk even after the main run, there is a final choice of quiet
metric on a lane. (Strictly, the metric is finalized on the quiet zone,
and here we use an extension as well.) It comes with Price control
relative to the naked metric. We take it as real data; it will be used
in iteration stages.

Here:

* `FinalSpec` for the inputs; `FinalMain`, `FinalDisk`.
* `Kick` for late scenarios: in particular, *if* we've made the
  annulus with appropriate regularity, then the vacuum equation holds
  where required.
* `Early.Inner` before `Play`, `Inner` in scenarios that aren't late:
  on finalization the annulus matches well with the naked one. For
  instance, the new spine needn't have *exactly* the same chart as the
  naked one, but has to have a very close chart.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]

class FleetPadding [Fleet] [Cap] : Prop where
  pad (lane) : (Fleet.naked lane).spine.tube ⊆ (Belt.base lane).areaPad

section
variable [Fleet] [Cap]

/-- Price in units of the first junction cost times its frequency
weight. -/
abbrev charge (lane : Lane) (q : ℝ) : ℝ := firstF lane * (q * (firstMenu.v 230 : ℝ))

abbrev shadowMetric [Zoom] (g : Hy MetricR) : MetricK := shadowExt g

def doubleQuiet (lane : Lane) : Set (KV 4) :=
  let b := (Fleet.naked lane).spine
  {X | |b.pitch X - b.p₀| < 2 * quiet .base lane}

/-- Conditions on a finalized metric. -/
structure FinalSpec (lane : Lane) (g : Hy MetricR) : Prop where
  raw : RateZ g (Belt.base lane).areaPad (-inputWidth lane) (inputWidth lane)
  symmetries : Symmetries (shadowMetric g) (Belt.base lane).areaPad
  close {X} : X ∈ (Belt.base lane).areaPad →
    Price (charge lane 1.6) (shadowMetric g X - (Fleet.naked lane).ann.gCart X)
  vacuum {X} : X ∈ doubleQuiet lane →
    EE.Spot.ricci (shadowMetric g) X = lambda .base • shadowMetric g X

class FinalMain where
  metric : Hy MetricR
  spec : FinalSpec .main metric

class FinalDisk where
  metric : Center → Hy MetricR
  spec (i) : FinalSpec (.disk i) (metric i)

/-- Comparison with the naked annulus. `z` is the first placement. -/
structure Related (lane : Lane) (b : Ann K) (z : Spot K) : Prop where
  p₀ : b.p₀ = (Fleet.naked lane).ann.p₀
  offR : b.offR = (Fleet.naked lane).ann.offR
  offL : b.offL = (Fleet.naked lane).ann.offL
  spot : z = (Fleet.naked lane).spot
  compare : Spine.Compare lane b.toSpine (Fleet.naked lane).spine (charge lane 1.59)
  close {X} : X ∈ (Belt.base lane).areaPad →
    Price (charge lane 1.6) (b.gCart X - (Fleet.naked lane).ann.gCart X)
  boost : b.toSpine.boost = (Fleet.naked lane).spine.boost

/-- Comparison before making the schedule. -/
class Early.Inner [FinalMain] [Early] : Prop where
  metric [UIdx] : Early.ann.gCart = FinalMain.metric
  related : Related .main Early.annK (Early.spotK 0)

/-- Use after identifying the zoom with the block zoom in a scenario
that isn't late. Here read the placement at zero (absolute index). -/
class Inner [Script] : Prop where
  related [Desk] [Desk.Compact] [Scenario] :
    ¬ Desk.Late →
    Related Scenario.lane Scenario.ann (Spot.shadow (Scenario.point.env.spot 0))

end

open Stage.Scenario

/-- Inputs used to bootstrap the glider estimates at late steps. -/
structure Kicked [Cap] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] : Prop where
  raw : RateZ point.env.ann.gCart belt.areaPad 0 0
  symmetries : Symmetries ann.gCart belt.areaPad
  vacuum :
    ann.Regular 0 → ann.Link point.env.ann →
    ann.toSpine.PitchRaw 0 point.env.ann.pitch → ann.toSpine.tube ⊆ belt.areaPad →
    ann.toSpine.Vacuum (lambda mag)

class Kick [Cap] [Script] : Prop where
  start [Zoom] [Desk] [Desk.Compact] [Scenario] : Desk.Late → Kicked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
