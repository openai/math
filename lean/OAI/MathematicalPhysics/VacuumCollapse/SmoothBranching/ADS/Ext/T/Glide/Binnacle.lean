module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope.Slope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final

/-!
# Preparing the annulus

ADS `tglide`. For passage to the iteration. `Binnacle` supplies a
suitable annulus in each lane, except for placement (in particular
it allows changing the choice of depth origin). This is from the
finalization of that lane. Also supplies a test so we can use the
annulus at late stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stage Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Fleet] [Cap]

namespace Binnacle

/-- Common specifications. -/
structure Clear [Zoom] (a : Belt) (r : Hy (Ann ℝ)) (w : ℝ) : Prop where
  echo : Echoed a (Ann.shadow r) r w
  bow : a.lane = .main → (Ann.shadow r).toSpine.Bow a.mag.h
  chart : TameZ r.chart (Ann.shadow r).toSpine.band
  sound : Slope.Sound (Ann.shadow r).toSpine w

/-- Also tying to the naked one. -/
structure Warm (l : Lane) (r : Hy (Ann ℝ)) : Prop
    extends Clear (.base l) r (annWidth l) where
  related : Related l (Ann.shadow r) (Fleet.naked l).spot
  cert : Slope.Cert (Ann.shadow r).toSpine (Fleet.naked l).spot firstMenu (firstF l)
  high : High l.startWt ((Fleet.naked l).spot.pJ - (Ann.shadow r).p₀)

/-- Admissible choice of depth origin. -/
def Centered (r : Ann ℝ) (p : ℝ) : Prop :=
  p = r.p₀ ∨ |p - r.p₀| ≤ r.quiet / 100

/-- Set depth origin. -/
def set (r : Hy (Ann ℝ)) (p : Hy ℝ) : Hy (Ann ℝ) :=
  fun [_u : UIdx] => { (r : Ann ℝ) with pdag := p }

end Binnacle

open Stage.Scenario Binnacle

class Binnacle where
  /-- The choice (except for pdag). -/
  proto : Lane → Hy MetricR → Hy (Ann ℝ)
  test : Lane → UIdx → Ann ℝ → Prop
  metric (l) (g : Hy MetricR) [UIdx] : (proto l g).gCart = g
  warm {l} {g : Hy MetricR} (p : Hy ℝ) : FinalSpec l g → Ev (Centered (proto l g) p) →
    Warm l (set (proto l g) p) ∧ Ev (fun [u : UIdx] => test l u (set (proto l g) p))
  boot [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Desk.Late → Kicked → Ev (test lane world point.env.ann) → Clear belt point.env.ann 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
