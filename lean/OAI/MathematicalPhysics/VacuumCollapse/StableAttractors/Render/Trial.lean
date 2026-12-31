module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CoreModel.SecondEModel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Packing trials for the radial crossing argument

A trial carries marker geometry, slots, frozen settings and an
extension of the resulting linear wave operator to the torus.
This is the packet handed to the adjoint crossing argument (V G2).
Think "trial" metric in the nonlinear rendering problem, at which
we're doing local linear analysis; no nonlinear wave solution required.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Cyl ER Wave
open Source (Config)
open scoped Accelerate FastAdditive

/-- Data used in radial crossing. -/
structure Trial (c : Config) extends CoreModel where
  /-- Focus slots for constructing incoming test pulses. -/
  slots : ℝ → Source.Slots c
  frozen : Frozen
  /-- Coefficients of the local Eulerian linearization, extended. -/
  wave : LinearEq IdS

namespace Trial
variable {c : Config} (T : Trial c)

/-- Lab-frame rescaled metric in packed components on the inner cylinder. -/
abbrev metric : TenF := T.g .inner
abbrev horizon := T.H .inner
abbrev frame (t : ℝ) : Source.Frame c := (T.slots t).1
abbrev pose (t : ℝ) : Source.Pose c := (T.slots t).pose
abbrev atPole (t : ℝ) := T.metric ((T.pose t).event t)

/-- One cutoff pulse, with relative time `t - n*L`, composed into lab coordinates. -/
def pulse (φ : Source.Profile) (n : ℤ) (x : X 4) : Ten ℝ :=
  let t := x 0
  let y := (T.pose t).back (X.tail x)
  Source.cut y • Source.shell (T.atPole t) (T.slots t) T.v φ (t - n*T.L) y

/-- Displacement/velocity spectrum pair at the seam t=0 for flux testing. -/
def test (φ : Source.Profile) (n : ℕ) : State IdS :=
  let u := T.pulse φ n
  ofRealFields (Torus.roll (slice u 0)) (Torus.roll (slice (pd 0 u) 0))

/-- Valid trial: station optics, normal source frame, frozen and wave
coefficients linked, regularity and critical exponent in range.
Damping hypotheses are kept separately. -/
structure Good : Prop where
  opt : StationOpt c.M c.α T.L T.G T.H T.mark
  source : Source.Good c T.v
  rates : |T.s - (c.r + 1/2)| < 1/10
  metric : COn c.W T.metric (tube 1)
  normal : Source.Normal (T.G .inner) T.L T.mark T.frame
  periodic : Function.Periodic T.slots T.L
  slots : COn c.W T.slots univ
  wave : COn c.W T.wave univ
  wave_hyp : ∀ x, (T.wave x).p.Good
  wave_space : ∀ t, Torus.Per (slice T.wave t)
  wave_time : Periodic T.wave T.L
  wave_eq : EqOn T.wave (T.frozen.eWave T.metric) (tube 1)

end Trial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render
