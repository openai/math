module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineHubFloor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.MicroCompass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass

/-!
# What does the sensor read?

ADS projective return observation. In particular the cut mismatch, scaled
as in `sensor`, measures precisely the *delay*, with detuning included, up to
a higher order term. The station equation to clear these mismatches thus
imposes vanishing of that leading term with very high precision.

The sensor is defined from the regular driven filling. It is important
that the analysis works before station: in particular the metric can
have a drive.

We also control the phase dependence of derived angular and energy
rates; like the cuts, they are neutral through high precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave

variable [Request] [Design] [Block] [Loom]

/-- Leading prediction in the pump, at one phase. -/
def flash (v : Boat) (θ : Phase) (n : KS2) : K :=
  (Pack.optic (v.wave θ) (v.wave θ)
    (Pack.twBroad 0 ((2 : K) • Pack.momUnit n))).re - v.speed.d0

/-- Reading the sensor. -/
class SceneRead [OptNorm] [Screen.Tidy] : Prop where
  pulse {v : Boat} {plate : Tray} {p : ℝ} (h : v.Port plate false p) (θ n) :
    Price (0.27 * (s 600 : ℝ)) (sensor v.actual.ν v.reg n - flash v θ n)
  wind {v : Boat} {plate : Tray} {p : ℝ} (h : v.Port plate false p) (θ θ' n) :
    Price (0.17 * (s 600 : ℝ)) (windRead v θ n - windRead v θ' n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
