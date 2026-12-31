module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PayG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.Force

/-!
# Prepayment

Reflecting proof (ADS, iprice and gend).

A forcing from the exterior waves can be accommodated provided we may
adjust satellite amplitudes — indeed, activate new satellites — within the
dial family. Even though we only need the result of payment on a single phase
line for a single dial setting, we ask for a family of forcings compatible with
phase shifts and respecting arcs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false

@[expose] public section

open ZoomCalc Lab Screen Screen.Pulse Ext.G.Launch

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

/-- Admissible forcing for the dial family. -/
structure Serve (T : ℝ) (f : Dial → LabTen) : Prop where
  force {z p} : Vol z → DialTier p z →
    Force (Shade.plan p) (Shade.Q z) Beacon.pilot.width Dress.speed.ν
      (Dress.g z) (Shade.front z) T (f z)
  twist {z z' φ} : Vol z → Vol z' → Twist φ z z' →
    ∀ θ x, x ∈ shell5 Beacon.pilot.width → f z' θ x = f z (θ + φ) x
  arc {z} : FullLine z →
    ∀ θ x, x ∈ shell5 Beacon.pilot.width → Arc (fun t => f (z t) θ x)

class Paymaster : Prop where
  pay {T : ℝ} {f} : 2 * (s 930 : ℝ) ≤ T → Serve T f → ∃ z v, PayG T f z v

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
