module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PayG
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Shade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields

/-!
# Redeeming the payback

Reflecting proof (ADS chapter G). It suffices to establish
prepayment with conditions on a *lab field* h. This field
corrects the force on a buffered shell. Its width and its effect
on the wall drive are controlled.

The interface is motivated as follows.

* We sample phase lines to get spacetime fields, at which point
  `PayG` asks for just one line.
* The drive bound and exact radial fitting give the desired
  boundary condition up to high price.
* Dial stability applied back to the rounded base gives the
  comparison price in `PayG`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

class Chip : Prop where
  toPay {T : ℝ} {f : Dial → Lab.LabTen} {z : Dial} {h : Lab.LabTen} {r : K} :
    2 * (s 930 : ℝ) ≤ T → Vol z → Price (T / 2 - s 849) (z - Dress.z₀) →
    r ≤ edge 6 → Lab.FitH Dress.speed r h →
    RegularZ (s 840) (Lab.stamp Dress.speed.ν h 0) shell6 →
    Pose.Around Beacon.pilot.width (Shade.Q z) (Lab.stamp Dress.speed.ν h 0) →
    (∀ θ x, x ∈ shell6 → Lab.dB Dress.speed.ν (Dress.g z) h θ x + f z θ x = 0) →
    (∀ θ x, x ∈ shell6 → Price (T - s 850) (h θ x)) →
    (∀ θ x, Price (2 * T - s 850)
      (Lab.drive Dress.speed (Dress.g z) θ x + Lab.dDrive Dress.speed h θ x)) →
    PayG T f z (Lab.stamp Dress.speed.ν h 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
