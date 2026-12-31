module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBeacons

/-!
# Spatial accuracy of auxiliary launch perturbations

We only require this for linearized rescaled curvature at a single instant.
This criterion will allow both the launch calibration (via wave flux)
and control in the charge argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open Geo Ultra Years Launch Wave.WStable
open scoped FastInstances FastInstances.Normed

variable [Request] [Design] [Scene] [Dial]

class LightSpot [Beacons] [Motives] : Prop where
  close : Ev (∀ a, (∫ q in {q | 0 ≤ S3.z q},
    ‖(Skin.polar.lin Skin.polar.bg (light a) (r0, q)).F -
      eyeMix (aimMode a) (r0, q)‖ ^ 2 ∂area3) ≤ r0 ^ (0.4 : ℝ) * ‖a‖ ^ 2)
  tail : Ev (∀ a, ∃ x : Tune, Tune.real x ∧ (∫ q in {q | 0 ≤ S3.z q},
    ‖(Skin.polar.lin Skin.polar.bg (light a) (r0, q)).F -
      eyeMix x (r0, q)‖ ^ 2 ∂area3) ≤ mid⁻¹ * ‖a‖ ^ 2)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
