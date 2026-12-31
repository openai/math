module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Rudder
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Mark

/-!
# Long products of radial rates

Reflecting proof (ADS §Y). This contract supplies the optical estimates
on marked rays, including finite shear type, once consecutive-mark steps
fit the chosen current. It passes through the supplied pastward weight
(for general rays).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false

@[expose] public section

open Ultra Years
open scoped Real

class MarkTheory [Request] [Design] [Scene] [Rudder] [Pace] : Prop where
  optics {g : Hy Ray.Metric} {T : Hy ℝ} : Ray.Close g → Ev (Ray.Returns g T) →
    Ev (M ^ (-1.005 : ℝ) ≤ T) →
    (∃ a : ℝ, Ev (∃ w, Ray.Weight g T (d ^ (-a)) w)) →
    Ev (∀ j, |Yard.time j| ≤ T → |Yard.time (j+1)| ≤ T → ∀ p, rad p = 1 →
      ‖Ray.mark g j (j+1) p - (p - (π * sigma) • Rudder.now.vec p)‖ ≤ M ^ (1.05 : ℝ)) →
    Ray.Optics g T

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
