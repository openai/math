module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.Online
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Basket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlForwardRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Theater.ControlForwardGapShadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardRough

/-!
# Rough chamber theorem

See PRS III.G,H.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward

set_option autoImplicit false

public section

open Ultra Cyl Set
open Render (grav)

class API : Prop where
  /-- Rough solve for the oscillatory calibrated operator. -/
  rough (w : Theater) : w.Online → w.Shadow →
    ∀ {G H : Hy Fabric},
    w.desk.Gust G w.radius → w.desk.Dew G → CdNegl w.site.K (grav G) → Basket w G →
    Ev (Echo w.site.ticks H) → CdNegl w.site.K (H - G) →
    ∀ (b : Bool) {r : Hy ℝ} {z : Hy ℂ},
    Std 1 r → Ev (r ∈ Icc 0.120 0.130) →
    Ev (1 ≤ ‖z‖) → ‖z‖ ≲[w.scale.sub] 1 →
    Rough w.site.K w.site.period z r (w.radius b) (Ground.curry (Boiler.Pof b H w.desk.d))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward
