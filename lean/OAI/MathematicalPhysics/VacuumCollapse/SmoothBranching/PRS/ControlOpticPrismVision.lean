module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Site.ControlOpticPrismSight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.Proper

/-!
# Exterior geometry for histories
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Ultra Control

namespace Control.Optic

/-- Low geometry contract, also packaging the weight inputs. -/
class SightAPI : Prop where
  sighted {w : Theater} (h : w.Online) : Ev w.site.Sighted
  carrier_cj {w : Theater} (h : w.Online)
      {x : Hy (V 4)} (hx : Ev (x ∈ w.site.exterior)) :
    CJ w.scale.sub 1 w.site.carrier x
  carrier_lo {w : Theater} (h : w.Online)
      {x : Hy (V 4)} (hx : Ev (x ∈ w.site.aperture)) :
    1 ≲[w.scale.sub] ‖(Render.rj1 w.site.carrier x).2‖
  wind {w : Theater} {r : Ask} {d : Hy (Bool → ℝ)}
      (h : Proper w r d) : Wind w r

namespace Proper
export SightAPI (wind)
end Proper

end Control.Optic

namespace Theater.Online
export Control.Optic.SightAPI (sighted carrier_cj carrier_lo)
end Theater.Online

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
