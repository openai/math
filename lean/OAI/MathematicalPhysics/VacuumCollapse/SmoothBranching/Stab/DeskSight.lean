module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Access

/-!
# Gaining physical rank from station controls

Cf. Xm and Xf2 on passing access.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

public section

open Cal

class SightAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] : Prop where
  gain {e : Env} {laser : Bool} {s : Console e.θ} :
    Latch e laser s →
      Dwells e.farm (cap laser) s.site.shell ∧ Qualified e.zone s.site.p s.site.g

namespace Latch
export SightAPI (gain)
end Latch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
