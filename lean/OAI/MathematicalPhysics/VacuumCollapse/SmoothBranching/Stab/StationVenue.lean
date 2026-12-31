module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData

/-!
# Site data of stations

The calibrated site on the limiting and working stations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

class Venue [Bench] where
  site : Station → Cal.Site

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
