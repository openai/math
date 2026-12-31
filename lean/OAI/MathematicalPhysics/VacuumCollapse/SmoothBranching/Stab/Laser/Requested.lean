module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData

/-!
# Index of laser campaigns

Our construction starts at a site with suitable data at the port stage, and
obtains one (not all!) stabilized stations. Thus the station paths and analytic
estimates are chosen and verified over one fixed campaign at each environment.
This predicate indexes such campaigns. The laser ambient parameters (frequency,
path box, etc.) and artifacts are chosen data for each campaign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser

set_option autoImplicit false

@[expose] public section

class Requested where
  valid : Cal.Env → Prop

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser
