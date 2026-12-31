module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser

/-!
# Index of laser campaigns

Our construction starts at a site with suitable data at the port stage, and
obtains one (not all!) stabilized stations. Thus the station paths and analytic
estimates are chosen and verified over one fixed campaign at each environment.
This predicate indexes such campaigns. The laser ambient parameters (frequency,
path box, etc.) and artifacts are chosen data for each campaign.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching

class Requested where
  valid : Cal.Env → Prop

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser
