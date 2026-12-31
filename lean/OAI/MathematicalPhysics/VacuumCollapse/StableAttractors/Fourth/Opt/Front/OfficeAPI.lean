module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Office
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Site -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.AssemblyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Bearing.BearingAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Clearance.ClearanceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Pass.PassAPI

-- internal

/-!
# Through-ribbon chart availability

The common engine in our treatment of EOpt. Also `Office` (interface), `Site` (final step).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front

set_option autoImplicit false

open scoped Tactic.Generic

/-- Offices and sites available in all tasks. -/
public theorem openings : Usually Openings := /-impl-/ by
  generic ep =>
    let := demand% Course.Season.usually
    exact Course.pass (demand% assembly) (demand% Bearing.alignment) (demand% Pass.through)
      (demand% Clearance.posts)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front
