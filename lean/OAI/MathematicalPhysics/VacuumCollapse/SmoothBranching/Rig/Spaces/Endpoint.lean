module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Solve.Station
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Regular

/-!
# Assembly: endpoint estimate used on the macro solve

Kept separate because of large disjoint import closures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces

set_option autoImplicit false

@[expose] public section

theorem endpoint : Solve.MacroSolve.EndpointAPI where
  valid := loc_valid _
  h_loc h := h_loc_endpoint Zoom.subp_poly h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Spaces.endpoint

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces
