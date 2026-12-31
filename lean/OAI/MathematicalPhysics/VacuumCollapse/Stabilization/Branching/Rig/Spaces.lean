module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Solve.Station
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Spaces.Regular
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spaces

/-!
# Assembly: endpoint estimate used on the macro solve

Kept separate because of large disjoint import closures.
-/

set_option autoImplicit false

@[expose] public section

section
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Spaces

theorem endpoint : Solve.MacroSolve.EndpointAPI where
  valid := loc_valid _
  h_loc h := h_loc_endpoint Zoom.subp_poly h

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Spaces.endpoint

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spaces
