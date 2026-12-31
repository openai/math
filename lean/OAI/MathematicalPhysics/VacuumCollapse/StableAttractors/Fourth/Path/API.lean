module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Clear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Service -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.Routing -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthPathRadiusAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path.PoseTests -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Clear solver for interior local tests

See `Clear` for service specs. Here we assemble the three components:

* slot-by-slot algorithm and accounting (`service`);
* choice of seam paths and geometry/detachment estimates (`routing`);
* wave tests for marking and cheap entry (`canLabel`, `incidence`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path

set_option autoImplicit false
public section
noncomputable section
open scoped Tactic.Generic

open I

theorem solveClear : Usually (
    ∀ (j : Job) (γ : ℋ ℝ) (C : ℋ (Coupler j.shape)),
      j.Rate γ 1 → Drop.Sound C → ClearService j γ C) := /-impl-/ by
  generic e =>
    have bz := demand% Ep.bendZones
    exact (demand% service) (demand% routing) canLabel (incidence bz.entryInside)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Path
