module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop.Driver

-- internal

/-!
# Uncoupled systems are sound
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop

set_option autoImplicit false

public section
noncomputable section

open Ep

/-- Zero couplers are sound (any of the three systems). -/
theorem sound_zero : Usually (∀ k : Shape, Sound (k := k) 0) := /-impl-/ by
  refine sail.mono fun h k => ?_
  simpa [coupler, off] using! h k 0 (.zero _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Drop
