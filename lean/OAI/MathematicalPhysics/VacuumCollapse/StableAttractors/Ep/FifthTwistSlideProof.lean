module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPatch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Slider -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendSlide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Kit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Sliding (via `Slider`)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open scoped Tactic.Generic

theorem slideKit : Usually SlideKit := /-impl-/ by
  generic ep =>
    have := demand% Twist.kit
    have := demand% patchKit
    have := demand% dabKit
    exact Twist.sliding

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
