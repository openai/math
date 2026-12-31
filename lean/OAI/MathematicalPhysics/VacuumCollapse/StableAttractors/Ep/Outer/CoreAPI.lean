module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Core
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthOuter -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer.Picard

-- internal

/-!
# Core estimates for Outer
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer

set_option autoImplicit false

open scoped Tactic.Generic

/-- Applying the input theorem from Part V, smoothing and using
the mixed-energy estimates of Picard. -/
public theorem core : Usually (∃ G : ℋ ER.TenF, Core G) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have : Desk := demand% Desk.usually
    obtain ⟨_, h⟩ := demand% outerInput
    obtain ⟨G, hG⟩ := exists_base h
    have hall := demand% core_chain
    exact ⟨_, hall G hG⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Outer
