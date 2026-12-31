module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Request
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Spec

-- internal

/-!
# Layout builder for a master pump

This facade exposes no details
of the layout choice or blueprint; clients can state layout-dependent
definitions prior to checking layout correctness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

public section
noncomputable section

/-- A sealed master bank, to be allocated at the given address and delivering
the given socket and profile. Static correctness in `Master.Build`, operation
after tuning in `Master.Solution`. -/
def layout [Epoch] : ℋ (Addr → Socket → (X 3 → ℂ) → Layout) := /-impl-/
  fun r s t => (selected r s t).board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
