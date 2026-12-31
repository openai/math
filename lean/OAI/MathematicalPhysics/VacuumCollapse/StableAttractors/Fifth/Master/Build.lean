module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Defs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Forest -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Rank

-- internal

/-!
# Static correctness of the master bank

Apply the compiler (`Master.Forest`) to get a reliable machine,
in particular the build.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

public section
noncomputable section

-- begin internal

/-- We meet the central machine spec. Also used in `Master.Solution`. -/
private theorem builds [Epoch] [Ladder] : Builds selected :=
  Classical.epsilon_spec (Forest.blueprint rankOne Sync.start)

-- end internal

/-- A master pump accepted by the layout builder. -/
theorem build [Epoch] [Ladder] (r : ℋ Addr) (s : ℋ Socket) (t : ℋ (X 3 → ℂ)) (hst : Valid s t) :
    Build .bank r 0 {s} depth (layout r s t) := /-impl-/
  (builds r s t hst).build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
