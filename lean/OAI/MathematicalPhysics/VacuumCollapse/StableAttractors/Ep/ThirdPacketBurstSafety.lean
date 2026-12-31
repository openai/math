module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketBurstDrawer

-- internal

/-!
# Reserving longitudinal space

For building the barrier with space for all packet operations. Implemented via `Drawer`;
support results in `Safe` and `Lane`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

/--
A lower bound on barrier width requested for packet operations.
Depends only on pre-uncut data.
-/
def safety [Epoch] : ℋ ℝ := /-impl-/
  drawer.buffer

theorem safety_bound [Epoch] : K.Bd 0 safety ∧ Ev (1 ≤ safety) := /-impl-/
  drawer_bound

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
