module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRegion
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast

-- internal

/-!
# Installed ruling lines

See `Region.mem_rulings` in API.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region

set_option autoImplicit false

/-- Distinguished ruling lines (with their time intervals) for propagation
in each region, including buffers. -/
def rulings [Epoch] [Cur] (_R : Region) : Set Ruling := /-impl-/
  {r | ∃ l : Kit.Lens, l.Ok ∧ r = l.ruling _R}

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region
