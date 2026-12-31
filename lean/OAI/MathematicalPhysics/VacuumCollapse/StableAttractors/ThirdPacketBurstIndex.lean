module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdPacketBurstBirth
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BirthSchedule.ThirdPacketBurstSchedule

-- internal

/-!
# Indexing the pulses

Each epoch a finite set of packets is born. The index here records the
assigned **early** epoch and an origin key identifying the packet.
Implemented via `Schedule`;
timing results in `Roster`, messages in `Spark`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section
noncomputable section

/-- Birth ID (early epoch, origin key). -/
abbrev Packet.BID := ℤ × ℕ

namespace Ep

/-- Origin keys. -/
def origins [Epoch] : ℋ (Finset ℕ) := /-impl-/
  BirthSchedule.keys

/-- Births (use second key in origins); absolute times. -/
def birth [Epoch] : ℋ (Packet.BID → Packet.Birth) := /-impl-/
  BirthSchedule.build

end Ep

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
