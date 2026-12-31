module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.Stage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots

/-!
# Underlying slot data of a stage
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}

@[instance_reducible]
def Stage.slots (T : Stage G ι S) : Slots G ι S := ⟨T.slot⟩

theorem Stage.core_slots (T : Stage G ι S) : T.slots.core = T.slot := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
