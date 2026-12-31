module

public import OAI.NumberTheory.Langlands.PacketSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams

/-!
# Saturated scenes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

/-- Symmetric slots with interpolation, seam laws and saturation.
In use `G` is also second countable T₂ and `ι` is infinite or uncountable. -/
structure Scene (A : Slots G ι S) : Prop extends A.Seams where
  sat : Sat S

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
