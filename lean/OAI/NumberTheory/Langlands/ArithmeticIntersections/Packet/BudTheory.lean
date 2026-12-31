module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.PacketSat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Bud

/-!
# Budding in a saturated weak forum
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

class BudTheory : Prop where
  bud {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {S : Space} (T : Forum G ℝ S) (h : Sat S) (w : T.Weak) (d : T.Indisc) :
      T.slots.Bud T.gauge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
