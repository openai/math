module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
public import OAI.NumberTheory.Langlands.PacketSat

/-!
# Upgrade to outer proxies
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

class Bloom : Prop where
  strong {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {S : Space} (T : Forum G ℝ S) :
    T.Weak → T.Indisc → GaugeSat S (Set.range T.gauge) → T.Strong

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
