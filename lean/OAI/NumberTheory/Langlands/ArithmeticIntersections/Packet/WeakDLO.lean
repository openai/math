module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakEnergy

/-!
# Energy on arbitrary ordered epochs without endpoints
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Supplement strengthening `WeakEnergy` to DLOs (and in fact not
even requiring the order to be dense). -/
class WeakDLO : Prop where
  strong
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]
    {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    {S : Space} (T : Forum G ι S)
    (hw : T.Weak) (hi : T.Indisc) : T.Strong
  certify
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G]
    {ι : Type} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    {S : Space} (T : Forum G ι S)
    (hw : T.Weak) (hi : T.Indisc) : ∃ h E, T.Energized h E

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
