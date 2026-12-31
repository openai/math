module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots
public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Horizontal

/-!
# Flat isomorphism on fresh chart systems
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

class FlatIso : Prop where
  iso {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space} (T : Stage G ℝ S)
    (h : T.slots.Seams) (i : ℝ) (hs : GaugeSat S {T.gauge i})
    {P Q : Chart G ℝ} (hp : P.Fresh i) (hq : Q.Fresh i) (he : P.width = Q.width) :
    ∃ a, T.slots.HIso P Q a ∧ (T.gauge i).Flat a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
