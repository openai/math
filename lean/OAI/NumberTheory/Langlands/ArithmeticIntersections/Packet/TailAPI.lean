module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TailBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene

/-!
# Secant decay of triangle ranks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter Function TimeGroup _root_.MeasureTheory
open scoped NNReal ENNReal Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

class TailTheory : Prop where
  tail {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {ι : Type} [Uncountable ι] {S : Space} {A : Slots G ι S}
    (h : A.Scene) :
    Tail A.number

namespace Slots.Scene
export TailTheory (tail)
end Slots.Scene

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
