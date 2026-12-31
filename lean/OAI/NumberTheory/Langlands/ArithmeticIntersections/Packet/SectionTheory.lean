module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.BiHorizontal

/-!
# Sections killing a triangle

P1 stabilization:section. Stated for saturated scenes; for constancy,
apply in a constant subspace on fresh epochs and use detection in the full
scene.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

class SectionLaws (A : Slots G ι S) : Prop where
  exists_section (h : A.Scene) {P Q : Chart G ι} (hpq : P.wire ≠ Q.wire)
      (f : Profile G) (X Y : MP G ι) (hp : X.mass < P.width) (hq : Y.mass < Q.width)
      (lt : A.number f X.mass Y.mass < X.mass * Y.mass) :
    ∃ a, A.BiHorizontal P Q (P.cut X) (Q.cut Y) a ∧
      a.ran = (A.box (P.cut X) (Q.cut Y)).hi ∧ A.tri P Q f ≤ a.ker

namespace Scene
export SectionLaws (exists_section)
end Scene

end Slots

class SectionTheory : Prop where
  all {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Infinite ι]
    {S : Space} (A : Slots G ι S) : A.SectionLaws

attribute [instance low] SectionTheory.all

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
