module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Face
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor.DivisorOps

/-!
# Face criterion interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]

class FaceLaws (A : Slots G ι S) : Prop where
  size_faceIn (h : A.Scene) {P Q : Chart G ι} {F : MP G ι}
    (hpq : P.wire ≠ Q.wire) (hf : F.mass = Q.width)
    (hp : 0 < P.width) (hq : 0 < Q.width)
    {X} (hx : (A.obj P).Has X) (hxq : Apart X Q) :
    (A.delta 1 P Q).size (A.faceIn P Q F X) =
      ZRank.lead 1 (Q.width + (A.obj P).size X)
  faceTests_iff (h : A.Scene) {c W} :
    A.FaceTests c W ↔
    ∃ D : A.Divisor, D.deg = c ∧ ∀ P : Chart G ι, c < P.width → W P = D P
  le_sum_iff_face (h : A.Scene) (D E : A.Divisor) {P Q : Chart G ι} {F : MP G ι}
    (hpq : P.wire ≠ Q.wire) (hf : F.mass = Q.width)
    (hp : D.deg + E.deg < (P.cut F).width)
    (hq : D.deg + E.deg < Q.width)
    {X} (hx : (A.obj P).Has X) (hxq : Apart X Q) :
    X ≤ (D + E : A.Divisor) P ↔ A.Face P Q F X (D (P.cut F)) (E Q)

namespace Scene
export FaceLaws (size_faceIn faceTests_iff le_sum_iff_face)
end Scene
end Slots

class FaceTheory [Zoom] [ZoomGeometry] : Prop where
  all {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Uncountable ι]
    {S : Space} (A : Slots G ι S) : A.FaceLaws

attribute [instance low] FaceTheory.all

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
