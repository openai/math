module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Delta
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Magnified seam interface

This is for the results using knee asymptotics.
Raw calculus (support, representatives, induced maps between seams,
etc.) not using knee asymptotics is separate.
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

variable (A : Slots G ι S) (P Q : Chart G ι) (F : MP G ι)

/-- Extension comparison, stabilization:eq-extension, for
0 < Q.width = F.mass < P.width. -/
structure StitchLaws : Prop where
  junction : Cut.Junction (A.delta 1 P Q)
    ((A.obj P).amp (A.zTab 1 Q F))
    (A.delta 1 (P.cut F) Q)
    (A.pitch 1 P Q F)
    (A.clip 1 P Q F)
  preimage {X : MP G ι} (hp : X.mass < (P.cut F).width) :
    (A.pitch 1 P Q F).rev.image
        ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) =
    (A.clip 1 P Q F).rev.image (A.deltaSlot 1 (P.cut F) Q X)
  slot {X : MP G ι} (hp : X.mass < (P.cut F).width) :
    (A.stitch P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) =
      A.deltaSlot 1 (P.cut F) Q X

/-- Equal-width comparison. -/
structure ThetaLaws : Prop where
  junction : Cut.Junction (A.delta 1 P Q)
    ((A.obj P).amp (A.zTab 1 Q F))
    ((A.obj Q).amp (A.zTab 1 P F))
    (A.pitch 1 P Q F)
    (A.pitch 1 Q P F)
  preimage (X : MP G ι) :
    (A.pitch 1 P Q F).rev.image
        ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) =
    (A.pitch 1 Q P F).rev.image
        ((A.obj Q).ampSub (A.zTab 1 P F) (A.slot Q X))
  slot (X : MP G ι) :
    (A.theta P Q F).image ((A.obj P).ampSub (A.zTab 1 Q F) (A.slot P X)) =
      (A.obj Q).ampSub (A.zTab 1 P F) (A.slot Q X)

/-- Magnified seam formulas for a pair of positive widths. -/
structure DeltaLaws : Prop where
  rank : (A.delta 1 P Q).rk = ZRank.lead 1 (P.width + Q.width)
  slot_size {X : MP G ι} (hp : X.mass < P.width) :
    (A.delta 1 P Q).size (A.deltaSlot 1 P Q X) = ZRank.lead 1 X.mass
  slot_comm {X : MP G ι} (hp : X.mass < P.width) (hq : X.mass < Q.width) :
    A.deltaSlot 1 P Q X = A.deltaSlot 1 Q P X
  epic_pitch {F : MP G ι} (hq : F.mass = Q.width) :
    (A.pitch 1 P Q F).Epic (A.delta 1 P Q) ((A.obj P).amp (A.zTab 1 Q F))
  stitch {F : MP G ι} (hq : F.mass = Q.width) (hp : F.mass < P.width) :
    A.StitchLaws P Q F
  theta {F : MP G ι} (hq : F.mass = Q.width) (hp : F.mass = P.width) :
    A.ThetaLaws P Q F

variable {A P Q F}

lemma StitchLaws.iso (h : A.StitchLaws P Q F) :
    (A.stitch P Q F).Iso ((A.obj P).amp (A.zTab 1 Q F)) (A.delta 1 (P.cut F) Q) :=
  h.junction.iso

lemma ThetaLaws.iso (h : A.ThetaLaws P Q F) :
    (A.theta P Q F).Iso ((A.obj P).amp (A.zTab 1 Q F)) ((A.obj Q).amp (A.zTab 1 P F)) :=
  h.junction.iso

end Slots

class DeltaTheory [Zoom] [ZoomGeometry] : Prop where
  deltaLaws {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Infinite ι]
    {S : Space} {A : Slots G ι S} (h : A.Seams) {P Q : Chart G ι}
    (hpq : P.wire ≠ Q.wire) (hp : 0 < P.width) (hq : 0 < Q.width) :
    A.DeltaLaws P Q

namespace Slots.Seams
export DeltaTheory (deltaLaws)
end Slots.Seams

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
