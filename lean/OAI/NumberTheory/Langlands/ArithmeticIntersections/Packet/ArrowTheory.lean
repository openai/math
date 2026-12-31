module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection

/-!
# Translation theory interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

class ArrowLaws (A : Slots G ι S) : Prop where
  res_bij (h : A.Scene) (P Q : Chart G ι) (F : MP G ι)
      (hp : F.mass < P.width) (hq : F.mass < Q.width) :
    Set.BijOn (A.res Q F) {a | A.Horizontal P Q a}
      {a | A.Horizontal (P.cut F) (Q.cut F) a}
  res_arrowIso (h : A.Scene) {P Q P' Q' : Chart G ι} {a b}
      (ha : A.Horizontal P Q a) (hb : A.Horizontal P' Q' b)
      {F F' : MP G ι} (he : F.mass = F'.mass)
      (hp : F.mass < P.width) (hq : F.mass < Q.width)
      (hp' : F'.mass < P'.width) (hq' : F'.mass < Q'.width) :
    A.ArrowIso (P.cut F) (Q.cut F) (A.res Q F a) (P'.cut F') (Q'.cut F') (A.res Q' F' b) ↔
      A.ArrowIso P Q a P' Q' b
  countable (h : A.Scene) {P Q a} (ha : A.Good P Q a) :
    {i | ¬ A.OntoAt P Q a i}.Countable

namespace Scene
export ArrowLaws (res_bij res_arrowIso)
end Scene

namespace Good
export ArrowLaws (countable)
end Good

end Slots

class ArrowTheory : Prop extends Detection where
  arrows {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Uncountable ι]
    {S : Space} (A : Slots G ι S) : A.ArrowLaws

attribute [instance low] ArrowTheory.arrows

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
