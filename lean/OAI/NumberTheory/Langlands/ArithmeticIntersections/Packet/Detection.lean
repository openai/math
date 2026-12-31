module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Horizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cylinder

/-!
# Detection and packet isomorphism interface

P1 stabilization:detection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}

/-- A family of tests detecting horizontality, even relative to passive objects. -/
structure Detects (A : Slots G ι S) (T : Set (MP G ι)) : Prop where
  horizontal {P Q : Chart G ι} {a : Cut S}
    (ha : a.Hom (A.obj P) (A.obj Q))
    (ht : ∀ X ∈ T, a.image (A.slot P X) ≤ A.slot Q X) :
    A.Horizontal P Q a
  passive {P Q : Chart G ι} {I J : Ivl S} {a : Cut S}
    (hi : I.Bare) (hj : J.Bare) (hpi : Apart P I) (hqj : Apart Q J)
    (ha : a.Hom (A.obj P ⊗ᵥ I) (A.obj Q ⊗ᵥ J))
    (ht : ∀ X ∈ T, a.image (A.slotIn P I X) ≤ A.slotIn Q J X)
    (X : MP G ι) :
    a.image (A.slotIn P I X) ≤ A.slotIn Q J X

class DetectionLaws (A : Slots G ι S) : Prop where
  exists_tests (h : A.Seams) {E : Set ι} (he : E.Infinite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, A.Detects T ∧ T.Countable ∧
      ∀ X ∈ T, X.mass < δ ∧ ∃ i ∈ E, ∃ f, Finsupp.single i f = X
  exists_iso (h : A.Scene) {P Q : Chart G ι} (hpq : P.width = Q.width) :
    ∃ a, A.HIso P Q a

namespace Seams
export DetectionLaws (exists_tests)
end Seams

namespace Scene
export DetectionLaws (exists_iso)
end Scene

variable {A : Slots G ι S} {T T' : Set (MP G ι)}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
lemma Detects.mono (h : A.Detects T) (ht : T ⊆ T') : A.Detects T' where
  horizontal ha hx := h.horizontal ha fun _ hm => hx _ (ht hm)
  passive hi hj hpi hqj ha hx := h.passive hi hj hpi hqj ha fun _ hm => hx _ (ht hm)

variable [A.DetectionLaws]

/-- Small slots on infinite epochs detect horizontality. -/
lemma Seams.detects_small (h : A.Seams) {E : Set ι} (he : E.Infinite)
    {δ : ℝ} (hδ : 0 < δ) :
    A.Detects {X | X.mass < δ ∧ ∃ i ∈ E, ∃ f, Finsupp.single i f = X} := by
  obtain ⟨T, hT, _, ht⟩ := h.exists_tests he hδ
  exact hT.mono ht

lemma Seams.detects (h : A.Seams) {E : Set ι} (he : E.Infinite) :
    A.Detects {X | ∃ i ∈ E, ∃ f, Finsupp.single i f = X} :=
  (h.detects_small he zero_lt_one).mono fun _ hx => hx.2

lemma Seams.tests (h : A.Seams) [Infinite ι] :
    ∃ T, A.Detects T ∧ T.Countable := by
  obtain ⟨T, hT, hc, _⟩ := h.exists_tests Set.infinite_univ zero_lt_one
  exact ⟨T, hT, hc⟩

end Slots

class Detection : Prop where
  all {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] [Infinite ι]
    {S : Space} (A : Slots G ι S) : A.DetectionLaws

attribute [instance low] Detection.all

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
