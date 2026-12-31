module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Deck.DeckDetection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Countable detection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}

lemma Generated.detects (h : A.Generated) {T : Set (MP G ι)}
    (test : ∀ (D L : A.Deck) (a : Cut S), a.Hom D.obj L.obj →
      (∀ X ∈ T, D.Pass L a X) → ∀ X, D.Pass L a X) :
    A.Detects T where
  passive hi hj di dj ha := test ⟨h,_,_,hi,di.symm⟩ ⟨h,_,_,hj,dj.symm⟩ _ ha
  horizontal {P Q a} ha ht := by
    have d (P : Chart G ι) : Apart (Cut.unit.ivl : Ivl S) P :=
      (P.supported.apart (.ivlI .unitK)).symm
    let D (P) : A.Deck := ⟨h,P,_,Ivl.bare_unit,d P⟩
    have obj (P) : (D P).obj = A.obj P := Ivl.tensor_unit _
    have flag (P X) : (D P).flag X = A.slot P X := Ivl.cyl_unit (h.mds.has_slot ..)
    refine ⟨ha,?_⟩
    simpa only [Deck.Pass,obj,flag] using test (D P) (D Q) a (by rw [obj,obj]; exact ha)
      (by simpa only [Deck.Pass,flag])

variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry] [Infinite ι]

lemma Seams.countable_tests (h : A.Seams)
    {E : Set ι} (he : E.Infinite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, A.Detects T ∧ T.Countable ∧
      ∀ X ∈ T, X.mass < δ ∧ ∃ i ∈ E, ∃ f, Finsupp.single i f = X := by
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Profile G) :=
    Profile.isInducing_toL1.secondCountableTopology
  obtain ⟨s,sub,cs,hs⟩ := he.exists_subset_countable_infinite
  let Tiny := {f : Profile G // f.mass < δ}
  obtain ⟨t,ct,ht⟩ := TopologicalSpace.exists_countable_dense Tiny
  let embed (i : ι) (f : Tiny) : MP G ι := .single i f.val
  refine ⟨⋃ i ∈ s, embed i '' t, ?_, cs.biUnion (fun _ _ => ct.image _), ?_⟩
  · apply h.toGenerated.detects
    intro D L a ha test
    refine Deck.Scout.pass ⟨ha, hs.mono ?_⟩ h
    intro i hi f
    refine small_induction hδ (P := fun f => D.Pass L a (.single i f)) ?_ ?_ f
    · intro _ _ hx hy
      rw [MP.single_sup]
      exact Deck.pass_sup ha hx hy
    intro f hf
    have ec : Continuous (embed i) := by
      apply Isometry.continuous
      rw [isometry_iff_dist_eq]
      exact fun x y => MP.dist_single i x.val y.val
    have sub : t ⊆ embed i ⁻¹' {X | D.Pass L a X} :=
      fun x hx => test (embed i x) (Set.mem_iUnion₂.mpr ⟨i,hi,x,hx,rfl⟩)
    have e := closure_minimal sub ((Deck.closed_pass D L a).preimage ec) (ht ⟨f,hf⟩)
    exact e
  intro X hx
  obtain ⟨i,hi,f,_,rfl⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨by simpa [embed] using f.property, i,sub hi,_,rfl⟩

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
