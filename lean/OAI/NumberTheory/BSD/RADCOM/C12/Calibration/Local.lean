module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! A convenience lemma for finite measurable partition arguments. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C12

open Set Topology

/-- A property of measurable sets that is stable under disjoint
union, and holds on all small enough sets, holds on any
relatively compact measurable set. -/
lemma of_local_measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {K A : Set X}
    (hK : IsCompact K) (ha : MeasurableSet A) (hle : A ⊆ K)
    (P : Set X → Prop) (he : P ∅)
    (hu : ∀ ⦃s t⦄, MeasurableSet s → MeasurableSet t → Disjoint s t →
      P s → P t → P (s ∪ t))
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ U → P s) :
    P A := by
  have key : ∃ B, MeasurableSet B ∧ K ⊆ B ∧
      ∀ ⦃s⦄, MeasurableSet s → s ⊆ A → s ⊆ B → P s := by
    refine hK.induction_on ⟨_,.empty,Subset.rfl,?_⟩ ?_ ?_ ?_
    · rintro s - - h
      simpa only [subset_empty_iff.mp h] using he
    · rintro _ _ h ⟨B,hb,le,f⟩
      exact ⟨_,hb,h.trans le,f⟩
    · rintro _ _ ⟨B,hb,b,f⟩ ⟨C,hc,c,g⟩
      refine ⟨_,hb.union hc,union_subset_union b c,?_⟩
      intro s hs sa h
      rw [← inter_union_sdiff s B]
      exact hu (hs.inter hb) (hs.diff hb) disjoint_inf_sdiff
        (f (hs.inter hb) (inter_subset_left.trans sa) inter_subset_right)
        (g (hs.diff hb) (sdiff_subset.trans sa)
          (fun _ hx => (h hx.1).resolve_left hx.2))
    · intro x hx
      obtain ⟨U,u,f⟩ := hl x hx
      obtain ⟨V,v,o,hx⟩ := mem_nhds_iff.mp u
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (o.mem_nhds hx),V,o.measurableSet,
        Subset.rfl, fun _ hs sa h => f hs sa (h.trans v)⟩
  obtain ⟨_,_,le,f⟩ := key
  exact f ha Subset.rfl (hle.trans le)

end OAI.NumberTheory.BSD.RADCOM.C12
