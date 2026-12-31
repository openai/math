module

public import OAI.NumberTheory.Langlands.FlagScore
public import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Finite grid realization of two finite-step scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

open Set MeasureTheory

variable {E : Type} [CompleteLattice E] [Ranked E] [CutOK E] {x y : Score E}

private theorem finite_retract (h : x.FiniteStep) :
    ∃ (f : ℝ → ℝ) (hf : Monotone f), x.map f hf = x ∧ (range f).Finite := by
  obtain ⟨n,C,s,_,_,rfl,_⟩ := h.exists_point
  obtain ⟨m,hm⟩ := (finite_range s).bddBelow
  classical
  let k (t : ℝ) := insert m ((Finset.univ.image s).filter (· ≤ t))
  have ne (t) : (k t).Nonempty := Finset.insert_nonempty ..
  let f t := (k t).max' (ne t)
  have hf : Monotone f := by
    intro a b hab
    apply Finset.le_max'
    apply Finset.insert_subset_insert _ (Finset.monotone_filter_right _ _) (Finset.max'_mem _ _)
    exact fun _ _ ht => ht.trans hab
  refine ⟨f,hf,?_, (insert m (Finset.univ.image s)).finite_toSet.subset ?_⟩
  · rw [C.map_point, show f ∘ s = s from ?_]
    funext i
    apply le_antisymm
    · apply Finset.max'_le
      rw [show k _= _ from rfl, Finset.forall_mem_insert]
      exact ⟨hm (mem_range_self i), fun _ h => (Finset.mem_filter.mp h).2⟩
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (by simp))
  · rintro _ ⟨t,rfl⟩
    exact Finset.insert_subset_insert _ (Finset.filter_subset ..) ((k t).max'_mem _)

theorem finite_pair (hx : x.FiniteStep) (hy : y.FiniteStep) :
    ∃ (Ω : Type) (_ : PartialOrder Ω) (_ : Fintype Ω) (_ : MeasurableSpace Ω)
      (_ : MeasurableSingletonClass Ω) (G : Grid Ω E) (f g : Ω → ℝ),
      G.Realizes x f ∧ G.Realizes y g := by
  obtain ⟨a,am,ax,ha⟩ := finite_retract hx
  obtain ⟨b,bm,by',hb⟩ := finite_retract hy
  let p : ℝ × ℝ → range a × range b := fun z =>
    (⟨a z.1, mem_range_self _⟩, ⟨b z.2, mem_range_self _⟩)
  have pm : Monotone p := fun _ _ h => ⟨am h.1,bm h.2⟩
  have hp : Measurable p := ((am.measurable.comp measurable_fst).subtype_mk).prodMk
    ((bm.measurable.comp measurable_snd).subtype_mk)
  let := ha.fintype
  let := hb.fintype
  refine ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,
    (x.pairGrid y).map p hp pm,fun z => z.1,fun z => z.2,?_,?_⟩
  · apply (Grid.realizes_map_iff _ _ _ (measurable_of_finite _) _).mpr
    swap; exact fun _ _ h => h.1
    simpa only [ax] using (x.realizes_fst y).map a am
  · apply (Grid.realizes_map_iff _ _ _ (measurable_of_finite _) _).mpr
    swap; exact fun _ _ h => h.2
    simpa only [by'] using (x.realizes_snd y).map b bm

end Descent
end OAI.NumberTheory.Langlands.BlochKato
