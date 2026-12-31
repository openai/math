module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellSeparation

/-! A presentation of any cell by proper half-spaces. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Cell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Presentation by strict half-space inequalities, with a strictly negative
intercept present if noncentral. We do not demand irredundancy. -/
theorem exists_facets (c : Cell E) :
    ∃ s : Finset (E × ℝ),
      (∀ z : E, z ∈ c ↔ ∀ i ∈ s, ⟪i.1, z⟫ < i.2) ∧
      (∀ i ∈ s, i.1 ≠ 0) ∧ (¬c.IsCentral → ∃ i ∈ s, i.2 < 0) := by
  classical
  by_cases hbot : c = ⊥
  · subst c
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨{(v, -1), (-v, -1)}, fun z => ?_, by simp [hv], fun _ => ⟨(v, -1), by simp⟩⟩
    simp only [not_mem_bot, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, inner_neg_left, false_iff]
    rintro ⟨_, _⟩; linarith
  obtain ⟨x, hx⟩ := ne_bot_iff.mp hbot
  obtain ⟨s, hs⟩ := c.finite_half
  have mem (z) : z ∈ c ↔ ∀ i ∈ s, ⟪i.1, z⟫ < i.2 := by
    change z ∈ c.carrier ↔ _
    simp only [hs, mem_iInter, mem_half]
  let t := s.filter fun i => i.1 ≠ 0
  have ht : ∀ i ∈ t, i.1 ≠ 0 := fun _ hi => (Finset.mem_filter.mp hi).2
  have mem' (z) : z ∈ c ↔ ∀ i ∈ t, ⟪i.1, z⟫ < i.2 := by
    rw [mem]
    refine ⟨fun h i hi => h i (Finset.mem_filter.mp hi).1, fun h i hi => ?_⟩
    by_cases h0 : i.1 = 0
    · simpa [h0] using (mem x).mp hx i hi
    · exact h i (Finset.mem_filter.mpr ⟨hi, h0⟩)
  by_cases hc : c.IsCentral
  · exact ⟨t, mem', ht, fun h => (h hc).elim⟩
  obtain ⟨v, b, hb, h⟩ := separate_zero hc
  have hv : v ≠ 0 := by
    rintro rfl
    exact hb.not_gt (by simpa using h x hx)
  refine ⟨insert (v,b) t, fun z => ?_, ?_,
    fun _ => ⟨(v,b), Finset.mem_insert_self .., hb⟩⟩
  · rw [Finset.forall_mem_insert, ← mem']
    exact ⟨fun hz => ⟨h z hz, hz⟩, And.right⟩
  · rw [Finset.forall_mem_insert]; exact ⟨hv, ht⟩

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
