module

public import OAI.NumberTheory.Langlands.CorrVariation
public import OAI.NumberTheory.Langlands.StepFunctions

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Set

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

/-- A variation certificate for a step function, counting its cuts. -/
lemma Step.certificate (hf : Step f) :
    ∃ (v : ℝ → ℝ) (B : ℝ), (∀ x, v x ∈ Icc 0 B) ∧
      ∀ x y, x ≤ y → ‖f y - f x‖ ≤ v y - v x := by
  obtain ⟨M, hb⟩ := hf.finite_range.isCompact.exists_bound_of_continuousOn continuousOn_id
  have hm (x) : ‖f x‖ ≤ M := hb _ (mem_range_self _)
  have hM : 0 ≤ M + M := add_nonneg ((norm_nonneg _).trans (hm 0)) ((norm_nonneg _).trans (hm 0))
  obtain ⟨c, hc, h⟩ := hf
  let s (x) := hc.toFinset.filter (fun t => t < x)
  have hs (t x) : t ∈ s x ↔ t ∈ c ∧ t < x := by simp [s]
  refine ⟨fun x => (M+M) * (s x).card, (M+M) * hc.toFinset.card, fun x => ?_, fun x y hxy => ?_⟩
  · exact ⟨mul_nonneg hM (Nat.cast_nonneg _), mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))) hM⟩
  · by_cases he : s x = s y
    · have eq : f x = f y := by
        apply h (mem_univ _) (mem_univ _)
        intro t ht
        rw [← not_lt, ← not_lt]
        have : (t ∈ c ∧ t < x) ↔ (t ∈ c ∧ t < y) := by rw [← hs, ← hs, he]
        apply not_congr; simpa [ht] using this
      simp [eq, he]
    · have hss : s x ⊆ s y := by
        intro t ht
        obtain ⟨ht, hx⟩ := (hs _ _).mp ht
        exact (hs _ _).mpr ⟨ht, hx.trans_le hxy⟩
      have hlt : 1 + ((s x).card : ℝ) ≤ (s y).card := by
        rw [add_comm]
        exact_mod_cast Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hss, he⟩)
      rw [← mul_sub]
      exact (norm_sub_le ..).trans ((add_le_add (hm _) (hm _)).trans
        (le_mul_of_one_le_right hM (le_sub_iff_add_le.mpr hlt)))

theorem IsCorrInput.of_step (hc : HasCompactSupport f) (hf : Step f) : IsCorrInput f := by
  obtain ⟨_, _, hb, hv⟩ := hf.certificate
  exact of_certificate hc hb hv

end OAI.NumberTheory.Langlands
