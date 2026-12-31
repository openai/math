module

public import OAI.NumberTheory.Langlands.AdeleDiscrete
import OAI.NumberTheory.Langlands.AdeleBoxBound

/-!
# Additive strong approximation outside one place
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

open Set Classical

namespace Adele

private theorem small (w : Place K) (V : Set w.Comp) (hV : V ∈ 𝓝 0) :
    ∃ r : ℝ, (∃ a, w.abv a = Real.exp r) ∧
      (∀ z : w.Comp, ‖z‖ ≤ Real.exp r → z ∈ V) ∧ (V = w.ring → r = 0) := by
  by_cases h : V = w.ring
  · subst V
    refine ⟨0, ⟨1, by simp⟩, fun z hz => ?_, fun _ => rfl⟩
    rw [Real.exp_zero] at hz
    cases w with
    | finite w => exact hz
    | infinite w => trivial
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨_, ha, a, rfl⟩ := w.denseRange.inter_open_nonempty _
    (isOpen_Ioo.preimage continuous_norm) (NormedField.exists_norm_lt w.Comp hδ)
  change _ < ‖_‖ ∧ ‖_‖ < _ at ha
  rw [w.norm_algebraMap] at ha
  exact ⟨_, ⟨a, (Real.exp_log ha.1).symm⟩, fun z hz => hd (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.trans_lt ((Real.exp_log ha.1).trans_lt ha.2)), fun e => (h e).elim⟩

private theorem large (w : Place K) (R : ℝ) :
    ∃ r : ℝ, R ≤ r ∧ ∃ a, w.abv a = Real.exp r := by
  obtain ⟨_, ha, a, rfl⟩ := w.denseRange.inter_open_nonempty _
    (isOpen_Ioi.preimage continuous_norm) (NormedField.exists_lt_norm w.Comp (Real.exp R))
  change _ < ‖_‖ at ha
  rw [w.norm_algebraMap] at ha
  have hp := (Real.exp_pos _).trans ha
  exact ⟨_, (Real.le_log_iff_exp_le hp).mpr ha.le, a, (Real.exp_log hp).symm⟩

private theorem make_box (v : Place K) (V : (w : Place K) → Set w.Comp)
    (hV : ∀ w, V w ∈ 𝓝 0) (he : ∀ᶠ w in cofinite, V w = w.ring) (C : ℝ) :
    ∃ r : Place K → ℝ, r.HasFiniteSupport ∧ (∀ w : Place K, ∃ a, w.abv a = Real.exp (r w)) ∧
      C ≤ ∑' w, w.weight * r w ∧
      ∀ w ≠ v, ∀ z : w.Comp, ‖z‖ ≤ Real.exp (r w) → z ∈ V w := by
  choose r ha hr hr' using fun w => small w (V w) (hV w)
  let S := ∑' w, if w = v then 0 else w.weight * r w
  obtain ⟨t, ht, hat⟩ := large v ((C - S) / v.weight)
  let r' w := if w = v then t else r w
  have he' : ∀ᶠ w in cofinite, r' w = 0 := by
    filter_upwards [he, eventually_cofinite_ne v] with w h hw
    exact (ite_eq_right hw).trans (hr' w h)
  refine ⟨r', he', ?_, ?_, fun w hw => by simpa [r', hw] using hr w⟩
  · intro w
    unfold r'
    split
    · next h => exact h ▸ hat
    · exact ha _
  · have hs : Summable (fun w : Place K => w.weight * r' w) :=
      summable_of_hasFiniteSupport (eventually_cofinite.mp (he'.mono (fun w h => by simp [h])))
    have : (∑' w, if w = v then 0 else w.weight * r' w) = S :=
      tsum_congr fun w => by by_cases h : w = v <;> simp [r', h]
    rw [hs.tsum_eq_add_tsum_ite v, this, show r' v = t by simp [r']]
    rw [div_le_iff₀' v.weight_pos] at ht
    linarith

/-- Strong approximation outside one place. -/
theorem dense_diagonal_single (v : Place K) :
    Dense {z : Adele K | ∃ a : K, ∃ b : v.Comp, algebraMap K _ a + single v b = z} := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  have h : (x - ·) ⁻¹' U ∈ 𝓝 0 :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, ho, h0, he, sub⟩ := RestrictedProduct.exists_box Place.isOpen_ring h
  obtain ⟨C, hc⟩ := Place.exists_box_bound K
  obtain ⟨r, hr, hf, hh, hV⟩ := make_box v V (fun w => (ho w).mem_nhds (h0 w)) he C
  obtain ⟨a, ha⟩ := (hc r hr (fun _ => hf _) hh).2 x x.eventually
  let b := x v - algebraMap K _ a
  let y := algebraMap K _ a + single v b
  refine ⟨y, ?_, a, b, rfl⟩
  have : x - (x - y) ∈ U := by
    refine sub (a := x - y) (fun w => ?_)
    by_cases hw : w = v
    · subst w
      simpa [y, b] using h0 v
    · apply hV w hw
      simpa [y, hw] using ha w
  simpa using this

/-- The image of any local field in A/K is dense. -/
theorem denseRange_mk_single (v : Place K) :
    DenseRange (fun x => (QuotientAddGroup.mk (single v x) : Adele K ⧸ lattice K)) := by
  apply ((QuotientAddGroup.mk'_surjective (lattice K)).denseRange.dense_image
    QuotientAddGroup.continuous_mk (dense_diagonal_single v)).mono
  rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
  exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.mpr (by rw [add_sub_cancel_right]; exact ⟨_, rfl⟩)).symm⟩

end Adele
end OAI.NumberTheory.Langlands
