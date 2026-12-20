module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Passing to the limit on a star

Wrapper for the final squeeze. `c` capacity, `v` section volume.
-/

set_option autoImplicit false

public section

open Topology Filter

namespace OAI.NumberTheory.BSD.C09

lemma tendsto_of_star_comparison {α : Type*} {l : Filter α}
    {R c : α → ℝ} (hR : ∀ z, 0 < R z) {v : ℝ} {q err : ℕ → ℝ} {fee : ℝ}
    {size : ℝ} (hs : 0 ≤ size)
    (hv : Tendsto q atTop (𝓝 v)) (he : Tendsto err atTop (𝓝 0))
    (hf : Tendsto (fun z => fee / R z) l (𝓝 0))
    (cmp : ∀ n δ, 0 < δ → ∃ m > 0, ∀ᶠ z in l,
      m * c z ≤ m * R z * (q n + δ * size) + fee ∧
      m * R z * v ≤ m * c z + m * R z * (err n + δ * size) + fee) :
    Tendsto (fun z => c z / R z) l (𝓝 v) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := (ε / 3) / (size + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hw : δ * size < ε / 3 := by
    calc δ * size < δ * (size + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
         _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
  have v₁ : v < v + ε / 3 := lt_add_of_pos_right _ (by positivity)
  obtain ⟨n, hq, he⟩ := (hv.eventually_lt_const v₁ |>.and
    (he.eventually_lt_const (show 0 < ε / 3 by positivity))).exists
  obtain ⟨m, hm, hz⟩ := cmp n δ hδ
  filter_upwards [hz, hf.eventually_lt_const (show 0 < m * (ε / 3) by positivity)] with z hc hfee
  have low : q n + δ * size < v + 2 * ε / 3 := by linear_combination hq + hw
  have high : err n + δ * size < 2 * ε / 3 := by linear_combination he + hw
  rw [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add', sub_lt_comm,
    lt_div_iff₀ (hR z), div_lt_iff₀ (hR z)]
  have fee' := (div_lt_iff₀ (hR z)).mp hfee
  obtain ⟨hc₁, hc₂⟩ := hc
  constructor
  · apply lt_of_mul_lt_mul_left _ hm.le
    have h₁ := mul_lt_mul_of_pos_left low (mul_pos hm (hR z))
    linear_combination hc₁ + fee' + h₁
  · apply lt_of_mul_lt_mul_left _ hm.le
    have h₁ := mul_lt_mul_of_pos_left high (mul_pos hm (hR z))
    linear_combination hc₂ + fee' + h₁

end OAI.NumberTheory.BSD.C09
