module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Testing strong convergence on total sets
-/

public section

namespace OAI.Analysis.Langlands

open Filter Topology

lemma tendsto_clm_of_total {𝕜 E F α : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : α → E →L[𝕜] F} {S : E →L[𝕜] F} {l : Filter α} {C : ℝ}
    (hb : ∀ᶠ a in l, ‖T a‖ ≤ C)
    {s : Set E} (hs : Dense (Submodule.span 𝕜 s : Set E))
    (h : ∀ x ∈ s, Tendsto (fun a => T a x) l (𝓝 (S x))) (x : E) :
    Tendsto (fun a => T a x) l (𝓝 (S x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let D := max 1 (C + ‖S‖)
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x (div_pos (half_pos hε) hd)
  have ht : Tendsto (fun a => T a y) l (𝓝 (S y)) := by
    clear hxy
    induction hy using Submodule.span_induction with
    | mem => exact h _ ‹_›
    | zero => simp only [map_zero]; exact tendsto_const_nhds
    | add _ _ _ _ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
    | smul _ _ _ ih => simp only [map_smul]; exact ih.const_smul _
  filter_upwards [hb, Metric.tendsto_nhds.mp ht _ (half_pos hε)] with a ha hay
  rw [dist_eq_norm_sub] at hxy hay ⊢
  change ‖(T a - S) x‖ < ε
  have hb' : ‖T a - S‖ ≤ D := (norm_sub_le ..).trans
    ((add_le_add_left ha _).trans (le_max_right ..))
  rw [show x = x - y + y from (sub_add_cancel ..).symm, map_add]
  refine (norm_add_le ..).trans_lt ((add_lt_add ?_ hay).trans_eq (add_halves ε))
  exact ((T a - S).le_opNorm _).trans_lt
    ((mul_le_mul_of_nonneg_right hb' (norm_nonneg _)).trans_lt ((lt_div_iff₀' hd).mp hxy))

end OAI.Analysis.Langlands
