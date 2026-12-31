module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Mass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous variation of densities
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

theorem continuous_integral {I : Band} (hi : I.Pos) (f : ℝ → ℝ → ℝ)
    (hc : ContinuousOn f.uncurry {p | 0 < p.2}) :
    Continuous (fun t => I.integral (f t)) := by
  let g (t r : ℝ) := f t (max I.lo r)
  have hg : Continuous (Function.uncurry g) := by
    exact hc.comp_continuous (continuous_fst.prodMk (continuous_const.max continuous_snd))
      (fun p => lt_of_lt_of_le hi (le_max_left ..))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg _ _).congr
    (fun t => Band.integral_congr (fun r hr => by simp [g, max_eq_right (show I.lo ≤ r from hr.1)]))

theorem negative_slack {I : Band} {f : ℝ → ℝ} (hc : ContinuousOn f I.range)
    (h : ∀ r ∈ I.range, f r < 0) (w : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ I.range, f r + ε * w < 0 := by
  obtain ⟨x, hx, hx'⟩ := (show IsCompact I.range from isCompact_Icc).exists_isMaxOn ⟨_, I.lo_mem⟩ hc
  have : Continuous (fun ε => f x + ε * w) := by fun_prop
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hε'⟩ := (hpos.and ((this.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually (gt_mem_nhds (by simpa using h x hx)))).exists
  exact ⟨ε, hε, fun r hr => (add_le_add (hx' hr) le_rfl).trans_lt hε'⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
