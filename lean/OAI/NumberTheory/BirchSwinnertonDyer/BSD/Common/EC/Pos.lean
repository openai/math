module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Order
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.Projected

/-! Nonvanishing for the elliptic L in Re s > 1, and positivity here
(specifically for the sign of the leading coefficient). -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Filter Set Complex
open scoped ComplexOrder Topology

variable (E : EC ℚ)


private theorem entireL_log {f} (hf : P7.IsLog E.euler.L f) {z : ℂ} (hz : 1 < z.re) :
    E.entireL z = exp (f (z-1)) := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (g := fun z => exp (f (z-1))) (U := {z | 1 < z.re})
    (fun _ _ => E.entireL_differentiable.analyticAt _) (fun z hz => ?_)
    (convex_halfSpace_gt reCLM.isLinear 1).isPreconnected
    (z₀ := 2) (by norm_num) ?_ hz
  · exact ((hf.analytic _ (show 0 < (z-1).re by simpa)).comp (f := (·-1))
      (analyticAt_id.fun_sub analyticAt_const)).cexp
  · filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 3/2 < (2:ℂ).re))] with y hy
    rw [entireL_eq_L _ hy, hf.exp_eq (by simp; linarith)]; rfl

theorem entireL_ne_zero {z : ℂ} (hz : 1 < z.re) : E.entireL z ≠ 0 := by
  obtain ⟨_,hf⟩ := P7.av_log E
  rw [entireL_log E hf hz]
  exact exp_ne_zero _

theorem entireL_positive (x : ℝ) (hx : 1 < x) : 0 < E.entireL x := by
  obtain ⟨_,hf⟩ := P7.av_log E
  rw [entireL_log E hf hx]
  simpa using hf.exp_pos E.eulerCompatible.good E.eulerCompatible.isReal (sub_pos.mpr hx)

theorem entireL_nonneg_one : 0 ≤ E.entireL 1 := by
  have h : Continuous fun x : ℝ => E.entireL x :=
    E.entireL_differentiable.continuous.comp continuous_ofReal
  simpa using ge_of_tendsto (h.continuousAt (x := 1) |>.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun x (hx : x ∈ Ioi 1) => (E.entireL_positive x hx).le)

theorem hasLead_entireL :
    HasLead (fun z => E.entireL (1+z)) E.analyticRank E.leadingCoeff :=
  (E.hasLead_of_nonzero (fun _ => E.entireL_ne_zero)).1

theorem leadingCoeff_pos : 0 < E.leadingCoeff :=
  (E.hasLead_of_nonzero (fun _ => E.entireL_ne_zero)).2

theorem hasLead_entireL_iff (n : ℕ) (c : ℂ) :
    HasLead (fun z => E.entireL (1+z)) n c ↔
      analyticOrderAt E.entireL 1 = n ∧ iteratedDeriv n E.entireL 1 / n.factorial = c := by
  rw [analyticOrderAt_one, Nat.cast_inj]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨he,rfl⟩ := E.hasLead_entireL.unique h
    obtain rfl := Nat.cast_inj.mp he
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact E.hasLead_entireL

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
