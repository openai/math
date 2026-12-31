module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import Mathlib.Analysis.ODE.Gronwall

-- internal

/-!
# Grönwall with infinitesimal errors on finite intervals

With *ordinary* boundedness of the growth rate the exponential
costs are harmless. We use the mathlib bound.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b K : ℝ} {t : ℋ ℝ} {F : ℋ (ℝ → E)}

/-- Stay infinitesimal if speed is controlled up to infinitesimals. -/
theorem cv_gronwall (ht : Ev (t ∈ Icc a b)) (hi : Cv (F a) 0)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Icc a t) → ∀ δ : ℝ, 0 < δ →
      Ev (∃ v, HasDerivAt F v r ∧ ‖v‖ ≤ K * ‖F r‖ + δ)) :
    Cv (F t) 0 := /-impl-/ by
  obtain ⟨u, _, hu⟩ := exists_cv_mem isCompact_Icc ht
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have small := (gronwallBound_continuous_ε 0 K (u-a)).continuousWithinAt (x := 0) (s := Ioi 0)
  rw [ContinuousWithinAt, gronwallBound_ε0_δ0] at small
  obtain ⟨δ, p, q⟩ := (eventually_mem_nhdsWithin.and (small.eventually (gt_mem_nhds he))).exists
  have c : Cv (gronwallBound ‖F a‖ K δ (t-a)) (gronwallBound 0 K δ (u-a)) := by
    have r : Cv ‖F a‖ 0 := by simpa only [norm_zero] using hi.norm
    refine Cv.post (r.prodMk_nhds (hu.sub_const a))
      (f := fun z => gronwallBound z.1 K δ z.2) ?_
    unfold gronwallBound
    split <;> fun_prop
  have d : Ev (∀ r ∈ Icc a t, ∃ v, HasDerivAt F v r ∧ ‖v‖ ≤ K * ‖F r‖ + δ) :=
    Ev.forall_iff.mpr fun r => Ev.imp_iff.mpr fun hr => h r hr δ p
  evt [ht, d, c.ev (gt_mem_nhds q)] with ht d l
  rw [dist_zero_right]
  choose! v D bound using d
  exact lt_of_le_of_lt (norm_le_gronwallBound_of_norm_deriv_right_le
    (fun r hr => (D r hr).continuousAt.continuousWithinAt)
    (fun r hr => (D r (Ico_subset_Icc_self hr)).hasDerivWithinAt) le_rfl
    (fun r hr => bound r (Ico_subset_Icc_self hr)) t ⟨ht.1, le_rfl⟩) l

/-- Approximate linear ODE, including convergence of derivatives. -/
theorem cv_gronwall_linear {f' : ℋ (ℝ → E)} (ht : Ev (t ∈ Icc a b)) (hi : Cv (F a) 0)
    (A : ℝ → E →L[ℝ] E) (hc : Continuous A)
    (h : ∀ r : ℋ ℝ, Ev (r ∈ Icc a b) →
      Ev (HasDerivAt F (f' r) r) ∧ Cv (f' r - A r (F r)) 0) :
    Cv (F t) 0 ∧ Cv (f' t) 0 := /-impl-/ by
  obtain ⟨K, bound⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  have c : Cv (F t) 0 := by
    refine cv_gronwall (K := K) ht hi (fun r hr δ p => ?_)
    have m : Ev (r ∈ Icc a b) := by
      evt [hr, ht]
      exact ⟨hr.1, hr.2.trans ht.2⟩
    obtain ⟨d, e⟩ := h r m
    evt [m, d, Metric.tendsto_nhds.mp e δ p] with m d s
    rw [dist_zero_right] at s
    refine ⟨_, d, (norm_le_insert' _ _).trans (add_le_add ?_ s.le)⟩
    exact (A r).le_of_opNorm_le (bound r m) (F r)
  obtain ⟨_, _, u⟩ := exists_cv_mem isCompact_Icc ht
  have d := Cv.post (u.prodMk_nhds c)
    ((hc.comp continuous_fst).clm_apply continuous_snd).continuousAt
  refine ⟨c, ?_⟩
  simpa only [Function.comp_apply, map_zero, add_zero, sub_add_cancel] using (h t ht).2.add d

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
