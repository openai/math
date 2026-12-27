module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.HarmonicBasic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Barrier used for amplification, as in Ad (OpenAI,
*Adelic comparison for tensors and Hodge filtrations*) F.8.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase

open RS Real Set Metric Filter
open scoped Topology

private theorem harm_log {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : f z ≠ 0) :
    HarmAt (fun w => log ‖f w‖) z := by
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h|h
  · simpa only [Complex.log_re] using (holAt_complex.mpr (hf.clog h)).re
  · simpa only [Complex.log_re, Pi.neg_apply, norm_neg] using
      (holAt_complex.mpr (hf.neg.clog h)).re

private def b (L : ℝ) (z : ℂ) : ℝ :=
  2*(L+1 + log ‖z-1‖) - log ‖z‖

private theorem b_lower {L : ℝ} (hL : 0 ≤ L) {z : ℂ} (hz : z ≠ 0)
    (hd : exp (-L) ≤ ‖z-1‖) :
    |log ‖z‖| ≤ b L z := by
  have hd0 := (exp_pos _).trans_le hd
  have hd1 := log_le_log (exp_pos _) hd
  rw [log_exp] at hd1
  have h1 : 1 ≤ ‖z-1‖ * exp L := by rwa [← div_le_iff₀ (exp_pos _), one_div, ← exp_neg]
  have h2 : ‖z-1‖ ≤ ‖z-1‖ * exp L := le_mul_of_one_le_right hd0.le (one_le_exp hL)

  have hu : ‖z‖ ≤ ‖z-1‖ * exp (L+1) := by
    have ht : ‖z‖ ≤ ‖z-1‖ + 1 := by simpa using norm_add_le (z-1) 1
    rw [exp_add, ← mul_assoc]
    nlinarith [add_one_le_exp 1]
  have h3 := log_le_log (norm_pos_iff.mpr hz) hu
  rw [log_mul hd0.ne' (exp_pos _).ne', log_exp] at h3
  unfold b
  rw [abs_le]
  constructor <;> linarith

private theorem b_unit {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ L, b L z ≤ 2*(L+2) := by
  intro L
  rw [b, hz, log_one]
  by_cases h : z=1
  · rw [h, sub_self, norm_zero, log_zero]
    linarith
  have hd : ‖z-1‖ ≤ 1+1 := (norm_sub_le ..).trans (by simp [hz])
  linarith [log_le_sub_one_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))]

private theorem b_harm {L : ℝ} {z : ℂ} (hz : z ≠ 0) (hd : exp (-L) ≤ ‖z-1‖) :
    HarmAt (b L) z :=
  (harmAt_const.fun_add
    (harm_log (analyticAt_id.sub analyticAt_const)
      (norm_pos_iff.mp ((exp_pos _).trans_le hd))) |>.mul 2).fun_sub
        (harm_log analyticAt_id hz)


theorem amplify {f : ℂ → ℝ} (hf : ∀ z, z ≠ 0 → SubAt f z)
    {A B C L : ℝ} (hA : 0 < A) (hL : 0 ≤ L)
    (growth : ∀ z, z ≠ 0 → f z ≤ C + A * |log ‖z‖|)
    (start : ∀ z, z ≠ 0 → ‖z-1‖ ≤ exp (-L) → f z ≤ B)
    (z : ℂ) (hz : ‖z‖ = 1) :
    f z ≤ B + 4*A*(L+2) := by
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  rcases le_total ‖z-1‖ (exp (-L)) with h|hd
  · exact (start z hz0 h).trans (le_add_of_nonneg_right (by positivity))
  let R := max 0 ((C-B)/A)
  have hR : 0 ≤ R := le_max_left ..
  have hc : C-B ≤ R*A := (div_le_iff₀ hA).mp (le_max_right ..)
  let S : Set ℂ :=
    {w | ‖w‖ ≤ exp R} ∩ ({w | exp (-R) ≤ ‖w‖} ∩ {w | exp (-L) ≤ ‖w-1‖})
  have hk : IsCompact S := by
    apply (isCompact_closedBall (0:ℂ) (exp R)).of_isClosed_subset
    · exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le continuous_const (by fun_prop)).inter
          (isClosed_le continuous_const (by fun_prop)))
    · intro w hw
      exact mem_closedBall_zero_iff.mpr hw.1

  have ne0 (w) (hw : w ∈ S) : w ≠ 0 :=
    norm_pos_iff.mp ((exp_pos _).trans_le hw.2.1)
  have hs : S ≠ univ := fun e => ne0 0 (e.symm ▸ mem_univ _) rfl
  have hsub : SubOn (fun w => f w - 2*A*(b L w)) S :=
    fun w hw => (hf w (ne0 w hw)).fun_sub
      ((b_harm (ne0 w hw) hw.2.2).mul _)
  suffices f z - 2*A*(b L z) ≤ B by
    linarith [mul_le_mul_of_nonneg_left (b_unit hz L) (show 0 ≤ 2*A by positivity)]
  have hzS : z ∈ S :=
    ⟨hz.trans_le (one_le_exp hR), (exp_le_one_iff.mpr (neg_nonpos.mpr hR)).trans (le_of_eq hz.symm), hd⟩
  refine (hsub.mono interior_subset).le_of_frontier hsub.continuousOn hk hs ?_ z hzS
  intro w fw
  have hw := frontier_subset_iff_isClosed.mpr hk.isClosed fw
  have hl := b_lower hL (ne0 w hw) hw.2.2
  by_contra! hb
  apply fw.2
  rw [mem_interior_iff_mem_nhds]

  have hR' : |log ‖w‖| < R := by
    rw [← mul_lt_mul_iff_left₀ hA]
    linarith [growth w (ne0 w hw), mul_le_mul_of_nonneg_left hl hA.le]
  have hw0 := norm_pos_iff.mpr (ne0 w hw)
  have hd' : exp (-L) < ‖w-1‖ := by
    by_contra! he
    have := mul_nonneg (show 0 ≤ 2*A by positivity) ((abs_nonneg _).trans hl)
    linarith [start w (ne0 w hw) he]
  have h1 := (lt_log_iff_exp_lt hw0).mp (abs_lt.mp hR').1
  have h2 := (log_lt_iff_lt_exp hw0).mp (abs_lt.mp hR').2
  have ct : ContinuousAt (fun z : ℂ => ‖z-1‖) w := by fun_prop
  filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds h1 h2),
    ct.eventually (Ioi_mem_nhds hd')] with y h h'
  exact ⟨h.2.le, h.1.le, (show exp (-L) < ‖y-1‖ from h').le⟩



/-- Transfer a bound on a tiny disk to the imaginary axis using
periodicity and controlled slope at infinity. -/
theorem amplify_periodic {f : ℂ → ℝ} (hf : ∀ z, SubAt f z)
    (period : ∀ z w, Complex.exp z = Complex.exp w → f z = f w)
    {A B C L : ℝ} (hA : 0 < A) (hL : 0 ≤ L)
    (growth : ∀ z, f z ≤ C + A * |z.re|)
    (start : ∀ z, ‖z‖ ≤ exp (-L) → f z ≤ B)
    (z : ℂ) (hz : z.re = 0) :
    f z ≤ B + 4*A*(L+3) := by
  rw [period z (Complex.log (Complex.exp z))
    (Complex.exp_log (Complex.exp_ne_zero z)).symm,
    show L+3 = L+1+2 by ring]
  refine amplify (f:=f ∘ Complex.log) (C:=C) ?_ hA (by linarith) ?_ ?_ _ (by simp [Complex.norm_exp, hz])
  · intro w hw
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hw with h|h
    · exact (hf _).comp (holAt_complex.mpr (analyticAt_clog h))
    · let g : ℂ → ℂ := fun x => Complex.log (-x) + Complex.log (-1)
      have hg : HolAt g w := holAt_complex.mpr
        ((analyticAt_id.neg.clog h).add analyticAt_const)
      refine ((hf _).comp hg).congr ?_
      filter_upwards [eventually_ne_nhds hw] with x hx
      exact period _ _ (by simp [g, Complex.exp_add, Complex.exp_log, hx])
  · intro w _
    simpa [Complex.log_re] using growth (Complex.log w)
  · intro w _ hw
    rw [neg_add, exp_add, exp_neg 1, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at hw
    have h2 := add_one_le_exp 1
    have h1 : exp (-L) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hL)
    have h0 := norm_nonneg (w-1)
    have h := Complex.norm_log_one_add_half_le_self (z:=w-1) (by nlinarith)
    rw [show 1+(w-1)=w by ring] at h
    exact start _ (by nlinarith)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Phase
