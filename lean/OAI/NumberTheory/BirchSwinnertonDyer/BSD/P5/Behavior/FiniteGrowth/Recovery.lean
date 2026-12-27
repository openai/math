module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Recenter


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

variable {L : ℂ → ℂ} {T S : ℝ}

def core (T : ℝ) (z : ℂ) : ℂ :=
  correction (m T) ((T-z)/T) - log T

def beam (T : ℝ) (w z : ℂ) : ℂ :=
  log ‖primary (m T) (T/(T-w))‖ + Complex.log (1-z/w) +
    correction (m T) (ratio T w z) - correction (m T) (T/(T-w))

lemma core_analytic (T z) : AnalyticAt ℂ (core T) z :=
  ((analytic_correction ..).comp (analyticAt_const.sub analyticAt_id).div_const).sub
    analyticAt_const

lemma core_re (tp : 0 < T) (hz : z ≠ 0) :
    log ‖z‖ + (core T z).re = raw T 0 z := by
  rw [core,raw, ratio,log_primary_ratio _ (by exact_mod_cast tp.ne') hz,
    sub_zero,sub_zero, Complex.norm_real, Real.norm_of_nonneg tp.le,
    Complex.sub_re, Complex.ofReal_re]
  ring

lemma core_im (tp : 0 < T) : (core T 0).im = 0 := by
  rw [core, sub_zero, div_self (by exact_mod_cast tp.ne')]
  simp [correction, Complex.im_sum]

lemma beam_analytic (hlt : ‖z‖ < ‖w‖) : AnalyticAt ℂ (beam T w) z := by
  have h : 1-z/w ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
    rw [Complex.sub_re,Complex.one_re, sub_pos]
    apply (Complex.re_le_norm _).trans_lt
    rw [norm_div]
    exact (div_lt_one ((norm_nonneg z).trans_lt hlt)).mpr hlt
  exact ((analyticAt_const.add ((analyticAt_const.sub analyticAt_id.div_const).clog h)).add
    ((analytic_correction ..).comp (analyticAt_const.sub analyticAt_id).div_const)).sub
      analyticAt_const

lemma beam_re (hw : w ≠ 0) (ht : (T:ℂ) ≠ w) (hz : z ≠ w) :
    (beam T w z).re = raw T w z := by
  have zero := log_primary_ratio (m T) ht hw.symm
  rw [sub_zero, zero_sub, norm_neg] at zero
  have e : 1-z/w = -((z-w)/w) := by field_simp; ring
  rw [beam, raw, ratio, log_primary_ratio _ ht hz, zero]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.log_re]
  rw [e,norm_neg,norm_div, log_div
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)) (norm_ne_zero_iff.mpr hw)]
  ring

lemma beam_im (T w) : (beam T w 0).im = 0 := by simp [beam,ratio]

lemma formula (T : ℝ) :
    recover (residue P) T = fun z =>
      residue P 0 * core T z + ∑ w ∈ (h.atoms T).erase 0, residue P w * beam T w z := by
  funext z
  change residue P 0 * core T z +
    ∑ᶠ w ∈ closedBall (0:ℂ) T \ {0}, residue P w * beam T w z = _
  congr 1
  have mem w : w ∈ (h.atoms T).erase 0 ↔
      w ∈ closedBall (0:ℂ) T \ {0} ∧ residue P w ≠ 0 := by
    simp only [Finset.mem_erase,h.mem_atoms, Set.mem_sdiff, mem_closedBall,
      dist_zero_right, mem_singleton_iff]; tauto
  exact finsum_mem_eq_sum_of_subset _
    (fun w hw => (mem w).mpr ⟨hw.1, fun e => hw.2 (by simp [e])⟩)
    (fun w hw => ((mem w).mp hw).1)

def Clear (P : ℂ → ℝ) (S : ℝ) := ∀ z ∈ closedBall (0:ℂ) S, z ≠ 0 → residue P z = 0

include h in
lemma recover_analytic (c : Clear P S) (T : ℝ) :
    AnalyticOnNhd ℂ (recover (residue P) T) (closedBall 0 S) := by
  rw [h.formula]
  intro z hz
  have term w (hw : w ∈ (h.atoms T).erase 0) : AnalyticAt ℂ (beam T w) z := by
    obtain ⟨ne,hw⟩ := Finset.mem_erase.mp hw
    have hw' : w ∉ closedBall (0:ℂ) S := fun hm => (h.mem_atoms.mp hw).2 (c _ hm ne)
    simp only [mem_closedBall, dist_zero_right, not_le] at hz hw'
    exact beam_analytic (hz.trans_lt hw')
  apply (analyticAt_const.mul (core_analytic T z)).add
  fun_prop

include h in
lemma recover_im (tp : 0 < T) : (recover (residue P) T 0).im = 0 := by
  simp only [h.formula,Complex.add_im,Complex.im_sum,Complex.im_ofReal_mul,
    core_im tp, beam_im, mul_zero, Finset.sum_const_zero, add_zero]

lemma recover_re (tp : 0 < T) (ht : residue P T = 0) (hz : z ≠ 0) (hr : residue P z = 0) :
    residue P 0 * log ‖z‖ + (recover (residue P) T z).re = h.burst T z := by
  rw [h.formula T, Complex.add_re, Complex.re_ofReal_mul, ← add_assoc,
    ← mul_add, core_re tp hz, Complex.re_sum]
  have eq w (hw : w ∈ (h.atoms T).erase 0) :
      (residue P w * beam T w z).re = residue P w * raw T w z := by
    obtain ⟨ne,hw⟩ := Finset.mem_erase.mp hw
    have nh := (h.mem_atoms.mp hw).2
    rw [Complex.re_ofReal_mul, beam_re ne (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)]
  rw [Finset.sum_congr rfl eq]
  by_cases mem : 0 ∈ h.atoms T
  · exact (h.atoms T).add_sum_erase (fun w => residue P w * raw T w z) mem
  · have he : residue P 0 = 0 := by
      by_contra ne; exact mem (h.mem_atoms.mpr ⟨by simpa using tp.le, ne⟩)
    rw [he, zero_mul, Finset.erase_eq_of_notMem mem, zero_add]
    rfl

lemma center_clear (hp : Atomic P) (c : Clear P S) :
    HarmonicOnNhd (centered P 0) (closedBall 0 S) := by
  have e : centered P 0 = peel P {0} := by ext; simp [centered,peel]
  rw [e]
  intro z hz
  apply peel_harmonicAt hp
  intro ne
  rw [Finset.mem_singleton]
  exact not_not.mp fun hn => ne (c z hz hn)

lemma larger_core (hp : Atomic P) (rp : 0 < R) (c : Clear P R) :
    ∃ S, R < S ∧ Clear P S ∧
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall 0 S) ∧
        F 0 = regular P 0 ∧ ∀ z ∈ closedBall 0 S,
          (F z).re = regular P z - residue P 0 * log ‖z‖ := by
  let U := {z : ℂ | z ≠ 0 → residue P z = 0}
  have ho : IsOpen U := by
    apply (mem_codiscrete'.mp _).1
    exact mem_of_superset hp.codiscrete_residue fun z hz _ => by simpa using hz
  have sub : closedBall 0 R ⊆ U := fun _ hz => c _ hz
  obtain ⟨δ,hd,hδ⟩ := (isCompact_closedBall ..).exists_cthickening_subset_open ho sub
  rw [cthickening_closedBall hd.le rp.le] at hδ
  have ha := center_clear hp (S := δ+R) (fun _ hz => hδ hz)
  obtain ⟨F,hF,e⟩ := (ha.mono ball_subset_closedBall).exists_analyticOnNhd_ball_re_eq
  obtain ⟨S,lo,hi⟩ := exists_between (show R < δ+R by linarith)
  have at0 : (F 0).re = regular P 0 := by
    simpa [centered] using e (mem_ball_self (rp.trans (lo.trans hi)))
  refine ⟨S,lo,fun _ hz => hδ (closedBall_subset_closedBall hi.le hz),
    fun z => F z - F 0 + regular P 0, fun z hz => ?_, by simp, fun z hz => ?_⟩
  · exact ((hF z (closedBall_subset_ball hi hz)).sub analyticAt_const).add analyticAt_const
  · simpa [centered,at0] using e (closedBall_subset_ball hi hz)

lemma conjugate_bound (rp : 0 < R) (hi : R < S) :
    ∃ D : ℝ, ∀ (F : ℂ → ℂ) (ε : ℝ), AnalyticOnNhd ℂ F (closedBall 0 S) →
      (F 0).im = 0 → (∀ z ∈ closedBall 0 S, |(F z).re| ≤ ε) →
      ∀ z ∈ closedBall 0 R, ‖F z‖ ≤ D * ε := by
  obtain ⟨C,hc,hC⟩ := tw_bound (sub_pos.mpr hi)
  refine ⟨C*R + 1, fun F ε ha him hb z hz => ?_⟩
  have h0 : ‖F 0‖ ≤ ε := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simpa [him] using hb 0 (mem_closedBall_self (rp.trans hi).le)
  have sub : closedBall (0:ℂ) R ⊆ closedBall 0 S := closedBall_subset_closedBall hi.le
  have hd x (hx : x ∈ closedBall (0:ℂ) R) : ‖deriv F x‖ ≤ C * ε := by
    have sub' : closedBall x (S-R) ⊆ closedBall 0 S := by
      apply closedBall_subset_closedBall'
      rw [mem_closedBall] at hx; linarith
    rw [← twPartial_eq_deriv (ha x (sub hx)).differentiableAt.hasDerivAt]
    exact hC _ _ _ (fun w hw => (ha w (sub' hw)).harmonicAt_re) (fun w hw => hb w (sub' hw))
  have delta := (convex_closedBall ..).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (ha x (sub hx)).differentiableAt) hd (mem_closedBall_self rp.le) hz
  have ep : 0 ≤ ε := (norm_nonneg _).trans h0
  calc
    _ ≤ ‖F z - F 0‖ + ‖F 0‖ := norm_le_norm_sub_add ..
    _ ≤ C * ε * R + ε := add_le_add (delta.trans (by
      gcongr
      simpa using hz)) h0
    _ = _ := by ring

lemma recovery (f : Full P) (g : Faint P L) :
    Recovery (regular P) (residue P) := by
  intro R rp c
  have hg := of_full f
  obtain ⟨S,hi,cs,F,ha,h0,hF⟩ := larger_core f.atomic rp c
  have sp := rp.trans hi
  obtain ⟨D,hD⟩ := conjugate_bound rp hi
  obtain ⟨B,hB⟩ := hg.burst_decay g f.loud sp.le
  have sub : closedBall (0:ℂ) R ⊆ closedBall 0 S := closedBall_subset_closedBall hi.le
  refine ⟨F,ha.mono sub,h0,fun z hz => hF z (sub hz), D*B, ?_⟩
  filter_upwards [hB, eventually_gt_atTop (1/2)] with T hT ht
  have tp : 0 < T := by linarith
  have hm := g.calm.zero (z := T) ht
  let G := F - recover (residue P) T
  have an : AnalyticOnNhd ℂ G (closedBall 0 S) := ha.sub (hg.recover_analytic cs T)
  have im : (G 0).im = 0 := by simp [G,h0,hg.recover_im tp]
  have bound z (hz : z ∈ closedBall 0 S) (ne : z ≠ 0) :
      |(G z).re| ≤ B * rate T := by
    have hr := cs z hz ne
    unfold G
    rw [Pi.sub_apply,Complex.sub_re,hF z hz, sub_sub, hg.recover_re tp hm ne hr]
    exact hT z (by simpa using hz) hr
  intro z hz
  rw [mul_assoc]
  apply hD G (B * rate T) an im _ z hz
  intro w hw
  by_cases ne : w ≠ 0
  · exact bound w hw ne
  push Not at ne; subst w
  have cont : ContinuousAt (fun w => |(G w).re|) 0 :=
    (Complex.continuous_re.continuousAt.comp (an _ hw).continuousAt).abs
  refine le_of_tendsto (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  rw [eventually_nhdsWithin_iff]
  exact (eventually_mem_set.mpr (closedBall_mem_nhds (0:ℂ) sp)).mono fun w hw => bound w hw

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
