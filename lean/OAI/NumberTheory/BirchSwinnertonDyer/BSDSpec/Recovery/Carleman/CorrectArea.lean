module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Outline
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman.Correct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Fractions
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman

open MeasureTheory Filter Metric Set Complex
open scoped Topology Real

variable {d : ℕ} {z : ℂ}

def site (d : ℕ) (k : ℤ) : ℂ :=
  -1 + k * (2 * π * I) / Real.log d

lemma site_re (d : ℕ) (k : ℤ) : (site d k).re = -1 := by
  simp only [site, add_re, neg_re, one_re, div_ofReal_re, mul_re, I_re, I_im,
    intCast_im, mul_im, ofReal_im, im_ofNat]
  ring

lemma rate_lb (hd : 1 < d) : 1/2 ≤ Real.log d :=
  le_trans (by linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)] : (1:ℝ)/2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hd))

lemma rate_pos (hd : 1 < d) : 0 < Real.log d := by linarith [rate_lb hd]

lemma site_mul (hd : 1 < d) (k : ℤ) :
    (1 + site d k) * (Real.log d : ℂ) = k * (2 * π * I) := by
  rw [site, ← add_assoc, add_neg_cancel, zero_add, div_mul_cancel₀]
  exact_mod_cast (rate_pos hd).ne'

lemma twist_site (hd : 1 < d) (k : ℤ) : twist d (site d k) = 1 := by
  rw [twist, neg_mul, site_mul hd, exp_neg, exp_int_mul_two_pi_mul_I, inv_one]

lemma index_bound (hd : 1 < d) (k : ℤ) :
    |(k : ℝ)| ≤ ‖site d k‖ * Real.log d := by
  have he := congrArg im (site_mul hd k)
  simp only [re_ofNat, sub_zero, add_im, one_im, zero_add, mul_im, intCast_re, intCast_im,
    zero_mul, I_im, I_re, mul_one, mul_zero, add_zero, mul_re,
    ofReal_re, ofReal_im] at he
  calc
    _ ≤ |(k : ℝ)| * (2*π) := le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.pi_gt_three])
    _ = |(site d k).im| * Real.log d := by
      simpa only [abs_mul, abs_of_pos (rate_pos hd), abs_of_pos Real.pi_pos,
        abs_of_pos (show (0:ℝ)<2 by norm_num)] using congrArg abs he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_im_le_norm _) (rate_pos hd).le

lemma log_lift (hd : 1 < d) (z : ℂ) :
    ∃ k, (site d k - z) * (Real.log d : ℂ) = log (twist d z) := by
  have hn : twist d z ≠ 0 := exp_ne_zero _
  have eq : exp (log (twist d z)) = exp (-(1+z)*(Real.log d : ℂ)) := exp_log hn
  obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp eq
  refine ⟨k, ?_⟩
  rw [hk, ← site_mul hd]
  ring

lemma site_of_twist (hd : 1 < d) (h : twist d z = 1) : ∃ k, z = site d k := by
  obtain ⟨k, hk⟩ := log_lift hd z
  rw [h, log_one] at hk
  have hn : (Real.log d : ℂ) ≠ 0 := by exact_mod_cast (rate_pos hd).ne'
  exact ⟨k, (sub_eq_zero.mp ((mul_eq_zero.mp hk).resolve_right hn)).symm⟩

private lemma near_site (hd : 1 < d) (h : ‖1 - twist d z‖ ≤ 1/2) :
    ∃ k, ‖z - site d k‖ * Real.log d ≤ 3/2 * ‖1 - twist d z‖ := by
  obtain ⟨k,hk⟩ := log_lift hd z
  rw [norm_sub_rev] at h
  have h' := norm_log_one_add_half_le_self h
  rw [add_sub_cancel, ← hk, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos (rate_pos hd), norm_sub_rev, norm_sub_rev (twist d z)] at h'
  exact ⟨k,h'⟩

variable {R : ℝ}

/-- Bound on a disk by charges at the nearby poles. -/
private lemma train_bound (hd : 1 < d) (hR : 2 ≤ R)
    (S : Finset ℤ) (hS : ∀ k, ‖site d k‖ ≤ 2*R → k ∈ S)
    (hz : ‖z‖ ≤ R) :
    ‖train d z‖ ≤ 3 * Real.log d + ∑ k ∈ S, 3 * ‖z - site d k‖⁻¹ := by
  have hl := rate_pos hd
  rw [train, norm_div, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hl]
  have ht : ‖twist d z‖ ≤ 1 + ‖1 - twist d z‖ := by
    simpa only [sub_sub_cancel, norm_one] using norm_sub_le (1:ℂ) (1-twist d z)
  rcases (norm_nonneg (1 - twist d z)).eq_or_lt with he|he
  · rw [← he, div_zero]; positivity
  by_cases h : ‖1 - twist d z‖ ≤ 1/2
  swap
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ he, mul_comm (3:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hl.le
  obtain ⟨k, hk⟩ := near_site hd h
  have hkS : k ∈ S := by
    apply hS
    have : ‖z-site d k‖ ≤ 2 := by nlinarith [rate_lb hd, norm_nonneg (z-site d k)]
    simpa only [sub_sub_cancel] using
      le_trans (norm_sub_le z (z-site d k)) (show _ ≤ 2*R by linarith)
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  apply le_trans _ (Finset.single_le_sum
    (f := fun j => 3 * ‖z-site d j‖⁻¹) (fun j _ => by positivity) hkS)
  have hn : 0 < ‖z-site d k‖ := by
    apply norm_pos_iff.mpr
    intro hzero
    rw [sub_eq_zero.mp hzero, twist_site hd, sub_self, norm_zero] at he
    exact (lt_irrefl _ he)
  rw [← div_eq_mul_inv, div_le_div_iff₀ he hn]
  have ht' : ‖twist d z‖ ≤ 2 := by linarith
  nlinarith [mul_le_mul hk ht' (norm_nonneg _) (show (0:ℝ) ≤ 3/2 * ‖1-twist d z‖ by positivity)]

private lemma site_set (hd : 1 < d) (hR : 2 ≤ R) :
    ∃ S : Finset ℤ, (∀ k, k ∈ S ↔ ‖site d k‖ ≤ 2*R) ∧
      (S.card : ℝ) ≤ 5 * R * Real.log d := by
  let L := 2*R * Real.log d
  have hl : 2 ≤ L := by unfold L; nlinarith [rate_lb hd]
  let S := Finset.Icc (-⌊L⌋) ⌊L⌋
  refine ⟨S.filter (fun k => ‖site d k‖ ≤ 2*R), ?_, ?_⟩
  · intro k
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro hk
    change k ∈ Finset.Icc _ _
    rw [Finset.mem_Icc, ← abs_le, Int.le_floor, Int.cast_abs]
    exact (index_bound hd k).trans
      (mul_le_mul_of_nonneg_right hk (rate_pos hd).le)
  · apply le_trans (Nat.cast_le.mpr (Finset.card_filter_le S _))
    unfold S
    have : (2:ℤ) ≤ ⌊L⌋ := Int.le_floor.mpr (by norm_num; exact hl)
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    nlinarith [Int.floor_le L, show L = 2*R * Real.log d from rfl]

open BSD.P5.Behavior in
lemma train_area (hd : 1 < d) (hR : 2 ≤ R) :
    IntegrableOn (train d) (closedBall 0 R) ∧
    ∫ z in closedBall 0 R, ‖train d z‖ ≤ 123*π * R^2 * Real.log d := by
  obtain ⟨S, hS, hcard⟩ := site_set hd hR
  let B : Set ℂ := closedBall 0 R
  have hb : MeasurableSet B := measurableSet_closedBall
  let g (k : ℤ) (z : ℂ) := 3 * ‖z-site d k‖⁻¹
  have hg (k : ℤ) : Integrable (g k) (volume.restrict B) :=
    ((local_dist_inv _).integrableOn_isCompact (isCompact_closedBall _ _)).const_mul _
  have h1 : Integrable (fun _ => 3 * Real.log d) (volume.restrict B) :=
    continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h2 : Integrable (fun z => ∑ k ∈ S, g k z) (volume.restrict B) :=
    integrable_finsetSum _ (fun k _ => hg k)
  have he (z) (hz : z ∈ B) :
      ‖train d z‖ ≤ 3 * Real.log d + ∑ k ∈ S, g k z :=
    train_bound hd hR S (fun k => (hS k).mpr) (mem_closedBall_zero_iff.mp hz)
  have hi : Integrable (train d) (volume.restrict B) :=
    (h1.add h2).mono' (by
      apply Measurable.aestronglyMeasurable; unfold train twist; fun_prop) ((ae_restrict_mem hb).mono he)
  refine ⟨hi, ?_⟩
  have hR0 : 0 < R := by linarith
  have hk (k : ℤ) (h : k ∈ S) : ∫ z in B, g k z ≤ 3 * (4*π*(2*R)) := by
    unfold g
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine le_trans ?_ (dist_inv_area (c := 0)
      (mem_closedBall_zero_iff.mpr ((hS k).mp h)) (by positivity))
    apply setIntegral_mono_set
    · exact (local_dist_inv _).integrableOn_isCompact (isCompact_closedBall _ _)
    · exact .of_forall (fun z => inv_nonneg.mpr (norm_nonneg _))
    · exact .of_forall (fun _ h => closedBall_subset_closedBall (by linarith) h)
  apply le_trans (setIntegral_mono_on hi.norm (h1.add h2) hb he)
  simp only [Pi.add_apply]
  rw [integral_add h1 h2, integral_finsetSum _ (fun k _ => hg k), polar_const hR0]
  apply le_trans (add_le_add le_rfl (Finset.sum_le_sum hk))
  rw [Finset.sum_const, nsmul_eq_mul]
  apply le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  exact le_of_eq (by ring)

lemma correction_area (T : Target) (N : ℕ) (R : ℝ) (hR : 2 ≤ R) :
    IntegrableOn (correction (tr T) N) (closedBall 0 R) ∧
    ∫ z in closedBall 0 R, ‖correction (tr T) N z‖ ≤
      2000 * amp T * R^2 * N * Real.sqrt N * Real.log N := by
  have h := amp_pos T
  let μ := volume.restrict (closedBall (0:ℂ) R)
  let f (d : ℕ) (z : ℂ) := (a (tr T) d : ℂ) * train d z
  have hf (d) : Integrable (f d) μ := by
    by_cases hd : IsPrimePow d
    · exact (train_area hd.one_lt hR).1.const_mul _
    · simp [f, a_zero hd]
  have hi : Integrable (correction (tr T) N) μ :=
    integrable_finsetSum _ (fun d _ => hf d)
  refine ⟨hi, ?_⟩
  have ht (d) (hdN : d ∈ Finset.range N) :
      ∫ z, ‖f d z‖ ∂μ ≤ (amp T * 4 * Real.sqrt N) * (123*π * R^2 * Real.log N) := by
    have hl := Real.log_natCast_nonneg N
    by_cases hd : IsPrimePow d
    swap
    · simp only [f, a_zero hd, Rat.cast_zero, zero_mul, norm_zero, integral_zero]
      positivity
    have hd0 : (0:ℝ) < d := by exact_mod_cast hd.pos
    rw [Finset.mem_range] at hdN
    simp only [f, norm_mul]
    rw [integral_const_mul]
    apply mul_le_mul _ _ (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
    · rw [← ofReal_ratCast, norm_real, Real.norm_eq_abs]
      exact (a_bound T d).trans (by gcongr)
    · exact (train_area hd.one_lt hR).2.trans (by gcongr)
  apply le_trans (integral_mono hi.norm
    (integrable_finsetSum (Finset.range N) (fun d _ => (hf d).norm)) (fun z => norm_sum_le _ _))
  rw [integral_finsetSum _ (fun d _ => (hf d).norm)]
  apply le_trans (Finset.sum_le_sum ht)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  calc
    _ = (492*π) * amp T * R^2 * N * Real.sqrt N * Real.log N := by ring
    _ ≤ _ := by
      have := Real.log_natCast_nonneg N
      gcongr
      linarith [Real.pi_le_four]

/-- Scale where we ask for trace decoding to work. -/
structure OpenHeight (T : Target) (H : ℕ) : Prop where
  floor : start ≤ H
  size : 10^12 * amp T * (Real.log H)^2 ≤ H
  area : (∫ z in closedBall 0 (4 * (H:ℝ)^3), ‖T.Q z‖) ≤ (H:ℝ)^12 / 2

lemma eventually_open (T : Target) : ∀ᶠ H in atTop, OpenHeight T H := by
  obtain ⟨A,hA,ha⟩ := T.spectrum.mean.exists_pos
  have ht : Tendsto (fun H : ℕ => 4*(H:ℝ)^3) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num)
  filter_upwards [ht.eventually ha.bound, eventually_ge_atTop start,
    ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (128*A*π)), tendsto_natCast_atTop_atTop.eventually
        (((Real.isLittleO_pow_log_id_atTop (n := 2)).const_mul_left (10^12 * amp T)).eventuallyLE)]
    with H hQ hH hlarge hk
  refine ⟨hH, by simpa using (le_abs_self _).trans hk, ?_⟩
  let R := 4 * (H:ℝ)^3
  change ‖(∫ z in closedBall 0 R, ‖T.Q z‖) / (π*R^2)‖ ≤ A * ‖R‖ at hQ
  have hp : (0:ℝ) < H := by linarith [start_re hH]
  have hr : 0 < R := by unfold R; positivity
  rw [Real.norm_eq_abs R, abs_of_pos hr] at hQ
  apply le_trans ((div_le_iff₀ (by positivity : 0 < π*R^2)).mp
    ((le_abs_self _).trans hQ))
  change 128*A*π ≤ (H:ℝ)^3 at hlarge
  unfold R
  linarith [mul_le_mul_of_nonneg_right hlarge (pow_nonneg hp.le 9)]

variable {T : Target} {H N : ℕ}

lemma OpenHeight.amp_bound (h : OpenHeight T H) : 10^12 * amp T ≤ H :=
  (le_mul_of_one_le_right (by have := amp_pos T; positivity)
    (by nlinarith [log_open h.floor])).trans h.size

lemma Q_area (h : OpenHeight T H) (hNH : N ≤ H^2) :
    IntegrableOn (Q T N) (closedBall 0 (4 * (H:ℝ)^3)) ∧
    ∫ z in closedBall 0 (4 * (H:ℝ)^3), ‖Q T N z‖ ≤ (H:ℝ)^12 := by
  let R := 4 * (H:ℝ)^3
  let μ := volume.restrict (closedBall (0:ℂ) R)
  have hH1 : (1:ℝ) ≤ H := by linarith [start_re h.floor]
  have hR : 2 ≤ R := by unfold R; linarith [one_le_pow₀ hH1 (n := 3)]
  obtain ⟨h1,h2⟩ := correction_area T N R hR
  have hi : Integrable T.Q μ :=
    T.spectrum.integrable.integrableOn_isCompact (isCompact_closedBall _ _)
  refine ⟨hi.add h1, ?_⟩
  apply le_trans (integral_mono (hi.add h1).norm (hi.norm.add h1.norm)
    (fun z => norm_add_le _ _))
  simp only [Pi.add_apply]
  rw [integral_add hi.norm h1.norm]
  apply le_trans (add_le_add h.area h2)
  have hn : (N:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hNH
  have hlog : Real.log N ≤ (H:ℝ)^2 :=
    (Real.log_le_self (by positivity)).trans hn
  have hs : Real.sqrt N ≤ H := (Real.sqrt_le_left (by positivity)).mpr hn
  have hl := Real.log_natCast_nonneg N
  have hA : 2000 * amp T ≤ H / 32 := by linarith [amp_pos T, h.amp_bound]
  calc
    _ ≤ (H:ℝ)^12/2 + H / 32 * R^2 * (H:ℝ)^2 * H * (H:ℝ)^2 := by gcongr
    _ = _ := by unfold R; ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Carleman
