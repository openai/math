module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Seed
import Mathlib.Analysis.Complex.Schwarz

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

def lens (B : ℝ) (H : FilterOp) := H (beams B 4 seed)

variable {B : ℝ} {J : ℝ → ℂ} {H : FilterOp} (e : Enhance (B/8) 2 J H)
include e

theorem lens_diff : Differentiable ℂ (lens B H) :=
  e.diff ((enhance_beams B 4).diff diff_seed)

theorem lens_bound (z : ℂ) {c : ℝ} (hc : ∀ v : ℝ, |v| ≤ B/4 → ‖seed (z+I*v)‖ ≤ c) :
    ‖lens B H z‖ ≤ 2*c := by
  have hB : 0 ≤ B := by linarith [e.rad]
  simpa [lens] using (e.comp (enhance_beams B 4)).norm_le diff_seed.continuous z
    (fun v hv => hc v (hv.trans (by rw [abs_of_nonneg (by positivity)]; push_cast; linarith)))

theorem lens_decay {z} (hz : |z.re| ≤ 1/2) :
    ‖lens B H z‖ ≤ 2 * (27000 * Real.exp (B-3*|z.im|)) := by
  refine lens_bound e z (fun v hv => (seed_decay (by simpa using hz)).trans ?_)
  gcongr; simp
  have h : |z.im| ≤ |z.im+v| + |v| := by simpa using abs_sub (z.im+v) v
  linarith [e.rad]

theorem back_lens (s) : back (lens B H) s = wave B J s := by
  rw [lens, (e.comp (enhance_beams B 4)).back_mul diff_seed.continuous line_seed,
    back_seed, wave, mul_assoc]

omit e in
private theorem first {r : ℝ} (hr : 0 < r) {z} (hz : |z.re| ≤ 1/2) :
    ‖fan r 0 seed z‖ ≤ 27000 / r := by
  simp only [fan, ofReal_zero, mul_zero,exp_zero, one_mul]
  simp_rw [show ∀ x, r*(2*x-1)=2*r*x + -r by intro; ring]
  rw [intervalIntegral.integral_comp_mul_add (fun v : ℝ => seed (z+I*v)) (by positivity),
    show 2*r*0 + -r = -r by ring, show 2*r*1 + -r = r by ring,
    intervalIntegral.integral_of_le (by linarith),
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have decay_int : Integrable (fun v : ℝ => Real.exp (-|v|)) := by
    simpa using BSD.P1.integrable_exp_neg_abs zero_lt_one
  have decay : (∫ v : ℝ, Real.exp (-|v|)) = 2 := by
    simpa using BSD.P1.integral_exp_neg_abs zero_lt_one
  have hi : Integrable (fun v : ℝ => 27000 * Real.exp (-|z.im+v|)) :=
    (decay_int.comp_add_left z.im).const_mul _
  have h := (norm_integral_le_of_norm_le (hi.integrableOn (s := Ioc (-r) r))
    (ae_of_all _ fun v => show ‖seed (z+I*v)‖ ≤ _ by
      simpa using seed_decay' (z := z+I*v) (by simpa using hz))).trans
    (setIntegral_le_integral hi (ae_of_all _ fun v => show 0 ≤ _ by positivity))
  rw [integral_const_mul, integral_add_left_eq_self (fun v => Real.exp (-|v|)), decay] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

theorem lens_norm (hB : 0 < B) {z} (hz : |z.re| ≤ 1/2) :
    ‖lens B H z‖ ≤ 54000000 / B := by
  have g := (enhance (B/1000) 0).continuous diff_seed.continuous
  refine ((e.comp (enhance_beams B 3)).norm_le g z
    (fun v _ => first (by positivity : 0 < B/1000) (by simpa using hz))).trans_eq ?_
  ring

theorem lens_lip (hB : 0 < B) (v w : ℝ) :
    ‖kernel B H v - kernel B H w‖ ≤ 10^9/B * |v-w| := by
  have hd : dist (I*v) (I*w) = |v-w| := by
    rw [dist_eq_norm, ← mul_sub, ← ofReal_sub, norm_mul, norm_I, norm_real]; simp
  let M := 54000000 / B
  have hb {z} (hz : |z.re| ≤ 1/2) : ‖lens B H z - lens B H (I*w)‖ ≤ M+M :=
    (norm_sub_le ..).trans (add_le_add (lens_norm e hB hz) (lens_norm e hB (by simp)))
  have he : (M+M)/(1/2) ≤ 10^9/B := by unfold M; field_simp; norm_num
  rcases lt_or_ge |v-w| (1/2) with h|h
  · rw [← hd, ← dist_eq_norm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he dist_nonneg)
    refine dist_le_div_mul_dist_of_mapsTo_ball (f := lens B H)
      (lens_diff e).differentiableOn (fun z hz => ?_) (by rw [Metric.mem_ball,hd]; exact h)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hb (by simpa using (abs_re_le_norm _).trans hz.le)
  · exact (hb (z := I*v) (by simp)).trans (((div_le_iff₀ (by norm_num)).mp he).trans (by gcongr))

omit e in
private theorem loglog (Y : ℝ) : 2 ≤ Real.log (20+|Y|) ∧ 1/2 ≤ Real.log (Real.log (20+|Y|)) := by
  have h : 2 ≤ Real.log (20+|Y|) := by
    rw [Real.le_log_iff_exp_le (by positivity), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [exHi, Real.exp_pos 1, abs_nonneg Y]
  refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).mpr ?_⟩
  have := Real.exp_add (1/2) (1/2)
  rw [add_halves] at this
  nlinarith [exHi]

omit e in
private theorem cover (hB : 100 ≤ B) (v w : ℝ) (h : |v| ≤ |w|+B/4) (hw : B/2 ≤ |w|) :
    (1+v^2)*2000 ≤ Real.exp (w^2-B) := by
  have h₁ : 2000 ≤ Real.exp 11 := by
    have := pow_le_pow_left₀ (by norm_num) exLo 11
    rw [← Real.exp_nat_mul] at this
    norm_num at this
    linarith
  have h₂ : 1+v^2 ≤ Real.exp (|v|+|v|) := by
    rw [Real.exp_add]
    nlinarith [sq_abs v, Real.add_one_le_exp |v|, abs_nonneg v]
  refine (mul_le_mul h₂ h₁ (by norm_num) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [sq_abs w]

theorem lens_tail (hB : 100 ≤ B) (Y v : ℝ)
    (hv : Real.log (Real.log (Real.log (20+|Y|)))/π + B - 1 ≤ |v|) :
    ‖kernel B H v‖ ≤ Real.exp (-B) / (Real.log (20+|Y|) * (1+v^2)) := by
  let L := Real.log (20+|Y|)
  let R := Real.log (Real.log L)
  change R/π + B - 1 ≤ |v| at hv
  obtain ⟨hl : 2 ≤ L,hl' : 1/2 ≤ Real.log L⟩ := loglog Y
  have hr : -1 ≤ R/π := by
    rw [le_div_iff₀ Real.pi_pos]
    have hr₀ : -1 ≤ R := by
      refine (Real.le_log_iff_exp_le (by linarith)).mpr ?_
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) exLo).trans (by simpa using hl')
    linarith [Real.two_le_pi]
  change ‖lens B H (I*v)‖ ≤ Real.exp (-B)/(L*(1+v^2))
  rw [← mul_div_cancel₀ (Real.exp (-B)/(L*(1+v^2))) (by norm_num : (2:ℝ) ≠ 0)]
  refine lens_bound e _ (fun u hu => ?_)
  let w := v+u
  have h : |v| ≤ |w| + B/4 := by simpa [w] using (abs_sub (v+u) u).trans (add_le_add_right hu _)
  have hw : R/π + B/2 ≤ |w| := by linarith
  have hc : Real.log L ≤ Real.cosh (π*w) := by
    have ha : R+1 ≤ π*|w| := by
      rw [← div_le_iff₀' Real.pi_pos, add_div]
      refine le_trans ?_ hw
      gcongr
      · linarith
      · exact Real.two_le_pi
    have he := Real.exp_le_exp.mpr ha
    have hL : 0 < Real.log L := by linarith
    rw [Real.exp_add, Real.exp_log hL] at he
    rw [← Real.cosh_abs, abs_mul, abs_of_pos Real.pi_pos, Real.cosh_eq]
    nlinarith [exLo, Real.exp_pos (-(π*|w|))]
  have hL : 0 < L := by linarith
  have hc' : L ≤ Real.exp (Real.cosh (π*w)) := (Real.log_le_iff_le_exp hL).mp hc
  rw [← mul_add, ← ofReal_add, seed, K_axis w, norm_div, norm_real, norm_real,
    Real.norm_of_nonneg cap_pos.le, Real.norm_of_nonneg (by positivity),
    div_eq_mul_inv, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.exp (-Real.cosh (π*w)-w^2) * 1000 * 2 * (Real.exp (Real.cosh (π*w)) * (1+v^2)) := by
      have := cap_pos; gcongr; exact cap_inv
    _ = Real.exp (-w^2) * ((1+v^2)*2000) := by
      rw [show -w^2 = -Real.cosh (π*w)-w^2 + Real.cosh (π*w) by ring, Real.exp_add]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (cover hB v w h (by linarith)) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
