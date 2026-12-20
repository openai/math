module

public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

/-!
# Rounding flags with Gaussian scores

Finite-level rounding, centered exactly by own rounded mean. No tie
conventions about Gaussians needed. Rounding preserves call-tail control
at scales larger than its mesh (irrespective of clipping).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C14.Rounding

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory ProbabilityTheory Real
open scoped NNReal

universe u
variable {X : Type u} [Flags X]

def center (x : X) : X := shift x (-len x)

def rnd (g : Levels) (x : X) : X := center (g.round x)

lemma center_dist (hr : rate X = 1) (x y : X) : dist (center x) (center y) ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [center, center, dist_sq_shift_both, hr]
  linarith only [sq_nonneg (len x - len y)]

lemma rnd_len (hr : rate X = 1) (g : Levels) (x : X) : len (rnd g x) = 0 := by
  simp [rnd, center, len_shift, hr]

section
variable [FlagTheory.{u}]

lemma rnd_simple (g : Levels) (x : X) : Simple (rnd g x) :=
  (g.supports_round x).simple.shift _

lemma rnd_cap (hr : rate X = 1) (g : Levels) (x : X)
    {r : ℝ} (h : g.hi - g.lo ≤ r) : InCap (-r) r (rnd g x) := by
  have hc := (g.supports_round x).cap
  have hlo := len_mono hc.1
  have hhi := len_mono hc.2
  rw [len_anchor, hr] at hlo hhi
  exact (hc.shift _).mono (by linarith) (by linarith)

lemma rnd_error (hr : rate X = 1) (g : Levels) (x : X) (hx : len x = 0) :
    dist x (rnd g x) ≤ dist x (clip x g.lo g.hi) + g.mesh := by
  have h := center_dist hr x (g.round x)
  rw [show center x = x by simp [center, hx]] at h
  refine h.trans ((dist_triangle x (clip x g.lo g.hi) _).trans (add_le_add le_rfl ?_))
  rw [dist_comm]
  simpa only [hr, sqrt_one, one_mul] using g.dist_round_clip x

lemma gauss_len {x : X} {v : ℝ≥0} (h : displ 0 x = gaussianReal 0 v) : len x = 0 := by
  have hx := @displ_mean X inferInstance _ 0 x
  rw [h, integral_id_gaussianReal, len_zero, sub_zero] at hx
  exact hx.symm

lemma rnd_error_tiny (hr : rate X = 1) (g : Levels)
    (hl : g.lo = -(1/2)) (hu : g.hi = 1/2) (hm : g.mesh ≤ 1e-27)
    {x : X} {v : ℝ≥0} (h : displ 0 x = gaussianReal 0 v) (hv : (v:ℝ) ≤ 1e-16) :
    dist x (rnd g x) ≤ 1e-26 := by
  refine (rnd_error hr g x (gauss_len h)).trans ?_
  rw [hl, hu]
  refine le_trans (b := 1e-27 + 1e-27) (add_le_add ?_ hm) (by norm_num)
  apply le_of_sq_le_sq _ (by norm_num)
  refine (gaussian_clip h (by norm_num)).trans ?_
  refine le_trans (b := 1e6*(1e-16)^4/(1/2)^6) (by gcongr) (by norm_num)

end

private lemma expInt (v : ℝ≥0) (a b : ℝ) :
    (∫ t, exp (a*t+b) ∂gaussianReal 0 v) = exp (v*a^2/2 + b) := by
  simp_rw [Real.exp_add, integral_mul_const]
  have h : (∫ t, exp (a*t) ∂gaussianReal 0 v) = exp (0*a + v*a^2/2) :=
    congrFun mgf_fun_id_gaussianReal a
  rw [h, zero_mul, zero_add]

private lemma expIntegrable (v : ℝ≥0) (a b : ℝ) :
    Integrable (fun t => exp (a*t+b)) (gaussianReal 0 v) := by
  simp_rw [Real.exp_add]
  exact (integrable_exp_mul_gaussianReal a).mul_const _

private lemma clip_point {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    (max (min t M) (-M) - t)^2 ≤
      2 * (exp (1*t + -M) + exp (-1*t + -M)) := by
  rcases le_total M t with ht|ht
  · rw [min_eq_right ht, max_eq_left (by linarith)]
    linarith [quadratic_le_exp_of_nonneg (show 0 ≤ 1*t + -M by linarith), exp_pos (-1*t + -M)]
  rw [min_eq_left ht]
  rcases le_total t (-M) with h|h
  · rw [max_eq_right h]
    linarith [quadratic_le_exp_of_nonneg (show 0 ≤ -1*t + -M by linarith), exp_pos (1*t + -M)]
  · rw [max_eq_left h, sub_self, zero_pow (by decide)]
    positivity

lemma clip_exp [FlagTheory.{u}] {x : X} {v : ℝ≥0} (h : displ 0 x = gaussianReal 0 v)
    {M : ℝ} (hM : 0 ≤ M) :
    dist x (clip x (-M) M) ≤ 2 * exp ((v/2 - M)/2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_sq_clip, h]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ?_
    (.of_forall (clip_point hM))).trans ?_
  · exact ((expIntegrable _ _ _).add (expIntegrable _ _ _)).const_mul _
  · rw [integral_const_mul, integral_add (expIntegrable ..) (expIntegrable ..),
      expInt, expInt, neg_sq, one_pow, mul_one, mul_pow,
      ← exp_nat_mul, show (↑(2:ℕ) * ((v/2-M)/2)) = v/2 + -M by push_cast; ring]
    exact le_of_eq (by ring)

lemma rnd_error_exp [FlagTheory.{u}] (hr : rate X = 1) (g : Levels)
    {M : ℝ} (hM : 0 ≤ M) (hl : g.lo = -M) (hu : g.hi = M)
    {x : X} {v : ℝ≥0} (h : displ 0 x = gaussianReal 0 v) :
    dist x (rnd g x) ≤ 2 * exp ((v/2 - M)/2) + g.mesh := by
  refine (rnd_error hr g x (gauss_len h)).trans ?_
  rw [hl, hu]
  exact add_le_add (clip_exp h hM) le_rfl

lemma strike_exp {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0} (hv : (v:ℝ) ≤ σ^2) (w : ℝ) :
    strike (gaussianReal 0 v) (σ*w) ≤ σ * (exp 1 * exp (-w)) := by
  have pt (t : ℝ) : max (t-σ*w) 0 ≤ σ * exp (σ⁻¹*t + -w) := by
    refine max_le ?_ (by positivity)
    rw [show t-σ*w = σ * (σ⁻¹*t + -w) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (σ⁻¹*t + -w)]) hσ.le
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((expIntegrable ..).const_mul _) (.of_forall pt)).trans ?_
  rw [integral_const_mul, expInt, ← Real.exp_add]
  gcongr
  rw [inv_pow, ← div_eq_mul_inv]
  linarith [show (v:ℝ)/σ^2 ≤ 1 by rwa [div_le_one (by positivity)]]

lemma clip_call (x y : X) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    call (clip x a b) (clip y a b) t ≤ call x y t := by
  unfold call clip
  rw [shift_sup, shift_inf]
  refine (gap_sup_le ..).trans ?_
  rw [gap_of_le (le_shift (anchor a : X) ht), add_zero]
  refine (gap_inf_le ..).trans ?_
  rw [gap_of_le (le_shift (anchor b : X) ht), add_zero]

variable [FlagTheory.{u}]

lemma dist_round (hr : rate X = 1) (g : Levels) (x y : X) :
    dist (g.round x) (g.round y) ≤ 2*g.mesh + dist x y := by
  refine (dist_triangle4 _ (clip x g.lo g.hi) (clip y g.lo g.hi) _).trans ?_
  rw [dist_comm (clip y ..)]
  refine (add_le_add (add_le_add (g.dist_round_clip x) (dist_clip_le ..))
    (g.dist_round_clip y)).trans ?_
  rw [hr, sqrt_one]
  linarith

lemma rnd_call (hr : rate X = 1) (g : Levels) (x y : X)
    {s t : ℝ} (hs : 0 ≤ s) (ht : s + (3*g.mesh + dist x y) ≤ t) :
    call (rnd g x) (rnd g y) t ≤ call x y s := by
  rw [rnd, rnd, center, center, call_shift_left, call_shift_right]
  refine le_trans ?_ (clip_call x y g.lo g.hi hs)
  apply gap_mono
  · rw [← g.round_clip y]
    exact g.round_le (inCap_clip y g.lo_le_hi).1
  · have hx := g.le_shift_round (inCap_clip x g.lo_le_hi).2
    rw [g.round_clip] at hx
    refine (shift_le_shift hx le_rfl).trans ?_
    rw [shift_shift]
    have h := abs_len_sub (g.round x) (g.round y)
    rw [hr, sqrt_one, one_mul] at h
    exact shift_le_shift le_rfl (by linarith [(abs_le.mp h).2, dist_round hr g x y])

lemma rnd_call_gaussian (hr : rate X = 1) (g : Levels) (x y : X) {v : ℝ≥0}
    (h : displ x y = gaussianReal 0 v)
    {σ : ℝ} (hσ : 0 < σ) (hv : (v:ℝ) ≤ σ^2) (hd : dist x y ≤ σ) (hm : g.mesh ≤ σ)
    {u : ℝ} (hu : 0 ≤ u) :
    call (rnd g x) (rnd g y) (16*σ*u) ≤ 16*σ * exp (-u) := by
  have he : exp 1 ≤ 4 := by
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num, Real.exp_add]
    have : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (by norm_num)
    exact (mul_self_le_mul_self (exp_pos _).le this).trans (by norm_num)
  rcases le_total u 1 with hl|hl
  · refine (gap_mono le_rfl (le_shift _ (by positivity))).trans ?_
    refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
    rw [hr, sqrt_one, one_mul, dist_comm]
    refine (center_dist hr _ _).trans ((dist_round hr g x y).trans ?_)
    have he' : (4:ℝ)⁻¹ ≤ exp (-u) := by
      rw [Real.exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hl).trans he)
    exact le_trans (b := 16 * σ * 4⁻¹) (by linarith) (by gcongr)
  refine (rnd_call hr g x y (s := σ*u) (by positivity) ?_).trans ?_
  · linarith [mul_le_mul_of_nonneg_left hl hσ.le]
  rw [← displ_call, h]
  refine (strike_exp hσ hv u).trans ?_
  rw [← mul_assoc, mul_comm 16 σ]
  gcongr
  linarith

end OAI.NumberTheory.BSD.RADCOM.C14.Rounding
