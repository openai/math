module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyAreaPolar
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# History comparison

ADS: comparing the actual radial observation with
the discrete signal, on the belt.

Work up to the damping horizon with the one-step radial errors. The scaled
latitude update is contracting on bounded intervals. This lets us track
the trajectory through the full time needed, including in the linear
recurrence for energy and in longitude. It is convenient to update longitude
in phase form, using the normalized complex horizontal multiplier. Its
dependence on latitude is paid for with a crude slope bound. The conclusion
is a trajectory comparison using longitude offsets independent of the
initial longitude, crucial for the azimuthal average.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.Auction

open Ultra Years WGeo Filter
open scoped Real Topology
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

attribute [local price_def] Speed belt

def phase (z : ℂ) : ℂ := z / (‖z‖ : ℝ)

section
variable {z : ℂ}

theorem phase_mul (z w : ℂ) : phase (z*w) = phase z * phase w := by
  rw [phase, norm_mul, Complex.ofReal_mul, ← div_mul_div_comm]; rfl

theorem phase_unit (hz : ‖z‖ = 1) : phase z = z := by
  rw [phase, hz, Complex.ofReal_one, div_one]

theorem phase_norm (hz : 0 < ‖z‖) : ‖phase z‖ = 1 := by
  rw [phase, norm_div, Complex.norm_of_nonneg hz.le, div_self hz.ne']

theorem phase_norm_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp [phase]
  exact (phase_norm (norm_pos_iff.mpr hz)).le

theorem phase_pos (z : ℂ) {r : ℝ} (hr : 0 < r) : phase (r*z) = phase z := by
  rw [phase_mul, phase, Complex.norm_of_nonneg hr.le,
    div_self (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]

theorem phase_scale (z : ℂ) : ‖z‖ • phase z = z := by
  rcases eq_or_ne z 0 with rfl|hz
  · simp
  rw [Complex.real_smul, phase, mul_div_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

theorem phase_dist (z w : ℂ) :
    ‖w‖ * ‖phase z - phase w‖ ≤ 2 * ‖z-w‖ := by
  rw [← Real.norm_of_nonneg (norm_nonneg w), ← norm_smul, smul_sub, phase_scale]
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  rw [two_mul]
  apply add_le_add_left
  have h : ‖w‖ • phase z - z = (‖w‖ - ‖z‖) • phase z := by rw [sub_smul, phase_scale]
  rw [h, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) (phase_norm_le z)).trans
    (abs_norm_sub_norm_le _ _)

end

def hor (x : V 3) : ℂ := ⟨x 0, x 1⟩

def high (n : S2) := n.1 2

def heading (n : S2) := phase (hor n.1)

theorem heading_norm (n : S2) : ‖heading n‖ ≤ 1 := phase_norm_le _

def boxLp : V 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap

theorem box_sq (x : V 3) : ‖boxLp x‖^2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct]
  simp_rw [Real.norm_eq_abs, sq_abs, sq]
  rfl

theorem box_split (x : V 3) : ‖boxLp x‖^2 = ‖hor x‖^2 + (x 2)^2 := by
  rw [box_sq, dotProduct, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, sq]
  rfl

theorem box_one (n : S2) : ‖boxLp n.1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, box_sq, one_pow]
  exact n.2

theorem hor_sq (n : S2) : ‖hor n.1‖^2 = 1 - high n ^ 2 := by
  rw [eq_sub_iff_add_eq, high, ← box_split, box_one, one_pow]

theorem hor_le (n : S2) : ‖hor n.1‖ ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, hor_sq, one_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem hor_lower (n : S2) (h : |high n| ≤ 1/2) : 1/2 ≤ ‖hor n.1‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [hor_sq]
  linear_combination (sq_le_sq.mpr (h.trans (le_abs_self _)))

theorem hor_lip (x y : V 3) : ‖hor x - hor y‖ ≤ 2 * ‖x - y‖ :=
  (Complex.norm_le_abs_re_add_abs_im _).trans <|
    (add_le_add (norm_le_pi_norm (x-y) 0) (norm_le_pi_norm (x-y) 1)).trans (two_mul _).symm.le

theorem hor_smul (r : ℝ) (x : V 3) : hor (r • x) = r * hor x := by
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; rfl
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; rfl

theorem hor_size_lip (n n' : S2) (h : |high n'| ≤ 1/2) :
    |‖hor n.1‖ - ‖hor n'.1‖| ≤ 4 * |high n - high n'| := by
  have hl : 1/2 ≤ ‖hor n.1‖ + ‖hor n'.1‖ :=
    (hor_lower n' h).trans (le_add_of_nonneg_left (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1/2 by norm_num)
  apply (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans
  conv_lhs => lhs; rw [← abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [← abs_mul, ← sq_sub_sq, hor_sq, hor_sq, sub_sub_sub_cancel_left, abs_sub_comm,
    sq_sub_sq, abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
    ((add_le_add (sph.abs_le_one _ _) h).trans (by norm_num))) (abs_nonneg _)

theorem dir_lip (n n' : S2) (h : |high n'| ≤ 1/2) :
    ‖n.1 - n'.1‖ ≤ ‖heading n - heading n'‖ + 4 * |high n - high n'| := by
  have he (n : S2) : ‖hor n.1‖ • heading n = hor n.1 := phase_scale _
  have hh : ‖hor n.1 - hor n'.1‖ ≤ ‖heading n - heading n'‖ + 4 * |high n - high n'| := by
    rw [← he n, ← he n']
    apply (norm_sub_le_norm_sub_add_norm_sub _ (‖hor n.1‖ • heading n') _).trans
    rw [← smul_sub, norm_smul, norm_norm, ← sub_smul, norm_smul]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hor_le n))
      ((mul_le_of_le_one_right (norm_nonneg _) (heading_norm _)).trans (hor_size_lip _ _ h))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  fin_cases i
  · exact (Complex.abs_re_le_norm (hor n.1 - hor n'.1)).trans hh
  · exact (Complex.abs_im_le_norm (hor n.1 - hor n'.1)).trans hh
  · exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 4)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

def ray (φ : ℝ) := Complex.exp (φ * Complex.I)

theorem ray_norm (φ : ℝ) : ‖ray φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ

theorem ray_offset (φ : ℝ) (u : ℂ) (hu : ‖u‖ = 1) :
    ray (u.arg + φ) = u * ray φ := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at h
  rw [ray, Complex.ofReal_add, add_mul, Complex.exp_add, h]
  rfl

theorem longitude_high (φ : ℝ) {z : ℝ} (h : |z| < 1) :
    high (S2.longitude φ z) = z := by
  change min 1 (max (-1) z) = z
  rw [max_eq_right (abs_lt.mp h).1.le, min_eq_right (abs_lt.mp h).2.le]

theorem longitude_heading (φ : ℝ) {z : ℝ} (h : |z| < 1) :
    heading (S2.longitude φ z) = ray φ := by
  have he : hor (S2.longitude φ z).1 = (√(1-z^2) : ℝ) * ray φ := by
    rw [ray]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]; rfl
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]; rfl
  rw [heading, he, phase_pos, phase_unit (ray_norm _)]
  rw [Real.sqrt_pos, sub_pos, ← one_pow 2, sq_lt_sq]
  simpa using h

section

variable [Tempo] (f : Current)

/-- Momentum factor along a ray. -/
def dimmer (z : ℝ) := 1 - tick * f.r z

/-- Complex horizontal multiplier and momentum prediction. -/
def rotor (z : ℝ) : ℂ :=
  ⟨dimmer f z + z * (tick * f.u z), -(tick * f.spin z)⟩

def predict (n : S2) : V 3 := n.1 - tick • f.vec n.1

theorem predict_z (n : S2) :
    predict f n 2 = dimmer f (high n) * high n - tick * f.v (high n) := by
  simp [predict, Current.vec, dimmer, Current.v, cross3, high]
  ring

theorem predict_h (n : S2) :
    hor (predict f n) = rotor f (high n) * hor n.1 := by
  apply Complex.ext <;>
    simp [hor, predict, Current.vec, rotor, dimmer, cross3, high] <;>
    ring

theorem predict_sq (n : S2) :
    ‖boxLp (predict f n)‖^2 = dimmer f (high n)^2 +
      tick^2 * (1 - high n^2) * (f.u (high n)^2 + f.spin (high n)^2) := by
  rw [box_split, predict_h, predict_z, norm_mul, mul_pow, hor_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Current.v, rotor]
  dsimp only
  ring

end

variable [Request] [Design]

section
variable [Moment]

def altitude (n : S2) := high n / belt
theorem altitude_cancel (n : S2) : belt * altitude n = high n := by
  rw [altitude, mul_div_cancel₀ _ belt_pos.ne']

variable [Tempo]

theorem factor_eq (f : Current) (y : ℝ) : factor f y = dimmer f (belt*y) := by
  rw [factor, fade, skip, neg_mul, mul_neg, ← mul_assoc,
    div_mul_cancel₀ _ belt_pos.ne', dimmer, sub_eq_add_neg]

theorem vertical (f : Current) (n n' : S2) (r : ℝ) :
    dimmer f (high n) * (belt * (altitude n' - glide f (altitude n))) =
    (dimmer f (high n) - r) * high n' +
      (r * high n' - predict f n 2) +
      (dimmer f (high n) - 1) * tick * f.v (high n) := by
  rw [glide, slide, drift, altitude_cancel, mul_sub, altitude_cancel, mul_add,
    altitude_cancel, ← mul_assoc belt skip, skip, mul_div_cancel₀ _ belt_pos.ne',
    predict_z]
  ring

end

section

variable [Moment] [Tempo]

def wrinkle : ℝ := |tick| * slack 145
def fog : ℝ := M ^ (1.04 : ℝ)
def blur : ℝ := ‖boxLp‖ * fog + 4 * wrinkle^2
def driftLoss : ℝ := 2 * (blur + fog + wrinkle^2) / belt

theorem wrinkle_nonneg : 0 ≤ wrinkle :=
  mul_nonneg (abs_nonneg _) (Real.rpow_nonneg d_pos.le _)
omit [Tempo] in
theorem fog_nonneg : 0 ≤ fog := Real.rpow_nonneg M_pos.le _
theorem blur_nonneg : 0 ≤ blur :=
  add_nonneg (mul_nonneg (norm_nonneg _) fog_nonneg) (mul_nonneg (by norm_num) (sq_nonneg _))
theorem loss_nonneg : 0 ≤ driftLoss :=
  div_nonneg (mul_nonneg zero_le_two (add_nonneg (add_nonneg blur_nonneg fog_nonneg)
    (sq_nonneg _))) belt_pos.le

structure Ripple (g : ℝ → ℝ) : Prop where
  size {z} : |z| ≤ 1 → |tick * g z| ≤ wrinkle
  lip {x z} : |x| ≤ 1 → |z| ≤ 1 → |tick * g x - tick * g z| ≤ wrinkle * |x-z|

theorem ripple_of_bounds {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (ha : ∀ x, |x| ≤ 1 → |g x| ≤ slack 145)
    (hd : ∀ x, |x| ≤ 1 → |deriv g x| ≤ slack 145) :
    Ripple g where
  size hz := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (ha _ hz) (abs_nonneg _)
  lip hx hz := by
    rw [← mul_sub, abs_mul, wrinkle, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hg x).hasDerivAt.hasDerivWithinAt)
      (fun x hx => hd _ (abs_le.mpr hx)) (abs_le.mp hz) (abs_le.mp hx)

structure Gentle (f : Current) : Prop where
  ray : Ripple f.r
  tilt : Ripple f.u
  spin : Ripple f.spin
  small : wrinkle ≤ 1/4

theorem gentle_of_base {f : Current} (hf : f.Base) (hs : wrinkle ≤ 1/4) :
    Gentle f := by
  have part {a b c d : ℝ} (h : |a|+|b|+|c| ≤ d) : |a| ≤ d ∧ |b| ≤ d ∧ |c| ≤ d := by
    have t := (le_add_of_nonneg_right (abs_nonneg c)).trans h
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans t,
      (le_add_of_nonneg_left (abs_nonneg _)).trans t,
      (le_add_of_nonneg_left (by positivity)).trans h⟩
  exact ⟨ripple_of_bounds (hf.smooth_r.differentiable (by simp))
      (fun x hx => (part (hf.size x hx)).1) (fun x hx => (part (hf.slope x hx)).1),
    ripple_of_bounds (hf.smooth_u.differentiable (by simp))
      (fun x hx => (part (hf.size x hx)).2.1) (fun x hx => (part (hf.slope x hx)).2.1),
    ripple_of_bounds (hf.smooth_spin.differentiable (by simp))
      (fun x hx => (part (hf.size x hx)).2.2) (fun x hx => (part (hf.slope x hx)).2.2), hs⟩

namespace Gentle
variable {f : Current} {x z : ℝ} (h : Gentle f)
include h

theorem dim_close (hx : |x| ≤ 1) : |dimmer f x - 1| ≤ wrinkle := by
  rw [abs_sub_comm, dimmer, sub_sub_cancel]
  exact h.ray.size hx

theorem dim_lip (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    |dimmer f x - dimmer f z| ≤ wrinkle * |x-z| := by
  rw [dimmer, dimmer, sub_sub_sub_cancel_left, abs_sub_comm]
  exact h.ray.lip hx hz

theorem dim_lower (hx : |x| ≤ 1) : 3/4 ≤ dimmer f x := by
  have hc := (h.dim_close hx).trans h.small
  linarith only [(abs_le.mp hc).1]

theorem rotor_lower (hx : |x| ≤ 1) : 1/2 ≤ ‖rotor f x‖ := by
  have ht : |x * (tick * f.u x)| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans
      ((h.tilt.size hx).trans h.small)
  apply le_trans _ (Complex.re_le_norm _)
  change _ ≤ dimmer f x + x * (tick * f.u x)
  simpa only [show (3/4 : ℝ) + -(1/4) = 1/2 by norm_num] using
    add_le_add (h.dim_lower hx) (abs_le.mp ht).1

theorem rotor_unit (hx : |x| ≤ 1) : ‖phase (rotor f x)‖ = 1 :=
  phase_norm (lt_of_lt_of_le (by norm_num) (h.rotor_lower hx))

theorem rotor_lip (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    ‖rotor f x - rotor f z‖ ≤ 4 * (wrinkle * |x-z|) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  change |(dimmer f x + x * (tick * f.u x)) - (dimmer f z + z * (tick * f.u z))|
    + |-(tick * f.spin x) - -(tick * f.spin z)| ≤ _
  rw [neg_sub_neg, abs_sub_comm (tick * f.spin z)]
  have four (t : ℝ) : 4*t = (t+(t+t))+t := by ring
  rw [four, add_sub_add_comm]
  apply add_le_add ((abs_add_le _ _).trans (add_le_add (h.dim_lip hx hz) _))
  · exact h.spin.lip hx hz
  apply (abs_sub_le _ (x * (tick * f.u z)) _).trans
  rw [← mul_sub, abs_mul, ← sub_mul, abs_mul, mul_comm |x-z|]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hx).trans (h.tilt.lip hx hz))
    (mul_le_mul_of_nonneg_right (h.tilt.size hz) (abs_nonneg _))

theorem phase_lip (hx : |x| ≤ 1) (hz : |z| ≤ 1) :
    ‖phase (rotor f x) - phase (rotor f z)‖ ≤ 16 * (wrinkle * |x-z|) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1/2 by norm_num)
  apply (mul_le_mul_of_nonneg_right (h.rotor_lower hz) (norm_nonneg _)).trans
  exact (phase_dist _ _).trans <|
    (mul_le_mul_of_nonneg_left (h.rotor_lip hx hz) zero_le_two).trans (by ring_nf; exact le_rfl)

theorem predict_length (n : S2) :
    |‖boxLp (predict f n)‖ - dimmer f (high n)| ≤ 4 * wrinkle^2 := by
  have hz : |high n| ≤ 1 := sph.abs_le_one _ _
  have hl : (1:ℝ)/2 ≤ ‖boxLp (predict f n)‖ + dimmer f (high n) :=
    le_trans (by norm_num) ((h.dim_lower hz).trans (le_add_of_nonneg_left (norm_nonneg _)))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1/2 by norm_num)
  apply (mul_le_mul_of_nonneg_right
    (hl.trans (le_abs_self _)) (abs_nonneg _)).trans
  rw [← abs_mul, ← sq_sub_sq, predict_sq, add_sub_cancel_left,
    mul_comm (tick^2), mul_assoc, mul_add (tick^2), ← mul_pow, ← mul_pow,
    ← hor_sq, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]
  apply (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) (hor_le n))).trans
  have each {a : ℝ} (ha : |a| ≤ wrinkle) : a^2 ≤ wrinkle^2 :=
    sq_le_sq.mpr (ha.trans (le_abs_self _))
  exact (add_le_add (each (h.tilt.size hz)) (each (h.spin.size hz))).trans
    (le_of_eq (by ring))

variable {n n' : S2} {r : ℝ}
variable (hr : 0 < r) (hs : ‖r • n'.1 - predict f n‖ ≤ fog)
include hr hs

theorem energy : |r - dimmer f (high n)| ≤ blur := by
  have he : ‖boxLp (r • n'.1)‖ = r := by
    rw [map_smul, norm_smul, box_one, mul_one, Real.norm_of_nonneg hr.le]
  rw [← he]
  apply (abs_sub_le _ ‖boxLp (predict f n)‖ _).trans
  apply add_le_add _ (h.predict_length n)
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← map_sub]
  exact (boxLp.le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))

theorem lat : |altitude n' - glide f (altitude n)| ≤ driftLoss := by
  have hz : |high n| ≤ 1 := sph.abs_le_one _ _
  rw [driftLoss, le_div_iff₀ belt_pos, mul_comm _ belt]
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1/2 by norm_num)
  have hl : 1/2 ≤ |dimmer f (high n)| :=
    le_trans (by norm_num) ((h.dim_lower hz).trans (le_abs_self _))
  apply (mul_le_mul_of_nonneg_right hl (mul_nonneg belt_pos.le (abs_nonneg _))).trans
  rw [← abs_of_pos belt_pos, ← abs_mul, ← abs_mul, vertical f n n' r,
    ← mul_assoc ((1:ℝ)/2) 2, one_div_mul_cancel two_ne_zero, one_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    refine add_le_add ?_ ((norm_le_pi_norm (r • n'.1 - predict f n) 2).trans hs)
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sph.abs_le_one n' _)).trans (h.energy hr hs)
  · rw [mul_assoc, abs_mul, sq]
    apply mul_le_mul (h.dim_close hz) _ (abs_nonneg _) wrinkle_nonneg
    rw [Current.v, mul_left_comm, abs_mul, ← hor_sq, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (hor_le n))).trans (h.tilt.size hz)

theorem angle (hz : |high n| ≤ 1/2) :
    ‖heading n' - phase (rotor f (high n)) * heading n‖ ≤ 16 * fog := by
  have hl : 1/4 ≤ ‖hor (predict f n)‖ := by
    rw [predict_h, norm_mul]
    exact le_trans (by norm_num) (mul_le_mul (h.rotor_lower (sph.abs_le_one n 2))
      (hor_lower n hz) (by norm_num) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<1/4 by norm_num)
  apply (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
  have p : phase (hor (r • n'.1)) = heading n' := by rw [hor_smul, phase_pos _ hr]; rfl
  have q : phase (hor (predict f n)) = phase (rotor f (high n)) * heading n := by
    rw [predict_h, phase_mul]; rfl
  rw [← p, ← q]
  exact (phase_dist _ _).trans <| (mul_le_mul_of_nonneg_left
    ((hor_lip _ _).trans (mul_le_mul_of_nonneg_left hs zero_le_two)) zero_le_two).trans
      (le_of_eq (by ring))

end Gentle
end

section Journey

variable [Moment] [Tempo]

/-- Height of model latitude after j steps. -/
def rise (f : Current) (y : ℝ) (j : ℕ) := belt * route f j y

def turnBy (f : Current) (y : ℝ) (j : ℕ) :=
  ∏ k ∈ Finset.range j, phase (rotor f (rise f y k))

def pretend (f : Current) (y : ℝ) (j : ℕ) (φ : ℝ) :=
  S2.longitude ((turnBy f y j).arg + φ) (rise f y j)

def creep : ℝ := span * driftLoss
def shear : ℝ := wrinkle * (belt * creep)
def notch : ℝ := 16*fog + 16*shear
def fadeLoss : ℝ := (blur + shear) * 2

structure Shore (f : Current) (r : ℝ) : Prop where
  gentle : Gentle f
  calm : Calm f (r+1)
  inner : Calm f r
  narrow : belt * (r+1) ≤ 1/2
  creep_small : creep ≤ 1

/-- Estimate of real trajectory relative to model. -/
structure Follows (f : Current) (y φ : ℝ) (j : ℕ) (n : S2) (e : ℝ) : Prop where
  lat : |altitude n - route f j y| ≤ j * driftLoss
  angle : ‖heading n - turnBy f y j * ray φ‖ ≤ j * notch
  energy : |e - load f j y| ≤ j * fadeLoss

namespace Shore
variable {f : Current} {r y φ : ℝ}
variable (h : Shore f r) (hy : |y| ≤ r)
include h

theorem on_shore (hx : |y| ≤ r+1) : |belt*y| ≤ 1/2 := by
  rw [abs_mul, abs_of_pos belt_pos]
  exact (mul_le_mul_of_nonneg_left hx belt_pos.le).trans h.narrow

include hy

theorem bounded (j : ℕ) : |route f j y| ≤ r+1 :=
  (h.inner.route_safe hy _).trans (le_add_of_nonneg_right zero_le_one)

theorem low (j : ℕ) : |rise f y j| ≤ 1/2 :=
  h.on_shore (h.bounded hy j)

theorem pole (j : ℕ) : |rise f y j| < 1 := (h.low hy j).trans_lt (by norm_num)

theorem unit (j : ℕ) : ‖turnBy f y j‖ = 1 := by
  rw [turnBy, norm_prod]
  exact Finset.prod_eq_one (fun k _ => h.gentle.rotor_unit (h.pole hy k).le)

theorem start : Follows f y φ 0 (S2.longitude φ (belt*y)) 1 where
  lat := by
    rw [altitude, longitude_high _ (show |belt*y| < 1 from h.pole hy 0),
      mul_div_cancel_left₀ _ belt_pos.ne']
    simp [route]
  angle := by
    rw [longitude_heading _ (show |belt*y| < 1 from h.pole hy 0)]
    simp [turnBy]
  energy := by simp [load]

variable {n n' : S2} {e e' : ℝ} {j : ℕ}

omit h hy in
theorem lat_near (hj : j ≤ span) (g : Follows f y φ j n e) :
    |altitude n - route f j y| ≤ creep :=
  g.lat.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) loss_nonneg)

omit h hy in
theorem high_near (hj : j ≤ span) (g : Follows f y φ j n e) :
    |high n - rise f y j| ≤ belt * creep := by
  rw [← altitude_cancel n, rise, ← mul_sub, abs_mul, abs_of_pos belt_pos]
  exact mul_le_mul_of_nonneg_left (lat_near hj g) belt_pos.le

theorem advance (hj : j ≤ span) (g : Follows f y φ j n e)
    (he : 0 < e) (he2 : e ≤ 2) (he' : 0 < e') (hs : f.Step n e n' e') :
    Follows f y φ (j+1) n' e' := by
  change ‖(e'/e) • n'.1 - predict f n‖ ≤ fog at hs
  have hl : |altitude n| ≤ r+1 := by
    rw [add_comm]
    rw [← sub_zero (altitude n)]
    exact (abs_sub_le (altitude n) (route f j y) 0 |>.trans (by
      rw [sub_zero]
      exact add_le_add ((lat_near hj g).trans h.creep_small) (h.inner.route_safe hy _)))

  have hb := h.on_shore hl
  rw [altitude_cancel] at hb
  have hx : |high n| ≤ 1 := sph.abs_le_one _ _
  have hz := (h.pole hy j).le
  have hr := div_pos he' he
  have hf : wrinkle * |high n - rise f y j| ≤ shear :=
    mul_le_mul_of_nonneg_left (high_near hj g) wrinkle_nonneg
  constructor
  · rw [route_push, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ driftLoss]
    exact (abs_sub_le _ _ _).trans (add_le_add (h.gentle.lat hr hs)
      ((h.calm.lip hl (h.bounded hy j)).trans g.lat))
  · have ht : turnBy f y (j+1) = phase (rotor f (rise f y j)) * turnBy f y j := by
      rw [turnBy, Finset.prod_range_succ, mul_comm]; rfl
    rw [ht, mul_assoc, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ notch]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (phase (rotor f (rise f y j)) * heading n) _).trans
    rw [← mul_sub, norm_mul, h.gentle.rotor_unit hz, one_mul]
    refine add_le_add ?_ g.angle
    apply (norm_sub_le_norm_sub_add_norm_sub _ (phase (rotor f (high n)) * heading n) _).trans
    rw [← sub_mul, norm_mul]
    exact add_le_add (h.gentle.angle hr hs hb)
      ((mul_le_of_le_one_right (norm_nonneg _) (heading_norm _)).trans
        ((h.gentle.phase_lip hx hz).trans (mul_le_mul_of_nonneg_left hf (by norm_num))))
  · rw [load_push, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ fadeLoss]
    apply (abs_sub_le _ (e * factor f (route f j y)) _).trans
    rw [← sub_mul, abs_mul]
    refine add_le_add ?_ ((mul_le_of_le_one_right (abs_nonneg _)
      (h.calm.damping (h.bounded hy j))).trans g.energy)
    rw [mul_comm, factor_eq, ← div_mul_cancel₀ e' he.ne', ← sub_mul, abs_mul]
    have hz' := (abs_sub_le _ _ _).trans (add_le_add (h.gentle.energy hr hs)
      ((h.gentle.dim_lip hx hz).trans hf))
    exact (mul_le_mul_of_nonneg_left ((le_of_eq (abs_of_pos he)).trans he2)
      (abs_nonneg _)).trans (mul_le_mul_of_nonneg_right hz' zero_le_two)

theorem close_dir (hj : j ≤ span) (g : Follows f y φ j n e) :
    ‖n.1 - (pretend f y j φ).1‖ ≤ j * notch + 4 * (belt * creep) := by
  have hz : high (pretend f y j φ) = rise f y j := longitude_high _ (h.pole hy j)
  apply (dir_lip _ _ (by rw [hz]; exact h.low hy j)).trans
  rw [hz, pretend, longitude_heading _ (h.pole hy j), ray_offset _ _ (h.unit hy j)]
  exact add_le_add g.angle (mul_le_mul_of_nonneg_left (high_near hj g) (by norm_num))

end Shore

end Journey

section

variable [Moment] [Tempo] [Dial]

/-- An actual observation in one window comes from an admissible
trajectory. -/
theorem visit {f : Current} {r y : ℝ}
    (h : Shore f r) (hy : |y| ≤ r)
    {T : ℝ → S2 → Dial.V} {g : Logbook} (hg : Admits f.Step T g)
    {j : ℕ} (hj : j ≤ span) (hi : (j : ℝ) ≤ listenHi) (φ : ℝ) :
    ∃ (n : S2) (e : ℝ),
      ‖g j (S2.longitude φ (belt*y)) - e • T (2*π*j) n‖ ≤ M ^ (0.1 : ℝ) ∧
      |e| ≤ 2 ∧ |e - load f j y| ≤ j * fadeLoss ∧
      ‖n.1 - (pretend f y j φ).1‖ ≤ j * notch + 4 * (belt * creep) := by
  obtain ⟨n,e,hn,he,step,hist⟩ := hg (S2.longitude φ (belt*y))
  have hf : Follows f y φ j (n j) (e j) := by
    induction j with
    | zero => rw [hn, he]; exact h.start hy
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hi' := (Nat.cast_le.mpr j.le_succ).trans hi
      have hp := hist j hi'
      exact h.advance hy hj' (ih hj' hi') hp.1 hp.2.1 (hist _ hi).1
        (step j (by simpa only [Nat.cast_succ] using hi))
  obtain ⟨hp,hb,ht⟩ := hist j hi
  exact ⟨_, _, ht, (abs_of_pos hp).le.trans hb, hf.energy, h.close_dir hy hj hf⟩

end

section

variable [Block] [Pace]

theorem Speed.wrinkled (h : Speed) : Ev (|wrinkle| ≤ M ^ (0.998 : ℝ)) := by
  unfold wrinkle
  price [h]

theorem Speed.blurry (h : Speed) : Ev (|blur| ≤ M ^ (1.039 : ℝ)) := by
  unfold blur fog
  price [h.wrinkled]

theorem Speed.crept (h : Speed) : Ev (|creep| ≤ M ^ (0.035 : ℝ)) := by
  unfold creep driftLoss fog
  price [h.blurry, h.wrinkled, h.span_bound]

theorem Speed.sheared (h : Speed) : Ev (|shear| ≤ M ^ (1.030 : ℝ)) := by
  unfold shear
  price [h.wrinkled, h.crept]

theorem Speed.money (h : Speed) : Ev (∀ j : ℕ, j ≤ span →
    j * fadeLoss ≤ M ^ (0.02 : ℝ) ∧
    j * notch + 4 * (belt * creep) ≤ M ^ (0.02 : ℝ)) := by
  refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ev_and.mpr ⟨?_, ?_⟩
  · unfold fadeLoss
    price [h.blurry, h.sheared, h.span_bound, hj]
  · unfold notch fog
    price [h.sheared, h.crept, h.span_bound, hj]

variable [Rudder]

theorem Quiet.shore (q : Quiet) (r : ℝ) : Ev (Shore Rudder.now r) := by
  have a : Ev (wrinkle ≤ 1/4) := by price [q.speed.wrinkled]
  have b : Ev (belt * (r+1) ≤ 1/2) := by price []
  have c : Ev (creep ≤ 1) := by price [q.speed.crept]
  filter_upwards [a,b,c,q.calm _, q.calm r] with _ a b c s i
  exact ⟨gentle_of_base i.base a, s,i,b,c⟩

end

open S2 MeasureTheory Set

section Parallels

omit [Request] [Design]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spinMean (f : ℝ → E) := (2*π)⁻¹ • ∫ φ in 0..2*π, f φ

def parallel (f : S2 → E) (z : ℝ) : E := spinMean fun φ => f (longitude φ z)

theorem spinMean_bound {f : ℝ → E} {C : ℝ} (h : ∀ φ, ‖f φ‖ ≤ C) :
    ‖spinMean f‖ ≤ C := by
  have hπ : 0 < 2*π := by positivity
  rw [spinMean, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hπ,
    inv_mul_le_iff₀ hπ, mul_comm _ C]
  simpa only [sub_zero, abs_of_pos hπ] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 2*π) (fun φ _ => h φ)

theorem parallel_cont {f : S2 → E} (h : Continuous f) :
    Continuous (parallel f) := by
  apply continuous_const.smul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact h.comp (continuous_longitude.comp (continuous_snd.prodMk continuous_fst))

theorem sweep (f : S2 → E) (z ψ : ℝ) :
    spinMean (fun φ => f (longitude (φ+ψ) z)) = parallel f z := by
  have h : Function.Periodic (fun φ => f (longitude φ z)) (2*π) :=
    fun φ => congrArg f (Subtype.ext (by simp [longitude]))
  rw [spinMean, intervalIntegral.integral_comp_add_right (fun φ => f (longitude φ z)),
    zero_add, add_comm, h.intervalIntegral_add_eq ψ 0, zero_add]
  rfl

theorem compare_parallel {f g : S2 → E} {z z' ψ a C : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ φ, ‖f (longitude φ z) - a • g (longitude (φ+ψ) z')‖ ≤ C) :
    ‖parallel f z - a • parallel g z'‖ ≤ C := by
  rw [← sweep g z' ψ, parallel, spinMean, spinMean, smul_comm a,
    ← smul_sub, ← intervalIntegral.integral_smul, ← intervalIntegral.integral_sub]
  · exact spinMean_bound h
  · exact (hf.comp (continuous_longitude.comp
      (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  · exact ((hg.comp (continuous_longitude.comp
      ((continuous_id.add continuous_const).prodMk
        continuous_const))).const_smul a).intervalIntegrable _ _

theorem parallels_area {f : S2 → E} (hf : Continuous f) :
    (∫ ω, f ω ∂area2) = (2*π) • ∫ z in Ioo (-1) 1, parallel f z := by
  have hi : Integrable f area2 :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  rw [(change_longitude 0).integral, ← Measure.prod_restrict, integral_prod_symm]
  · simp only [one_smul, zero_add, parallel, spinMean, integral_smul,
      intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),
      smul_inv_smul₀ (by positivity : 2*π ≠ 0)]
  · rw [Measure.prod_restrict]
    exact ((change_longitude 0).integrable _).mp hi

end Parallels

variable [Dial]

abbrev Globe := ℝ → S2 → Dial.V

section Area
variable [Moment]

def ringSong (f : S2 → Dial.V) : Song := fun y => parallel f (belt*y)

theorem ring_cont {f : S2 → Dial.V} (hf : Continuous f) :
    Continuous (ringSong f) := (parallel_cont hf).comp (continuous_const.mul continuous_id)

theorem ring_bound {f : S2 → Dial.V} {C : ℝ} (hf : ∀ ω, ‖f ω‖ ≤ C) (y : ℝ) :
    ‖ringSong f y‖ ≤ C := spinMean_bound fun _ => hf _

theorem ring_integral {f : S2 → Dial.V} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) (h : ∀ y, 1 ≤ |belt*y| → g y = 0) :
    (∫ ω, g (altitude ω) • f ω ∂area2) = (2*π) • belt • sound (ringSong f) g := by
  have hz : Continuous altitude :=
    ((continuous_apply _).comp continuous_subtype_val).div_const _
  rw [parallels_area (f := fun ω => g (altitude ω) • f ω) ((hg.comp hz).smul hf)]
  congr 1
  trans ∫ z, g (z/belt) • parallel f z
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1) 1) (μ := volume)]
    · apply setIntegral_congr_fun measurableSet_Ioo
      intro z hz
      simp only [parallel, spinMean, altitude, high, longitude_z _ (Ioo_subset_Icc_self hz),
        intervalIntegral.integral_smul]
      exact smul_comm ..
    · intro z hz
      rw [h _ (by rw [mul_div_cancel₀ _ belt_pos.ne']; exact not_lt.mp (mt abs_lt.mp hz)),
        zero_smul]
  · have he := Measure.integral_comp_mul_left (fun z => g (z/belt) • parallel f z) belt
    simp only [mul_div_cancel_left₀ _ belt_pos.ne', abs_of_pos (inv_pos.mpr belt_pos)] at he
    unfold sound ringSong
    rw [he, smul_inv_smul₀ belt_pos.ne']

variable [Tempo]

def record (A : Engine) (h : Logbook) (j : ℕ) (y : ℝ) :=
  cut A j (ringSong (h j) y)

def playback (A : Engine) (h : Logbook) (n : ℕ) (y : ℝ) :=
  skip • ∑ j ∈ Finset.Ico 10 n, record A h j y

variable {s : StepType} {T : Globe} {h : Logbook} {n : ℕ}

theorem Trial.heard (ht : Trial s T h n) {j : ℕ} (hj : j ≤ n) :
    (j : ℝ) ≤ listenHi := (Nat.cast_le.mpr hj).trans ht.hi

theorem playback_cont (ht : Trial s T h n) (A : Engine) :
    Continuous (playback A h n) := by
  apply Continuous.const_smul _ skip
  apply continuous_finsetSum
  exact fun j hj => (cut A j).continuous.comp
    (ring_cont (ht.cont j (ht.heard (Finset.mem_Ico.mp hj).2.le)))

omit [Request] [Design] [Moment] [Dial] [Tempo] in
theorem Probe.integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} (hg : Probe g) {f : ℝ → E} (hf : Continuous f) :
    Integrable (fun y => g y • f y) :=
  (hg.smooth.continuous.smul hf).integrable_of_hasCompactSupport hg.supp.smul_right

theorem play (ht : Trial s T h n) (A : Engine) {g : ℝ → ℝ} (hg : Probe g)
    (hd : ∀ y, 1 ≤ |belt*y| → g y = 0) :
    ((belt^2)⁻¹) • reading A h n g = sound (playback A h n) g := by
  rw [reading, sound]
  simp only [playback, smul_comm (g _) skip, Finset.smul_sum, record]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    have hc := ht.cont j (ht.heard (Finset.mem_Ico.mp hj).2.le)
    rw [show -sigma * (2*π*j) = -(tick * j) by unfold tick; ring]
    change _ • sigma • cut A j (∫ ω, g (altitude ω) • h j ω ∂area2) = _
    rw [ring_integral hc hg.smooth.continuous hd, map_smul, map_smul,
      smul_smul, smul_smul, smul_smul, integral_smul]
    have he : (belt^2)⁻¹ * sigma * (2*π) * belt = skip := by
      have := belt_pos
      unfold skip tick
      field_simp
    rw [he, sound, ← (cut A j).integral_comp_comm (hg.integrable (ring_cont hc))]
    simp only [map_smul]
  · intro j hj
    exact (hg.integrable ((cut A j).continuous.comp
      (ring_cont (ht.cont j (ht.heard (Finset.mem_Ico.mp hj).2.le))))).smul skip

end Area

section Comparison

variable [Moment]

/-- Instantaneous reading has a continuous model here with stable parallel average. -/
structure Clear (T T' : Globe) (r : ℝ) : Prop where
  cont (t) : Continuous (T' t)
  bound (j : ℕ) : (j : ℝ) ≤ listenHi → ∀ ω, ‖T' (2*π*j) ω‖ ≤ slack 61
  close (j : ℕ) : (j : ℝ) ≤ listenHi →
    ∀ a b : S2, ‖a.val - b.val‖ ≤ M ^ (0.02 : ℝ) →
      ‖T (2*π*j) a - T' (2*π*j) b‖ ≤ dust 71
  stable (j : ℕ) : (j : ℝ) ≤ listenHi → ∀ y, |y| ≤ r →
    ‖ringSong (T' (2*π*j)) y - ringSong (T' 0) y‖ ≤ dust 71

theorem Clear.zero {T T' : Globe} {r : ℝ} (k : Clear T T' r)
    (h : 0 ≤ listenHi) (y : ℝ) : ‖ringSong (T' 0) y‖ ≤ slack 61 := by
  have h0 := k.bound 0 (by simpa using h)
  rw [Nat.cast_zero, mul_zero] at h0
  exact ring_bound h0 y

def loud := M ^ (0.1 : ℝ) + 2 * (dust 71 + slack 61)
def fleck := M ^ (0.1 : ℝ) + (2*dust 71 + M ^ (0.02 : ℝ) * slack 61)

variable [Tempo]

/-- Accumulated energy and direction error budget. -/
def Budget := ∀ j : ℕ, j ≤ span →
  j * fadeLoss ≤ M ^ (0.02 : ℝ) ∧
  j * notch + 4 * (belt * creep) ≤ M ^ (0.02 : ℝ)

variable {T T' : Globe} {f : Current} {h : Logbook} {n j : ℕ} {A : Engine} {r y : ℝ}

namespace Trial
variable (ht : Trial f.Step T h n) (k : Clear T T' r)
include ht k

theorem loudness (hp : Positive A) (hs : 0 < sigma)
    (hj : j ≤ n) (y : ℝ) : ‖record A h j y‖ ≤ rate j * loud := by
  apply (cut_bound hp hs j _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply ring_bound
  intro ω
  obtain ⟨a,e,_,_,_,hist⟩ := ht.admits ω
  have hi := ht.heard hj
  obtain ⟨he,he',he''⟩ := hist j hi
  apply (norm_le_norm_sub_add _ _).trans (add_le_add he'' ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
  refine mul_le_mul he' ((norm_le_norm_sub_add _ _).trans
    (add_le_add (k.close j hi _ (a j) ?_) (k.bound j hi _))) (norm_nonneg _) zero_le_two
  rw [sub_self, norm_zero]
  exact Real.rpow_nonneg M_pos.le _

variable (hs : Shore f r) (hb : Budget) (hy : |y| ≤ r)
include hs hb hy

theorem parallel_model (hj : j ≤ span) (hi : (j : ℝ) ≤ listenHi) :
    ‖ringSong (h j) y - load f j y • ringSong (T' (2*π*j)) (route f j y)‖ ≤ fleck := by
  apply compare_parallel (ψ := (turnBy f y j).arg) (ht.cont j hi) (k.cont _)
  intro φ
  rw [add_comm φ]
  obtain ⟨a,e,hobs,he,he',ha⟩ := visit hs hy ht.admits hj hi φ
  have hd := k.close j hi a _ (ha.trans (hb j hj).2)
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hobs ?_)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (e • T' (2*π*j)
    (longitude ((turnBy f y j).arg + φ) (belt * route f j y))) _).trans
  rw [← smul_sub, norm_smul, ← sub_smul, norm_smul]
  exact add_le_add (mul_le_mul he hd (norm_nonneg _) zero_le_two)
    (mul_le_mul (he'.trans (hb j hj).1) (k.bound j hi _) (norm_nonneg _)
      (Real.rpow_nonneg M_pos.le _))

theorem record_model (hp : Positive A) (htick : 0 < sigma) (hj : j ≤ span) :
    ‖record A h j y - note A f (ringSong (T' 0)) j y‖ ≤ fleck + dust 71 := by
  have hi := ht.heard (hj.trans (Nat.ceil_le.mpr ht.lo))
  rw [record, note, ← map_sub]
  apply (cut_nonexp hp htick j _).trans
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (ht.parallel_model k hs hb hy hj hi) ?_)
  rw [← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hs.inner.load_safe hy j)).trans
    (k.stable j hi _ (hs.inner.route_safe hy j))

end Trial

open Finset in
omit [Request] [Design] [Moment] [Tempo] in
private theorem clip {N a : ℕ} (R S : ℕ → Dial.V) {p q : ℝ} {w : ℕ → ℝ}
    (ha : a ≤ n) (hN : N ≤ n)
    (hd : ∀ j < N, ‖R j - S j‖ ≤ p)
    (hstart : ∀ j < a, ‖R j‖ ≤ q)
    (hend : ∀ j < n, ‖R j‖ ≤ w j * q) :
    ‖∑ j ∈ Finset.Ico a n, R j - ∑ j ∈ Finset.range N, S j‖ ≤
      (∑ j ∈ Finset.Ico N n, w j) * q + N*p + a*q := by
  rw [sum_Ico_eq_sub R ha, sub_right_comm]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ Finset.range N, R j) _).trans
    apply add_le_add
    · rw [← sum_Ico_eq_sub R hN, sum_mul]
      exact norm_sum_le_of_le _ fun j hj => hend j (Finset.mem_Ico.mp hj).2
    · rw [← sum_sub_distrib]
      simpa only [sum_const, card_range, nsmul_eq_mul] using
        norm_sum_le_of_le (Finset.range N) (fun j hj => hd j (mem_range.mp hj))
  · simpa only [sum_const, card_range, nsmul_eq_mul] using
      norm_sum_le_of_le (Finset.range a) (fun j hj => hstart j (mem_range.mp hj))

def click (n : ℕ) := |skip| * (
  (∑ j ∈ Finset.Ico span n, rate j) * loud +
  span * (fleck + dust 71) + ((10 : ℕ) : ℝ) * loud)

theorem Trial.play_model (ht : Trial f.Step T h n)
    (k : Clear T T' r) (hs : Shore f r) (hb : Budget) (hy : |y| ≤ r)
    (hp : Positive A) (htick : 0 < sigma) (hspan : 10 ≤ span) :
    ‖playback A h n y - listen A f (ringSong (T' 0)) y‖ ≤ click n := by
  have hN : span ≤ n := Nat.ceil_le.mpr ht.lo
  have ha := hspan.trans hN
  rw [playback, listen, ← smul_sub, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply clip (fun j => record A h j y) (fun j => note A f (ringSong (T' 0)) j y) ha hN
  · exact fun j hj => ht.record_model k hs hb hy hp htick hj.le
  · intro j hj
    have hl := ht.loudness k hp htick (hj.le.trans ha) y
    have hw : 0 < rate j := Real.exp_pos _
    have h1 : rate j ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htick.le) (Nat.cast_nonneg _))
    exact (mul_le_mul_iff_right₀ hw).mp
      ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hl)
  · exact fun j hj => ht.loudness k hp htick hj.le y

end Comparison

section

variable [Block] [Pace]

omit [Dial] [Pace] in
theorem Floats.band {g : Hy (ℝ → ℝ)} {g₀ : ℝ → ℝ} (hg : Floats g g₀) :
    Ev (∀ y, 1 ≤ |belt*y| → g y = 0) := by
  obtain ⟨r, _, hr, _⟩ := hg.carrier
  have hs : Ev (belt*r < 1) := by price []
  filter_upwards [hr, hs] with _ hr hs y hy
  rw [abs_mul, abs_of_pos belt_pos] at hy
  exact hr y ((mul_lt_mul_iff_right₀ belt_pos).mp (hs.trans_le hy))

omit [Dial] in
theorem Speed.click_small (h : Speed) (n : Hy ℕ) : Ev (click n ≤ dust 68) := by
  have hn := ev_forall.mp h.reserve n
  have he : Ev (0 ≤ ∑ j ∈ Finset.Ico span n, rate j) :=
    Ev.of_forall (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hs : Ev (skip ≤ M ^ (0.99 : ℝ)) := by
    unfold skip
    price [h]
  simp only [click, mul_add, ← mul_assoc]
  unfold loud fleck
  price [hn, he, hs, h.skip_pos, h.total]

variable [Rudder]

namespace Kit
open scoped Extensions.Matrix

variable {A : Hy Engine} {U : Hy Wire} {B : Hy Device} {B₀ : Device}
variable {F : Source} {T T' : Hy Globe}
variable (k : Kit A (ringSong (T' 0)) U B B₀ F)
include k

attribute [local price_def] cost

omit [Pace] [Rudder] in
theorem paid (x : Hy Dial.V) (hx : Ev (cost * ‖x‖ ≤ 1)) :
    Near (𝓝 0) (U ((belt^2)⁻¹ • x)) := by
  apply tiny
  simp only [map_smul, norm_smul]
  price [k.on_wire x, hx]

variable (q : Quiet) (clean : ∀ r : ℝ, Ev (Clear T T' r))
include q clean

theorem compare {h : Hy Logbook} {n : Hy ℕ} (ht : Ev (Trial Rudder.now.Step T h n)) :
    Approaches
      (fun y => U (playback A h n y) - signal A Rudder.now (ringSong (T' 0)) U y)
      (fun _ => 0) where
  cont := by
    filter_upwards [ht, (k.echoes q).cont] with _ ht hc
    exact (U.continuous.comp (playback_cont ht A)).sub hc
  cont₀ := continuous_const
  near {y} {_} hy := by
    let x : Hy Dial.V :=
      playback A h n y - listen A Rudder.now (ringSong (T' 0)) y
    obtain ⟨r, _, hr⟩ := hy.bounded
    have hx : Ev (‖x‖ ≤ dust 68) := by
      filter_upwards [ht, hr, clean r, q.shore r, q.speed.money, k.positive,
        q.speed.slow_pos, q.speed.span_large, q.speed.click_small n]
        with _ ht hr clean hs hb hp hz hl hc
      exact (ht.play_model clean hs hb hr.le hp hz hl).trans hc
    have hw : Near (𝓝 0) (U x) := tiny (by price [hx, k.on_wire x])
    exact hw.congr (.of_forall (map_sub U _ _))

theorem listens : Listens Rudder.now.Step A T
    (signal A Rudder.now (ringSong (T' 0)) U) := by
  intro h n ht g g₀ hg hr
  have hh := sound_near (k.compare q clean ht) hg
  rw [show sound (fun _ => (0 : Coords)) g₀ = 0 by simp [sound]] at hh
  have hw := (k.paid _ hr).sub hh
  rw [sub_zero] at hw
  apply hw.congr
  filter_upwards [ht, (k.echoes q).cont, hg.probe, hg.band] with _ ht hc hg hd
  rw [play ht A hg hd]
  unfold sound
  rw [← U.integral_comp_comm (hg.integrable (playback_cont ht A))]
  simp only [map_smul, smul_sub]
  rw [integral_sub _ (hg.integrable hc), sub_sub_cancel]
  exact hg.integrable (U.continuous.comp (playback_cont ht A))

sb_fix_matrix

omit q in
theorem paint [Book] [RudderOK] [BeltLaw] (speed : Speed)
    (hn : B₀.det ≠ 0) (hf : ∀ v, DriftTail v → Free F B₀ v) :
    ∃ p : Hy Palette, WellPainted p ∧ Ev (Detects Rudder.now.Step A T p) := by
  obtain ⟨q, v, z, v₀, hd, hg⟩ := sea speed
  have hr := (k.echoes q).recurs hg
  exact (k.listens q clean).paint hr.cont (hr.wide hg.toDrive k.limit hn (hf v₀ hd))

end Kit

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Detect
