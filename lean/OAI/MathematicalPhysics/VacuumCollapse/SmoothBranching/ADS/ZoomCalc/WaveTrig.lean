module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseComplex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Auxiliary trigonometric bounds in K

For working with scales relative to time markers modulo π in the reflecting proof.
In particular, |sin (x−y)| controls distance after shifting by
an integer multiple of π, for `IntK` integers (internal count).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

public section

open Ultra

variable [Zoom]

namespace K
variable (x y : K)

theorem sin_sub : sin (x-y) = sin x * cos y - cos x * sin y := by
  rw [sub_eq_add_neg, sin_add, cos_neg, sin_neg, mul_neg, ← sub_eq_add_neg]

theorem cos_sub : cos (x-y) = cos x * cos y + sin x * sin y := by
  rw [sub_eq_add_neg, cos_add, cos_neg, sin_neg, mul_neg, sub_neg_eq_add]

theorem sin_two_mul : sin (2*x) = 2 * sin x * cos x := by
  rw [two_mul, sin_add, mul_comm (cos x), ← two_mul, mul_assoc]

theorem cos_two_mul : cos (2*x) = cos x ^ 2 - sin x ^ 2 := by
  rw [two_mul, cos_add, sq, sq]

theorem cos_two_mul' : cos (2*x) = 1 - 2 * sin x ^ 2 := by
  rw [cos_two_mul, ← sin_sq_add_cos_sq x]
  ring

theorem sin_add_pi : sin (x+pi) = -sin x := by simp [sin_add]

theorem cos_add_pi : cos (x+pi) = -cos x := by simp [cos_add]

theorem sin_sub_pi : sin (x-pi) = -sin x := by simp [sin_sub]

theorem cos_sub_pi : cos (x-pi) = -cos x := by simp [cos_sub]

theorem sin_pi_sub : sin (pi-x) = sin x := by simp [sin_sub]

theorem cos_pi_sub : cos (pi-x) = -cos x := by simp [cos_sub]

theorem sin_add_pi_div_two : sin (x+pi/2) = cos x := by simp [sin_add]

theorem cos_add_pi_div_two : cos (x+pi/2) = -sin x := by simp [cos_add]

theorem sin_sub_pi_div_two : sin (x-pi/2) = -cos x := by simp [sin_sub]

theorem cos_sub_pi_div_two : cos (x-pi/2) = sin x := by simp [cos_sub]

theorem sin_pi_div_two_sub : sin (pi/2-x) = cos x := by simp [sin_sub]

theorem cos_pi_div_two_sub : cos (pi/2-x) = sin x := by simp [cos_sub]

theorem cos_le_one : cos x ≤ 1 := (abs_le.mp (abs_cos_le_one _)).2
theorem neg_one_le_cos : -1 ≤ cos x := (abs_le.mp (abs_cos_le_one _)).1

theorem abs_sin_le_abs : |sin x| ≤ |x| := by
  simpa only [sin_zero, sub_zero] using abs_sin_sub_sin_le x 0

theorem abs_sin_add_le : |sin (x+y)| ≤ |sin x| + |sin y| := by
  rw [sin_add]
  exact (abs_add_le ..).trans (by
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)))

theorem abs_sin_sub_le : |sin (x-y)| ≤ |sin x| + |sin y| := by
  rw [sub_eq_add_neg]
  simpa only [sin_neg, abs_neg] using abs_sin_add_le x (-y)

theorem abs_sub_sin_le : |x - sin x| ≤ |x| ^ 3 / 6 :=
  let h := Reads.rep x
  (h.sub h.sin).abs.le ((h.abs.pow _).div (.ofNat 6) (by norm_num))
    (.of_forall (Real.abs_sub_sin_le _))

theorem abs_one_sub_cos_le : |1 - cos x| ≤ x ^ 2 / 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one x))]
  have he : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
    have h := cos_two_mul' (x / 2)
    rw [mul_comm 2 (x / 2), div_mul_cancel₀ x two_ne_zero] at h
    rw [h, sub_sub_cancel]
  rw [he, show x ^ 2 / 2 = 2 * (x / 2) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr (abs_sin_le_abs _)) zero_le_two

variable {x y}

theorem sin_nonneg_of_nonneg_of_le_pi (h₀ : 0 ≤ x) (h : x ≤ pi) : 0 ≤ sin x := by
  have hc := ((Reads.rep x).max .zero).min .pi_const
  rw [max_eq_left h₀, min_eq_left h] at hc
  exact hc.sin.nonneg (.of_forall (Real.sin_nonneg_of_nonneg_of_le_pi
    (le_min (le_max_right ..) Real.pi_pos.le) (min_le_right ..)))

omit [Zoom] in
private theorem abs_le_two_abs_sin_real {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    |t| ≤ 2 * |Real.sin t| := by
  have h : (1:ℝ)/2 ≤ 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_le_four])
  linarith only [(mul_le_mul_of_nonneg_right h (abs_nonneg t)).trans (Real.mul_abs_le_abs_sin ht)]

theorem abs_le_two_abs_sin (h : |x| ≤ pi / 2) : |x| ≤ 2 * |sin x| := by
  have hh := Reads.pi_const.div (.ofNat 2) two_ne_zero
  have hc := ((Reads.rep x).max hh.neg).min hh
  rw [max_eq_left (abs_le.mp h).1, min_eq_left (abs_le.mp h).2] at hc
  refine hc.abs.le ((Reads.ofNat 2).mul hc.sin.abs) (.of_forall
    (abs_le_two_abs_sin_real (abs_le.mpr ?_)))
  exact ⟨le_min (le_max_right ..) (neg_le_self (by positivity)), min_le_right ..⟩

theorem sin_int_mul_pi {n : K} (hn : IntK n) : sin (n*pi) = 0 := by
  obtain ⟨m, hm⟩ := hn
  exact (hm.mul .pi_const).sin.eq .zero (.of_forall (Real.sin_int_mul_pi _))

theorem cos_sq_of_sin_zero (h : sin x = 0) : cos x ^ 2 = 1 := by
  simpa only [h, sq, mul_zero, zero_add] using sin_sq_add_cos_sq x

theorem abs_cos_of_sin_zero (h : sin x = 0) : |cos x| = 1 :=
  ((sq_eq_sq_iff_abs_eq_abs ..).mp ((cos_sq_of_sin_zero h).trans (one_pow 2).symm)).trans abs_one

theorem abs_sin_add_of_zero (h : sin y = 0) (x' : K) : |sin (x'+y)| = |sin x'| := by
  rw [sin_add, h, mul_zero, add_zero, abs_mul, abs_cos_of_sin_zero h, mul_one]

theorem abs_sin_sub_of_zero (h : sin y = 0) (x' : K) : |sin (x'-y)| = |sin x'| := by
  rw [sin_sub, h, mul_zero, sub_zero, abs_mul, abs_cos_of_sin_zero h, mul_one]

/-- Reduce a phase modulo π. -/
theorem exists_reduce_pi (x : K) : ∃ n, IntK n ∧ |x - n*pi| ≤ pi / 2 := by
  obtain ⟨n, hn, h⟩ := IntK.exists_nearest (x / pi)
  refine ⟨_, hn, ?_⟩
  have h' := mul_le_mul_of_nonneg_right h (abs_nonneg pi)
  rwa [← abs_mul, sub_mul, div_mul_cancel₀ x pi_ne_zero, abs_of_pos pi_pos, one_div_mul_eq_div] at h'

/-- Modulo π, the absolute sine controls this distance. -/
theorem abs_sub_pi_le_of_nearest {n : K} (hn : IntK n) (hx : |x - n*pi| ≤ pi / 2) :
    |x - n*pi| ≤ 2 * |sin x| := by
  rw [← abs_sin_sub_of_zero (sin_int_mul_pi hn)]
  exact abs_le_two_abs_sin hx

theorem sin_eq_zero_iff : sin x = 0 ↔ ∃ n, IntK n ∧ x = n*pi := by
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := exists_reduce_pi x
    have h' := abs_sub_pi_le_of_nearest hn hx
    rw [h, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h'
    exact ⟨_, hn, h'⟩
  · rintro ⟨n, hn, rfl⟩
    exact sin_int_mul_pi hn

theorem sin_eq_zero_iff_intK : sin x = 0 ↔ IntK (x / pi) :=
  sin_eq_zero_iff.trans (by
    constructor
    · rintro ⟨n, hn, rfl⟩
      rwa [mul_div_cancel_right₀ _ pi_ne_zero]
    · exact fun h => ⟨_, h, (div_mul_cancel₀ x pi_ne_zero).symm⟩)

end K

open K in
theorem KC.phase_int_mul_two_pi {n : K} (hn : IntK n) : KC.phase (n * (2*pi)) = 1 := by
  rw [mul_comm]
  exact hn.wave_eq_one

namespace K
variable {n : K}

theorem sin_int_mul_two_pi (hn : IntK n) : sin (n * (2*pi)) = 0 := by
  rw [← KC.phase_im, KC.phase_int_mul_two_pi hn, KC.one_im]

theorem cos_int_mul_two_pi (hn : IntK n) : cos (n * (2*pi)) = 1 := by
  rw [← KC.phase_re, KC.phase_int_mul_two_pi hn, KC.one_re]

theorem sin_add_int_mul_two_pi (x : K) (hn : IntK n) : sin (x + n * (2*pi)) = sin x := by
  rw [sin_add, sin_int_mul_two_pi hn, cos_int_mul_two_pi hn, mul_one, mul_zero, add_zero]

theorem cos_add_int_mul_two_pi (x : K) (hn : IntK n) : cos (x + n * (2*pi)) = cos x := by
  rw [cos_add, sin_int_mul_two_pi hn, cos_int_mul_two_pi hn, mul_one, mul_zero, sub_zero]

/-- Reduce a phase modulo 2π. -/
theorem exists_reduce_two_pi (x : K) : ∃ n, IntK n ∧ |x - n*(2*pi)| ≤ pi := by
  obtain ⟨n, hn, h⟩ := exists_reduce_pi (x/2)
  rw [show x/2 - n*pi = (x - n*(2*pi))/2 by ring, abs_div, abs_of_pos (zero_lt_two' K)] at h
  exact ⟨_, hn, (div_le_div_iff_of_pos_right (zero_lt_two' K)).mp h⟩

theorem cos_eq_one_iff {x : K} : cos x = 1 ↔ ∃ n, IntK n ∧ x = n*(2*pi) := by
  constructor
  · intro h
    have g := cos_two_mul' (x/2)
    rw [mul_comm 2 (x/2), div_mul_cancel₀ x two_ne_zero, h, eq_comm, sub_eq_self, mul_eq_zero] at g
    have z := sq_eq_zero_iff.mp (g.resolve_left two_ne_zero)
    obtain ⟨n, hn, hx⟩ := sin_eq_zero_iff.mp z
    refine ⟨n, hn, ?_⟩
    rw [mul_comm 2, ← mul_assoc, ← hx, div_mul_cancel₀ x two_ne_zero]
  · rintro ⟨n, hn, rfl⟩
    exact cos_int_mul_two_pi hn

end K

variable {x y : K} {p : ℝ}
open K

theorem Price.of_sin (hx : |x| ≤ pi / 2) (h : Price p (K.sin x)) : Price p x :=
  have hp : Price p (2 * |K.sin x|) := zero_add p ▸ (Price.ofNat 2).mul h.abs
  hp.of_abs_le ((abs_le_two_abs_sin hx).trans (le_abs_self _))

theorem Price.sin_of (h : Price p x) : Price p (K.sin x) := h.of_abs_le (abs_sin_le_abs _)

theorem Price.sin_add (hx : Price p (K.sin x)) (hy : Price p (K.sin y)) :
    Price p (K.sin (x+y)) :=
  (hx.abs.add hy.abs).of_abs_le ((abs_sin_add_le x y).trans (le_abs_self _))

theorem Price.sin_neg (h : Price p (K.sin x)) : Price p (K.sin (-x)) := by
  rw [K.sin_neg]
  exact h.neg

theorem Price.sin_symm (h : Price p (K.sin (x-y))) : Price p (K.sin (y-x)) := by
  rw [← neg_sub]
  exact h.sin_neg

theorem Price.sin_trans {z : K} (hx : Price p (K.sin (x-y))) (hz : Price p (K.sin (y-z))) :
    Price p (K.sin (x-z)) := by
  rw [← sub_add_sub_cancel x y z]
  exact hx.sin_add hz

theorem price_sin_iff : Price p (K.sin x) ↔ ∃ n, IntK n ∧ Price p (x - n*pi) := by
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := exists_reduce_pi x
    rw [← price_abs_iff, ← abs_sin_sub_of_zero (sin_int_mul_pi hn)] at h
    exact ⟨_, hn, (price_abs_iff.mp h).of_sin hx⟩
  · rintro ⟨n, hn, hx⟩
    rw [← price_abs_iff, ← abs_sin_sub_of_zero (sin_int_mul_pi hn)]
    exact hx.sin_of.abs

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc
