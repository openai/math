module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CodeTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Grid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Trigonometric profiles

Parameters/functions for programming the self-update and decoder.
See Cp3–5, Vi. We use a pair of slightly offset probes to run
the Boolean rule, with partition-of-unity weights based on a
polynomial sigmoid. For decoding, our heterodyne uses four residue
classes; the stamp is as in Cp4.1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Code

open Real (sin cos pi)
open Complex (I)

/-- Iterate the smoothstep sigmoid. -/
def sigmoid (n : ℕ) : ℝ → ℝ :=
  (fun x => 3*x^2 - 2*x^3)^[n]

def probeWeight (n : ℕ) (s : Bool) (x : ℝ) : ℝ :=
  let y := sigmoid n ((1 + sin (2*pi*x))/2)
  if s then y else 1 - y

def probeOffset (s : Bool) : ℝ := if s then 1/4 else - (1/4)

def stamp (m : ℕ) (t y : ℝ) : ℝ :=
  (cos (pi*t/2) * sin (pi*y))^(2*m)

def hetero (y : ℝ) : ℂ :=
  Complex.exp (↑(pi*y/2) * I)

/-- Base coefficient in the final decoding identity,
at wide coordinate t, for final stamp order m. -/
def decodeCoeff (m : ℕ) (t : ℝ) : ℂ :=
  ∫ y in 0..1, hetero y * stamp m t y

def printGain (m : ℕ) : ℂ := 100 / decodeCoeff m 0

namespace Grid
variable (x : Grid)

/-- Wide coordinate at band scale; fine coordinate at tile scale.
We measure fine coordinate from the left edge (tile indices start at zero). -/
def wide (y : ℕ) (q : ℝ) : ℝ := (q - 1) / x.radius y
def fine (y : ℕ) (q : ℝ) : ℝ := (q - x.point y 0) / x.width y
def ratio : ℝ := (2 ^ x.edge)⁻¹

def guardGain (m : ℕ) : ℂ := 4 / decodeCoeff m x.ratio

def guardWidth (y : ℕ) : ℝ := (2 ^ (128 * x.b * y))⁻¹

def guardBit (y : ℕ) (i : ℤ) : Bool :=
  decide (0 ≤ i ∧ i < x.count y ∧ i % 4 = 0 ∧
    |(|x.point y i - 1|) - x.radius (y+1)| ≤ x.guardWidth y)

end Grid
end Code
end

section
namespace Param
open Ultra

@[upar_def] def probeOrder : Hy ℕ := giant 1305
@[upar_def] def stampM : Hy (ℕ → ℕ) := fun j => stampOrder * 16^j
@[upar_def] def finalM : Hy ℕ := 4 * stampM cpOrder

end Param
end

namespace Code

open Real (sin cos pi)
open Complex (I)
open Set hiding pi

/-! ### Sigmoid -/

lemma sigmoid_succ (n : ℕ) (x : ℝ) :
    sigmoid (n+1) x = 3 * (sigmoid n x)^2 - 2 * (sigmoid n x)^3 :=
  Function.iterate_succ_apply' _ _ _

lemma continuous_sigmoid (n : ℕ) : Continuous (sigmoid n) :=
  Continuous.iterate (by fun_prop) _

lemma sigmoid_flip (n : ℕ) (x : ℝ) :
    sigmoid n (1 - x) = 1 - sigmoid n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sigmoid_succ, sigmoid_succ, ih]
    ring

lemma sigmoid_maps (n : ℕ) : MapsTo (sigmoid n) (Icc 0 1) (Icc 0 1) := by
  apply MapsTo.iterate
  rintro x ⟨h, g⟩
  constructor
  · calc
      0 ≤ (3 - 2*x)*x^2 := mul_nonneg (by linarith) (sq_nonneg x)
      _ = _ := by ring
  · calc
      _ = 1 - (1 + 2*x)*(1-x)^2 := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg (by positivity) (sq_nonneg _))

/-- Uniform contraction away from the dividing point. -/
lemma sigmoid_bound (n : ℕ) {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a) (ha : a ≤ 1/2) :
    sigmoid n x ≤ x * (1/2+a)^n := by
  have ha0 := hx.trans hxa
  induction n with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ n ih =>
    let y := sigmoid n x
    have y0 : 0 ≤ y := (sigmoid_maps n ⟨hx, hxa.trans <| ha.trans (by norm_num)⟩).1
    have ya : y ≤ a :=
      ih.trans ((mul_le_of_le_one_right hx
        (pow_le_one₀ (by positivity) (by linarith only [ha]))).trans hxa)
    rw [sigmoid_succ]
    calc
      _ = y * ((1/2 + y) - 2*(1/2 - y)^2) := by dsimp [y]; ring
      _ ≤ y * (1/2+a) := mul_le_mul_of_nonneg_left
        ((sub_le_self _ (by positivity)).trans (by gcongr)) y0
      _ ≤ _ := by rw [pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (by positivity)

lemma probeWeight_sum (n : ℕ) (x : ℝ) :
    ∑ s, probeWeight n s x = 1 := by
  simp [probeWeight]

lemma probeWeight_mem (n : ℕ) (s : Bool) (x : ℝ) :
    probeWeight n s x ∈ Icc (0:ℝ) 1 := by
  have ⟨h, g⟩ := sigmoid_maps n (show (1+sin (2*pi*x))/2 ∈ Icc (0:ℝ) 1 from
    ⟨by linarith only [Real.neg_one_le_sin (2*pi*x)], by linarith only [Real.sin_le_one (2*pi*x)]⟩)
  cases s
  · exact ⟨sub_nonneg.mpr g, sub_le_self _ h⟩
  · exact ⟨h, g⟩

lemma continuous_probeWeight (n : ℕ) (s : Bool) : Continuous (probeWeight n s) := by
  have h := (continuous_sigmoid n).comp
    (show Continuous (fun x => (1+sin (2*pi*x))/2) by fun_prop)
  cases s
  · exact continuous_const.sub h
  · exact h

lemma abs_probeOffset (s : Bool) : |probeOffset s| = 1/4 := by cases s <;> norm_num [probeOffset]

/-! ### Stamp -/

lemma stamp_nonneg (m : ℕ) (t y : ℝ) : 0 ≤ stamp m t y :=
  (even_two_mul m).pow_nonneg _

lemma abs_stamp_le (m : ℕ) (t y : ℝ) : |stamp m t y| ≤ 1 := by
  rw [stamp, abs_pow, abs_mul]
  exact pow_le_one₀ (by positivity)
    ((mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one _)).trans (Real.abs_sin_le_one _))

lemma continuous_stamp (m : ℕ) : Continuous (Function.uncurry (stamp m)) := by
  unfold Function.uncurry stamp
  fun_prop

lemma stamp_neg (m : ℕ) (t y : ℝ) : stamp m (-t) y = stamp m t y := by
  rw [stamp, mul_neg, neg_div, Real.cos_neg]
  rfl

lemma stamp_pow (m k : ℕ) (t y : ℝ) :
    (stamp m t y)^k = stamp (m*k) t y := by
  rw [stamp, stamp, ← pow_mul, mul_assoc]

lemma stamp_periodic (m : ℕ) (t : ℝ) : Function.Periodic (stamp m t) 1 := by
  intro y
  rw [stamp, mul_add_one, Real.sin_add_pi, mul_neg, (even_two_mul m).neg_pow]
  rfl

lemma stamp_add_int (m : ℕ) (t y : ℝ) (i : ℤ) : stamp m t (y+i) = stamp m t y := by
  simpa only [mul_one] using (stamp_periodic m t).int_mul i y

lemma norm_hetero (y : ℝ) : ‖hetero y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_hetero : Continuous hetero := by
  unfold hetero
  fun_prop

lemma hetero_add_int (y : ℝ) (i : ℤ) : hetero (y+i) = hetero y * I^i := by
  unfold hetero
  push_cast
  rw [show pi * (y + i) / 2 * I = Real.pi * y / 2 * I + i * (Real.pi / 2 * I) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

lemma decodeCoeff_neg (m : ℕ) (t : ℝ) : decodeCoeff m (-t) = decodeCoeff m t := by
  simp only [decodeCoeff, stamp_neg]

lemma decodeCoeff_ne (m : ℕ) {t : ℝ} (ht : |t| < 1) :
    decodeCoeff m t ≠ 0 := by
  have f : Continuous (fun y => hetero y * stamp m t y) :=
    continuous_hetero.mul
      (Complex.continuous_ofReal.comp ((continuous_stamp m).comp
        ((continuous_const (y := t)).prodMk continuous_id')))
  suffices 0 < Complex.reCLM (decodeCoeff m t) by
    intro h
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  rw [decodeCoeff, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    (f.intervalIntegrable _ _)]
  have re (y : ℝ) : Complex.reCLM (hetero y * stamp m t y) =
      cos (pi*y/2) * stamp m t y := by
    rw [Complex.reCLM_apply, Complex.mul_re, hetero, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hp := Real.pi_pos
  apply intervalIntegral.integral_pos zero_lt_one (Complex.reCLM.continuous.comp f).continuousOn
  · rintro y ⟨yl, yu⟩
    rw [Function.comp_apply, re]
    refine mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) (stamp_nonneg ..)
    · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
    · gcongr
      exact mul_le_of_le_one_right hp.le yu
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [Function.comp_apply, re, stamp, mul_one_div, Real.sin_pi_div_two, mul_one]
    have : 0 < cos (pi*t/2) := by
      apply Real.cos_pos_of_mem_Ioo
      rw [mem_Ioo, ← abs_lt, abs_div, abs_mul, abs_of_pos hp, abs_of_pos (zero_lt_two' ℝ)]
      gcongr
      exact mul_lt_of_lt_one_right hp ht
    exact mul_pos (Real.cos_pos_of_mem_Ioo (by constructor <;> linarith only [hp])) (pow_pos this _)

namespace Grid

variable (x : Grid)

lemma fine_point (y : ℕ) (i : ℤ) : x.fine y (x.point y i) = i := by
  rw [fine, point_zero, point, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (x.width_pos y).ne']

lemma ratio_pos : 0 < x.ratio := inv_pos.mpr (pow_pos zero_lt_two _)

lemma ratio_lt : x.ratio < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two x.edge_pos.ne')

lemma ratio_mul (y : ℕ) : x.ratio * x.radius y = x.radius (y+1) := by
  rw [ratio, radius, radius, ← mul_inv, ← pow_add, mul_add_one, add_comm]

lemma guardWidth_pos (y : ℕ) : 0 < x.guardWidth y := inv_pos.mpr (pow_pos zero_lt_two _)

end Grid

end Code

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
