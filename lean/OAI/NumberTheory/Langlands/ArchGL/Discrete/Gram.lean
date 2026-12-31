module

public import OAI.NumberTheory.Langlands.ArchGL.DiscreteDefs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L2Space
import OAI.NumberTheory.Langlands.ArchGL.Discrete.Laplace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Coherent vectors for discrete series

The representation with coefficient `discreteCoeff` (weight `k + 1`) is built directly on L²(ℝ).
A point g gives a vector, up to a scalar the positive (resp. negative) half exponential with
complex parameter g · i according as det g is positive (resp. negative). Here we compute the
Gram matrix as a function of the difference in GL₂.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL.Discrete

open Set Complex MeasureTheory
open scoped ComplexConjugate InnerProductSpace

abbrev G := MGL 2 ℝ
abbrev D (g : G) : ℝ := MGL.det g

def num (g : G) := (g 0 0 : ℂ) - (g 0 1 : ℂ) * I
def den (g : G) := (g 1 1 : ℂ) + (g 1 0 : ℂ) * I
/-- `−i (g · i)` where the dot is Möbius action. -/
def z (g : G) := num g / den g

/-- Coherent function attached to g. -/
def wave (k : ℕ) (g : G) (x : ℝ) : ℂ :=
  if 0 < D g * x then
    Real.sqrt |D g| * (Real.sqrt (D g * x) : ℂ) ^ k / den g ^ (k + 1) *
      exp (-z g * x)
  else 0

lemma D_ne (g : G) : D g ≠ 0 := (MGL.det g).ne_zero

lemma D_mul (g h : G) : D (g * h) = D g * D h := by
  simp only [D, map_mul, Units.val_mul]

lemma D_formula (g : G) : D g = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two _

lemma den_ne (g : G) : den g ≠ 0 := by
  intro h
  have a := congrArg re h
  have b := congrArg im h
  simp [den] at a b
  exact D_ne g (by rw [D_formula, a, b]; ring)

lemma z_re (g : G) : (z g).re = D g / normSq (den g) := by
  rw [z, div_re, ← add_div, D_formula]
  congr 1
  simp [den, num, sub_eq_add_neg]

private def rate (g h : G) := (conj (z g) + z (g * h)) / (D g : ℂ)

private lemma rate_pos (g h : G) (hh : 0 < D h) : 0 < (rate g h).re := by
  rw [rate, div_ofReal_re, add_re, conj_re, z_re, z_re, D_mul, mul_div_assoc, add_div,
    mul_div_cancel_left₀ _ (D_ne g), div_right_comm, div_self (D_ne g)]
  exact add_pos (div_pos one_pos (normSq_pos.mpr (den_ne _)))
    (div_pos hh (normSq_pos.mpr (den_ne _)))

private lemma den_mul_rate (g h : G) :
    conj (den g) * den (g * h) * rate g h = num h + den h := by
  rw [rate, ← mul_div_assoc, div_eq_iff (ofReal_ne_zero.mpr (D_ne g)), z, map_div₀, z,
    mul_add, ← mul_div_assoc, ← mul_div_assoc,
    mul_assoc, mul_div_cancel_left₀ _ (by simp [den_ne]),
    mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ (den_ne _)]
  rw [D_formula]
  apply Complex.ext <;>
    simp [den, num, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Equivalent coefficient form. -/
lemma discreteCoeff_eq (m : ℕ) (g : G) :
    discreteCoeff m g = (2 * (Real.sqrt (D g) : ℂ) / (num g + den g)) ^ m := by
  unfold discreteCoeff
  congr 2
  unfold num den
  ring

private lemma D_scaled (g h : G) (x : ℝ) :
    D (g * h) * (x / D g) = D h * x := by
  rw [D_mul, ← mul_div_assoc, mul_assoc, mul_div_cancel_left₀ _ (D_ne g)]

private lemma wave_integrand (k : ℕ) (g h : G) (hh : 0 < D h) (x : ℝ) :
    conj (wave k g (x / D g)) * wave k (g * h) (x / D g) =
      ((|D g| : ℝ) : ℂ) *
      ((Real.sqrt (D h) : ℂ) / (conj (den g) * den (g * h))) ^ (k + 1) *
      (Ioi 0).indicator (fun y : ℝ => (y : ℂ) ^ k * exp (-rate g h * y)) x := by
  rw [wave, mul_div_cancel₀ _ (D_ne g)]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx), ite_eq_left hx, wave, D_scaled, ite_eq_left (mul_pos hh hx),
      map_mul, mul_mul_mul_comm]
    simp only [map_div₀, map_mul, map_pow, conj_ofReal]
    have e : conj (exp (-z g * ((x / D g : ℝ) : ℂ))) * exp (-z (g * h) * ((x / D g : ℝ) : ℂ))
        = exp (-rate g h * x) := by
      rw [← exp_conj, ← exp_add, map_mul, map_neg, conj_ofReal, ofReal_div, rate]
      congr 1
      ring
    rw [e, ← mul_assoc]
    congr 1
    rw [D_mul, abs_mul, abs_of_pos hh, Real.sqrt_mul (abs_nonneg _), Real.sqrt_mul hh.le]
    push_cast
    -- Regroup powers of the square roots
    rw [div_mul_div_comm, ← mul_pow, mul_mul_mul_comm, ← mul_pow,
      mul_left_comm (Real.sqrt x : ℂ), ← ofReal_mul (Real.sqrt x), Real.mul_self_sqrt hx.le,
      ← mul_assoc (Real.sqrt |D g| : ℂ) (Real.sqrt |D g| : ℂ), ← ofReal_mul,
      Real.mul_self_sqrt (abs_nonneg _), div_pow, mul_pow (Real.sqrt (D h) : ℂ),
      pow_succ (Real.sqrt (D h) : ℂ)]
    ring
  · simp [hx]

def gramNorm (k : ℕ) := (k.factorial : ℝ) / 2 ^ (k + 1)

lemma gramNorm_pos (k : ℕ) : 0 < gramNorm k := by unfold gramNorm; positivity

theorem integral_wave (k : ℕ) (g h : G) :
    ∫ x, conj (wave k g x) * wave k (g * h) x =
      gramNorm k * discreteCoeff (k + 1) h := by
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr (abs_ne_zero.mpr (D_ne g)))
  rw [← real_smul, ← Measure.integral_comp_div]
  obtain hh | hh := lt_or_gt_of_ne (D_ne h)
  · have e (x : ℝ) : conj (wave k g (x / D g)) * wave k (g * h) (x / D g) = 0 := by
      rw [wave, mul_div_cancel₀ _ (D_ne g)]
      split
      next hx => rw [wave, D_scaled, ite_eq_right (mul_neg_of_neg_of_pos hh hx).not_gt, mul_zero]
      · simp
    simp_rw [e, discreteCoeff_eq, Real.sqrt_eq_zero_of_nonpos hh.le]
    simp
  · simp_rw [wave_integrand k g h hh]
    rw [integral_const_mul, integral_indicator measurableSet_Ioi,
      integral_laplace k (rate_pos g h hh), discreteCoeff_eq, gramNorm]
    push_cast
    rw [mul_assoc, div_pow, div_mul_div_comm, ← mul_pow, den_mul_rate,
      div_pow, mul_pow, ← mul_div_assoc (_ / _), ← mul_assoc _ ((2 : ℂ) ^ _),
      div_mul_cancel₀ _ (show (2 : ℂ) ^ (k + 1) ≠ 0 from pow_ne_zero _ two_ne_zero),
      mul_comm _ (k.factorial : ℂ)]

abbrev H : Type := Lp (α := ℝ) ℂ 2 volume

lemma discreteCoeff_one (m : ℕ) : discreteCoeff m 1 = 1 := by
  norm_num [discreteCoeff]

lemma measurable_wave (k : ℕ) (g : G) : Measurable (wave k g) := by
  unfold wave
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
    (by fun_prop) measurable_const

lemma memLp_wave (k : ℕ) (g : G) : MemLp (wave k g) 2 volume := by
  have hi : Integrable (fun x => conj (wave k g x) * wave k g x) := by
    by_contra hn
    have h := integral_wave k g 1
    rw [discreteCoeff_one, mul_one, mul_one, integral_undef hn] at h
    exact (gramNorm_pos k).ne (by exact_mod_cast h)
  rw [memLp_two_iff_integrable_sq_norm (measurable_wave k g).aestronglyMeasurable]
  simpa only [norm_mul, norm_conj, sq] using hi.norm

/-- Coherent vector. -/
def e (k : ℕ) (g : G) : H := (memLp_wave k g).toLp _

lemma coe_e (k : ℕ) (g : G) :
    ∀ᵐ x ∂volume, e k g x = wave k g x := (memLp_wave k g).coeFn_toLp

theorem inner_e (k : ℕ) (g h : G) :
    ⟪e k g, e k h⟫_ℂ = gramNorm k * discreteCoeff (k + 1) (g⁻¹ * h) := by
  rw [← integral_wave k g, mul_inv_cancel_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_e k g, coe_e k h] with x hg hh
  rw [hg, hh, RCLike.inner_apply']

end OAI.NumberTheory.Langlands.ArchGL.Discrete
