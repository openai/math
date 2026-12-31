module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BandRate
public import OAI.NumberTheory.Langlands.ExplicitArchDefs

import OAI.NumberTheory.Langlands.ExplicitDigamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Archimedean evaluation on one band

Here, rather than differentiating in the band length and evaluating at infinity,
we integrate directly. With the subtraction at 1 (as in `archDist`),
the twice-integrand has a simple expression on each side of the band length:

* inside: affine in tanh(x/2)
* outside: logarithmic derivative of (1 + exp(-x)) / (1 - exp(-x))
-/

public noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

variable {μ β ℓ : ℝ}

/-- Band overlap template, specified on nonnegative shifts. -/
@[expose] def bandR (ℓ x : ℝ) : ℝ :=
  if x ≤ ℓ then sinh ((ℓ - x) / 2) / sinh (ℓ / 2) else 0

lemma bandR_zero (hl : 0 < ℓ) : bandR ℓ 0 = 1 := by
  simp [bandR, hl.le, (sinh_pos_iff.mpr (half_pos hl)).ne']

private def kernel (μ ℓ x : ℝ) : ℝ :=
  2 * ((exp (-(1/2 + μ)*x) * bandR ℓ x - exp (-x)) / (1 - exp (-2*x)))

private def inside (β c x : ℝ) : ℝ :=
  (β - c + (1 - β * c) * (sinh (x/2) / cosh (x/2))) / 2

private theorem hyp (x : ℝ) :
    exp (-(x/2)) * cosh (x/2) = (1 + exp (-x)) / 2 ∧
    exp (-(x/2)) * sinh (x/2) = (1 - exp (-x)) / 2 := by
  rw [cosh_eq, sinh_eq, ← mul_div_assoc, ← mul_div_assoc, mul_add, mul_sub,
    ← exp_add, neg_add_cancel, exp_zero, ← exp_add,
    show -(x/2) + -(x/2) = -x by ring]
  exact ⟨rfl, rfl⟩

private lemma negExp {x : ℝ} (hx : 0 < x) : 0 < 1 - exp (-x) :=
  sub_pos.mpr <| exp_lt_one_iff.mpr (neg_neg_of_pos hx)

private lemma den (x : ℝ) :
    1 - exp (-2*x) = (1 + exp (-x)) * (1 - exp (-x)) := by
  rw [show -2*x = -x + -x by ring, exp_add]
  ring

private lemma kernel_inside (hl : 0 < ℓ) (hp : μ = 0 ∧ β = 1 ∨ μ = 1 ∧ β = -1) :
    EqOn (kernel μ ℓ) (inside β (cosh (ℓ/2) / sinh (ℓ/2))) (Ioc 0 ℓ) := by
  set c := cosh (ℓ/2) / sinh (ℓ/2)
  intro x hx
  have hr : exp (-(x/2)) * bandR ℓ x =
      (1 + exp (-x)) / 2 - c * ((1 - exp (-x)) / 2) := by
    rw [bandR, ite_eq_left hx.2, sub_div, sinh_sub, ← (hyp x).1, ← (hyp x).2]
    unfold c
    have := sinh_pos_iff.mpr (half_pos hl)
    field_simp
  have ht : sinh (x/2) / cosh (x/2) = (1 - exp (-x)) / (1 + exp (-x)) := by
    rw [← mul_div_mul_left _ _ (exp_pos (-(x/2))).ne', (hyp x).1, (hyp x).2,
      div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  unfold kernel inside
  rw [den, ht]
  have := negExp hx.1
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [show -(1/2 + 0)*x = -(x/2) by ring, hr]
    field_simp
    ring
  · rw [show -(1/2 + 1)*x = -x + -(x/2) by ring, exp_add, mul_assoc, hr]
    field_simp
    ring

private lemma inside_cont (β c : ℝ) : Continuous (inside β c) :=
  (continuous_const.add (continuous_const.mul
    ((continuous_sinh.comp (continuous_id.div_const 2)).div
      (continuous_cosh.comp (continuous_id.div_const 2)) (fun _ => (cosh_pos _).ne')))).div_const 2

private lemma inside_integral (β c : ℝ) (hl : 0 < ℓ) :
    ∫ x in Ioc 0 ℓ, inside β c x =
      (β - c) * (ℓ/2) + (1 - β * c) * log (cosh (ℓ/2)) := by
  let F (x : ℝ) := (β - c) * (x/2) + (1 - β * c) * log (cosh (x/2))
  have hd (x : ℝ) : HasDerivAt F (inside β c x) x := by
    have h := (hasDerivAt_id' x).div_const 2
    convert! (h.const_mul (β - c)).add
      ((h.cosh.log (cosh_pos _).ne').const_mul (1 - β * c)) using 1
    unfold inside
    ring
  rw [← intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((inside_cont β c).intervalIntegrable _ _)]
  simp [F]

private def outerPrim (x : ℝ) := log (1 + exp (-x)) - log (1 - exp (-x))

private lemma outerPrim_lim : Tendsto outerPrim atTop (𝓝 0) := by
  have h := tendsto_exp_neg_atTop_nhds_zero
  unfold outerPrim
  simpa using (((tendsto_const_nhds (x := 1)).add h).log (by norm_num)).sub
    (((tendsto_const_nhds (x := 1)).sub h).log (by norm_num))

private lemma outerPrim_deriv (hl : 0 < ℓ) (μ x : ℝ) (hx : x ∈ Ici ℓ) :
    HasDerivAt outerPrim (kernel μ ℓ x) x := by
  have hr : bandR ℓ x = 0 := by
    rcases (mem_Ici.mp hx).eq_or_lt with rfl | h
    · simp [bandR]
    · rw [bandR, ite_eq_right (not_le.mpr h)]
  have he := (hasDerivAt_id' x).neg.exp
  have hn := negExp (hl.trans_le hx)
  have hp : 0 < 1 + exp (-x) := by positivity
  convert! ((he.const_add 1).log hp.ne').sub ((he.const_sub 1).log hn.ne') using 1
  rw [kernel, hr, den]
  simp only [Pi.neg_apply]
  field_simp
  ring

private lemma outerPrim_log (hl : 0 < ℓ) :
    outerPrim ℓ = log (cosh (ℓ/2)) - log (sinh (ℓ/2)) := by
  have hp : 0 < 1 + exp (-ℓ) := by positivity
  have hc := congrArg log (hyp ℓ).1
  have hs := congrArg log (hyp ℓ).2
  rw [log_mul (exp_ne_zero _) (cosh_pos _).ne', log_div hp.ne' (by norm_num)] at hc
  rw [log_mul (exp_ne_zero _) (sinh_pos_iff.mpr (half_pos hl)).ne',
    log_div (negExp hl).ne' (by norm_num)] at hs
  unfold outerPrim
  linarith

private lemma kernel_integral (hl : 0 < ℓ) (hp : μ = 0 ∧ β = 1 ∨ μ = 1 ∧ β = -1) :
    ∫ x in Ioi 0, kernel μ ℓ x = -bandArch β ℓ - log (4 * π) - eulerMascheroniConstant := by
  have ho : IntegrableOn (kernel μ ℓ) (Ioi ℓ) := by
    refine integrableOn_Ioi_deriv_of_nonpos' (outerPrim_deriv hl μ) ?_ outerPrim_lim
    intro x hx
    rw [kernel, bandR, ite_eq_right (not_le.mpr hx), den, mul_zero, zero_sub]
    have := negExp (hl.trans hx)
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (by positivity))
  have hi : IntegrableOn (kernel μ ℓ) (Ioc 0 ℓ) :=
    ((inside_cont β _).integrableOn_Ioc).congr_fun (kernel_inside hl hp).symm measurableSet_Ioc
  rw [← Ioc_union_Ioi_eq_Ioi hl.le,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi ho,
    setIntegral_congr_fun measurableSet_Ioc (kernel_inside hl hp), inside_integral _ _ hl,
    integral_Ioi_of_hasDerivAt_of_tendsto' (outerPrim_deriv hl μ) ho outerPrim_lim,
    outerPrim_log hl]
  dsimp only [bandArch]
  ring

private lemma psiOne :
    2 * digammaℝ 1 = -(log (4 * π) : ℂ) - eulerMascheroniConstant := by
  have hl : log (4 * π) = 2 * log 2 + log π := by
    rw [log_mul (by norm_num) pi_pos.ne', show (4:ℝ) = 2 * 2 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  rw [digammaℝ_eq (by simp), ← Complex.digamma_def, Complex.digamma_one_half, hl]
  push_cast
  rw [Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2), Complex.ofReal_ofNat]
  ring

private lemma archDist_eq {q : ℝ → ℂ} (hl : 0 < ℓ) (hp : μ = 0 ∧ β = 1 ∨ μ = 1 ∧ β = -1)
    (hq : ∀ x : ℝ, 0 ≤ x → q x = q 0 * bandR ℓ x) :
    2 * archDist μ q = -(bandArch β ℓ : ℂ) * q 0 := by
  have he : EqOn (fun x => 2 * archIntegrand μ q x)
      (fun x => q 0 * kernel μ ℓ x) (Ioi 0) := by
    intro x hx
    dsimp only [archIntegrand, kernel]
    rw [hq x (mem_Ioi.mp hx).le]
    push_cast
    ring
  rw [archDist, mul_add, ← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi he,
    integral_const_mul, integral_complex_ofReal, kernel_integral hl hp]
  push_cast
  linear_combination -(q 0) * psiOne

lemma archDist_band {q : ℝ → ℂ} (β : ℝ) (hl : 0 < ℓ)
    (hq : ∀ x : ℝ, 0 ≤ x → q x = q 0 * bandR ℓ x) :
    archDist 0 q + archDist 1 q + (β : ℂ) * (archDist 0 q - archDist 1 q) =
      -(bandArch β ℓ : ℂ) * q 0 := by
  have h := archDist_eq hl (.inl ⟨rfl, rfl⟩) hq
  have h' := archDist_eq hl (.inr ⟨rfl, rfl⟩) hq
  have hb : bandArch β ℓ = ((1 + β) * bandArch 1 ℓ + (1 - β) * bandArch (-1) ℓ) / 2 := by
    dsimp only [bandArch]
    ring
  rw [Complex.ofReal_zero] at h
  rw [Complex.ofReal_one] at h'
  rw [hb]
  push_cast
  linear_combination ((1 + (β : ℂ)) / 2) * h + ((1 - (β : ℂ)) / 2) * h'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
