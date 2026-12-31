module

public import OAI.NumberTheory.Langlands.MinusDirichlet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.FrameCore
import Mathlib.NumberTheory.LSeries.Nonvanishing
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Minus.Reflect

/-!
# Factorization and positivity at the pole
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


namespace Minus

open Complex _root_.MeasureTheory Set
open scoped ComplexOrder

open ArithmeticIntersections Filter
open scoped Topology

private lemma chi {u : ℂ} (hu : 0 < u.re) :
    chi3.completedLFunction u = chi3.LFunction u * Gammaℝ (u+1) := by
  rw [chi3.LFunction_eq_completed_div_gammaFactor u (.inr (by decide)),
    chi3_odd.gammaFactor_def, div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by rw [add_re,one_re]; positivity))]

private lemma rate_pow (u : ℂ) :
    (rate:ℂ)^(-u) = (2*(Real.pi:ℂ))^(-u) * 3^(u/2) := by
  rw [rate, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    ← cpow_mul_ofReal_nonneg (by norm_num)]
  push_cast
  rw [show -(1/2:ℂ)*-u = u/2 by ring]

theorem expansion {z : ℂ} (hz : 1/2 < z.re) :
    annihilator z = productL (1/2+z) * kernel z := by
  rw [annihilator, productL, kernel]
  set u := 1/2+z
  have hu : 1 < u.re := by unfold u; rw [add_re]; norm_num; linarith
  have hp : 0 < u.re := zero_lt_one.trans hu
  have e : completedRiemannZeta u = riemannZeta u * Gammaℝ u := by
    rw [riemannZeta_def_of_ne_zero (ne_zero_of_re_pos hp),
      div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hp)]
  rw [xi_eq (ne_zero_of_re_pos hp) (by rintro h; simp [h] at hu), signXi, e, chi hp, rate_pow]
  have g := Gammaℝ_mul_Gammaℝ_add_one u
  rw [Gammaℂ_def] at g
  linear_combination (1-z^2) * u * (u-1) * riemannZeta u * 3^(u/2) * chi3.LFunction u * g

private lemma pos : 0 < chi3.LFunction 1 := by
  have h : Tendsto (fun x : ℝ => ((x:ℂ)-1)*productL x) (𝓝[>] 1) (𝓝 (chi3.LFunction 1)) := by
    have v : Tendsto ofReal (𝓝[>] 1) (𝓝 1) := by
      simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have w : Tendsto ofReal (𝓝[>] 1) (𝓝[≠] 1) := tendsto_nhdsWithin_iff.mpr ⟨v, by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      simpa using hx.ne'⟩
    simpa only [Function.comp_def, one_mul, mul_assoc, productL] using
      (riemannZeta_residue_one.comp w).mul
        (((chi3.differentiableAt_LFunction 1 (.inr chi3_ne_one)).continuousAt.tendsto).comp v)
  refine lt_of_le_of_ne (ge_of_tendsto h ?_) (chi3.LFunction_apply_one_ne_zero chi3_ne_one).symm
  filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
  exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hx.le)) (productL_nonneg hx)

theorem annihilator_pos : 0 < annihilator (1/2) := by
  have g : 0 < Gammaℝ (1+1) := by
    rw [Gammaℝ_def, show -(1+1:ℂ)/2 = -1 by norm_num,
      show (1+1:ℂ)/2 = 1 by norm_num, Gamma_one, mul_one, cpow_neg_one,
      ← ofReal_inv]
    positivity
  have h : xi 1 = 1 := by simp [xi]
  rw [annihilator, show 1/2 + (1/2:ℂ) = 1 by norm_num, h, mul_one, signXi, ← sqrt3,
    chi (by norm_num : (0:ℝ) < (1:ℂ).re)]
  exact mul_pos (by norm_num) (mul_pos (by positivity) (mul_pos pos g))

end Minus

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
