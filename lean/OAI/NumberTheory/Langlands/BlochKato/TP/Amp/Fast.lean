module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Band
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Fast amplitude bands
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Analysis.Langlands

open Filter

open scoped NNReal

private lemma le_to {a : ℝ≥0} {x : ℝ} (h : a ≤ x) : a ≤ x.toNNReal := by
  simpa using Real.toNNReal_le_toNNReal h

variable (ρ s : ℝ)

def fast (h : 0 < ρ ∧ ρ ≤ 0.00005) (hs : 0 < s) : Band where
  v k := (Real.exp (s * ((((2 : ℝ)^k)^10)^ρ))).toNNReal
  one _ := by exact le_to (Real.one_le_exp (by positivity))
  mono := by
    intro i j e
    apply Real.toNNReal_le_toNNReal
    apply Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left _ hs.le)
    apply Real.rpow_le_rpow (by positivity) _ h.1.le
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) e) _
  mild := by
    have e : ∀ᶠ k : ℕ in atTop,
        s * ((((2 : ℝ)^k)^10)^(0.00005:ℝ)) ≤ ((2 : ℝ)^k)^(0.0006:ℝ) := by
      apply Growth.atTopNat
      intro U _ hu
      growth [hs, hu]
    filter_upwards [e] with k hk
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    apply le_trans _ hk
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ (one_le_pow₀ (by norm_num))) h.2
  covers := by
    have e : ∀ᶠ k : ℕ in atTop, ((2 : ℝ)^k)^ρ ≤ s * ((((2 : ℝ)^k)^10)^ρ) := by
      apply Growth.atTopNat
      intro U _ hu
      growth +allPairs [h.1, h.2, hs, hu]
    filter_upwards [w_mild h.1, e] with k hk e
    exact le_to (hk.trans (Real.exp_le_exp.mpr e))

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
