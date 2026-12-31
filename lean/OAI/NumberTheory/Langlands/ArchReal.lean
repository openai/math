module

public import OAI.NumberTheory.Langlands.ExplicitArchDefs
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Real symmetry -/

public section

namespace OAI.NumberTheory.Langlands

open Complex
open scoped ComplexConjugate

lemma Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have hp : (Real.pi : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]
    exact Real.pi_pos.ne
  rw [Gammaℝ, Gammaℝ, show -conj s / 2 = conj (-s / 2) from by simp [map_ofNat],
    show conj s / 2 = conj (s / 2) from by simp [map_ofNat],
    cpow_conj _ _ hp, conj_ofReal, Gamma_conj, map_mul]

lemma digammaℝ_conj (s : ℂ) : digammaℝ (conj s) = conj (digammaℝ s) := by
  have e : ⇑(starRingEnd ℂ) ∘ Gammaℝ ∘ ⇑(starRingEnd ℂ) = Gammaℝ := by
    funext z
    simp [Gammaℝ_conj]
  have d := congrFun (deriv_conj_conj (f := Gammaℝ)) (conj s)
  simp only [e, Function.comp_apply, starRingEnd_self_apply] at d
  simp only [digammaℝ, logDeriv, Pi.div_apply, d, Gammaℝ_conj, map_div₀]

lemma ofReal_re_digammaℝ (s : ℝ) : ((digammaℝ s).re : ℂ) = digammaℝ s := by
  rw [← conj_eq_iff_re, ← digammaℝ_conj, conj_ofReal]

end OAI.NumberTheory.Langlands
