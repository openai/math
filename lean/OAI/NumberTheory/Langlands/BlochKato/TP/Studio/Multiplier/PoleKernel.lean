module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Multiplier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.KernelTilt
import OAI.Analysis.Langlands.LaplaceConvolution

/-!
# Integrable-kernel and simple-pole multipliers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Real (exp)
open scoped ContDiff


namespace Multiplier

open Analysis.Langlands

open MeasureTheory Set

variable {U : Set ℝ}

private def kern (p : ℂ) (S : Set ℝ) :=
  S.indicator (fun x : ℝ => Complex.exp (-p*x))

private theorem weighted (z p : ℂ) (S : Set ℝ) :
    (fun x : ℝ => Complex.exp (z*x) • kern p S x) =
      S.indicator (fun x : ℝ => Complex.exp ((z-p)*x)) := by
  ext x : 1
  by_cases hx : x ∈ S
  · rw [kern, indicator_of_mem hx, indicator_of_mem hx, smul_eq_mul, ← Complex.exp_add]
    congr 1
    ring
  simp [kern,hx]

private theorem pole (p : ℂ) (h : (∀ x ∈ U, p.re < x) ∨ (∀ x ∈ U, x < p.re)) :
    ∃ g : ℝ → ℂ, (∀ z : ℂ, z.re ∈ U → LaplaceIntegrable g z) ∧
      ∀ z : ℂ, z.re ∈ U → laplace g z = (z-p)⁻¹ := by
  rcases h with h | h
  · refine ⟨kern p (Iic 0), fun z hz => ?_, fun z hz => ?_⟩
    · rw [LaplaceIntegrable,weighted,integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_exp_mul_complex_Iic (sub_pos.mpr (h _ hz)) _
    have pos : 0 < (z-p).re := sub_pos.mpr (h _ hz)
    unfold laplace
    rw [weighted,integral_indicator measurableSet_Iic,integral_exp_mul_complex_Iic pos]
    simp
  refine ⟨fun x => -kern p (Ioi 0) x, fun z hz => LaplaceIntegrable.neg ?_, fun z hz => ?_⟩
  · rw [LaplaceIntegrable,weighted,integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_exp_mul_complex_Ioi (sub_neg.mpr (h _ hz)) _
  have neg : (z-p).re < 0 := sub_neg.mpr (h _ hz)
  rw [laplace_neg,laplace,weighted,integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Ioi neg]
  simp [div_eq_mul_inv]

theorem kernel {g : ℝ → ℂ} (hg : ∀ z : ℂ, z.re ∈ U → LaplaceIntegrable g z) :
    Multiplier U (laplace g) := by
  refine ⟨fun f x => ∫ y, g y * f (x-y), ?_⟩
  intro a δ s f hf
  refine ⟨rapid_conv (hg _ s.plus) (hg _ s.minus) s.pos hf, ?_⟩
  intro z hz
  exact laplace_mul_convolution (hg _ (hz.symm ▸ s.center))
    (hf.integrable_lt s.pos hz)

theorem simplePole (p : ℂ) (h : (∀ x ∈ U, p.re < x) ∨ (∀ x ∈ U, x < p.re)) :
    Multiplier U (fun z => (z-p)⁻¹) := by
  obtain ⟨_,hg,e⟩ := pole p h
  exact (kernel hg).congr e

end Multiplier

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
