module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeWave
import OAI.Analysis.Langlands.FourierBasic

/-!
# Algebraic rules for the spectral side
-/

@[expose] public section

open MeasureTheory Complex
open scoped ComplexConjugate

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

lemma modeWave_const_mul (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ρ : UDual G) (c : ℂ) (f : ℝ → ℂ) :
    modeWave S h ρ (fun x ↦ c * f x) = c * modeWave S h ρ f := by
  simp only [modeWave, pole, mul_left_comm _ c, angFT_const_mul, integral_const_mul]
  ring

lemma modeWave_zero (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ρ : UDual G) : modeWave S h ρ 0 = 0 := by
  simpa using! modeWave_const_mul S h ρ 0 0

lemma modeWave_conj_neg (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
    (ρ : UDual G) (f : ℝ → ℂ) :
    modeWave S h ρ (fun x ↦ conj (f (-x))) = conj (modeWave S h ρ f) := by
  have e : pole (fun x ↦ conj (f (-x))) = conj (pole f) := by
    rw [pole, ← integral_neg_eq_self, pole, ← integral_conj]
    simp only [neg_neg, map_mul, conj_ofReal, add_comm]
  simp [modeWave, e, angFT_conj, angFT_comp_neg, integral_conj, map_ofNat]


variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {ρ : UDual G}

private lemma integrable_pole' {f : ℝ → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x ↦ ((Real.exp (x/2) + Real.exp (-x/2) : ℝ) : ℂ) * f x) :=
  (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left hc)

lemma modeWave_add_of_integrable {f g : ℝ → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hi : Integrable (angFT f) (modeMeasure S h ρ))
    (hj : Integrable (angFT g) (modeMeasure S h ρ)) :
    modeWave S h ρ (fun x ↦ f x + g x) = modeWave S h ρ f + modeWave S h ρ g := by
  simp only [modeWave, pole, angFT_add (hf.integrable_of_hasCompactSupport hfc)
    (hg.integrable_of_hasCompactSupport hgc), integral_add hi hj, mul_add,
    integral_add (integrable_pole' hf hfc) (integrable_pole' hg hgc)]
  ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections
