module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.Analysis.Langlands.Integral

/-!
# Evaluation on a single mode
-/

@[expose] public section
noncomputable section

open MeasureTheory Function Filter
open scoped ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands

open Multiplicative TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

open scoped Frobenius

lemma isCentralMeasure_haarProb : IsCentralMeasure (haarProb G) :=
  (isCentralMeasure_iff _).mpr fun k =>
  ((measurePreserving_mul_right (haarProb G) k⁻¹).comp
    (measurePreserving_mul_left (haarProb G) k)).map_eq

lemma charMoment_haarProb (X : UDual G) : charMoment (haarProb G) X = poleCoeff X := by
  unfold poleCoeff
  split_ifs with hx
  · have hd : (X.dim : ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
    change ((∫ g, (X.ρ g).trace ∂haarProb G) / _) = _
    simp [hx, hd]
  rw [Complex.ofReal_zero]
  by_contra hn
  apply hx
  intro k
  have he := integral_mul_left_eq_self (μ := haarProb G) X.ρ k
  simp_rw [map_mul] at he
  rw [integral_matrix_mul_left (X.integrable_ρ _),
    isCentralMeasure_haarProb.integral_ρ, Matrix.mul_smul, mul_one] at he
  exact smul_right_injective _ hn he

variable (S : Set Nat.Primes) (h : Nat.Primes → Measure G)
  {F : TimeGroup G → ℂ}

lemma rawKernel_eq (hf : IsSignal F)
    (a : ℝ) (b : Nat.Primes × ℕ+ → ℂ) (f : ℝ → ℂ)
    (ha : ∀ x, ∫ g, F (x, g) ∂haarProb G = a * f x.toAdd)
    (hb : ∀ q : Nat.Primes × ℕ+, q.1 ∉ S →
      ∫ y, F (primeShift q y) ∂h q.1 = b q * f (primeTime q))
    (hb' : ∀ q : Nat.Primes × ℕ+, q.1 ∉ S →
      ∫ y, F ((primeShift q y)⁻¹) ∂h q.1 = conj (b q) * f (-primeTime q)) :
    rawKernel S h F = timeKernel S a b f := by
  unfold rawKernel timeKernel
  congr 1
  · rw [kappa, integral_prod, pole]
    · simp_rw [integral_const_mul, ha, mul_left_comm _ (a : ℂ)]
      rw [integral_const_mul]
      rfl
    · change Integrable _ (kappa G)
      exact (hf.continuous_mul (by fun_prop)).integrable
  · apply tsum_congr
    intro q
    by_cases hq : q.1 ∈ S
    · simp [rawKernelTerm, hq]
    · simp [rawKernelTerm, hq, hb q hq, hb' q hq]


lemma rawKernel_eq_scalar [∀ p, IsProbabilityMeasure (h p)]
    (hf : IsSignal F) (f : ℝ → ℂ) (he : ∀ z, F z = f z.1.toAdd) :
    rawKernel S h F = timeKernel S 1 1 f := by
  apply rawKernel_eq S h hf
  · simp [he]
  · simp [he, primeShift]
  · simp [he, primeShift]

variable [∀ p, IsFiniteMeasure (h p)]

lemma rawKernel_eq_of_mode
    (hc : ∀ p, p ∉ S → IsCentralMeasure (h p))
    (hf : IsSignal F) (X : UDual G)
    (hm : ∀ x, ∃ A : X.Mat, ∀ g, F (x, g) = X.poly A g) :
    rawKernel S h F = timeKernel S (poleCoeff X) (traceCoeff h X) (fun x => F (ofAdd x, 1)) := by
  apply rawKernel_eq S h hf
  · intro x
    obtain ⟨A, he⟩ := hm x
    simp_rw [ofAdd_toAdd, he]
    rw [isCentralMeasure_haarProb.integral_poly, charMoment_haarProb]
  · intro q hq
    let ν := (h q.1).map (fun g => g ^ q.2.val)
    obtain ⟨A, he⟩ := hm (ofAdd (primeTime q))
    simp_rw [primeShift, he, traceCoeff_eq_charMoment]
    have hν : IsCentralMeasure ν := (hc _ hq).map_pow _
    exact (integral_map ((continuous_pow _).measurable.aemeasurable)
      (X.poly A).continuous.aestronglyMeasurable).symm.trans (hν.integral_poly ..)
  · intro q hq
    let ν := (h q.1).map (fun g => g ^ q.2.val)
    obtain ⟨A, he⟩ := hm (ofAdd (-primeTime q))
    rw [traceCoeff_eq_charMoment]
    change ∫ y, F (ofAdd (-primeTime q), (y ^ q.2.val)⁻¹) ∂h q.1 =
      conj (charMoment ν X) * _
    simp_rw [he]
    have hν : IsCentralMeasure ν := (hc _ hq).map_pow _
    rw [← charMoment_map_inv, ← hν.map_inv.integral_poly,
      integral_map measurable_inv.aemeasurable (X.poly A).continuous.aestronglyMeasurable]
    exact (integral_map ((continuous_pow _).measurable.aemeasurable)
      ((X.poly A).continuous.comp continuous_inv).aestronglyMeasurable).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
