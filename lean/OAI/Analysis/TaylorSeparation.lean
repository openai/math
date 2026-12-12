module

public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Separation by rescaling Taylor series

When every natural rescaling of a family of analytic germs annihilates a
formal linear combination, each coefficient gives a linear relation among the
original germs.
-/

@[expose] public noncomputable section

namespace OAI.Analysis

open OAI.NumberTheory.Transcendence
open PowerSeries Filter
open scoped Topology

variable {e : Type*} [Fintype e]

lemma coeff_taylorSeries_rescale {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (b : ℂ) (n) :
    coeff n (taylorSeries 0 (fun z => f (b * z))) = coeff n (taylorSeries 0 f) * b ^ n := by
  refine coeff_taylorSeries_of_eventually_hasSum (a := fun n => coeff n (taylorSeries 0 f) * b ^ n)
    ?_ n
  have t : Tendsto (b * ·) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul b
  simpa [mul_pow, mul_assoc] using t.eventually (eventually_hasSum_taylorSeries h)

lemma coeff_mul_sum_range {R : Type*} [CommRing R] (n : ℕ) (x y : PowerSeries R) :
    coeff n (x * y) = ∑ i ∈ Finset.range (n+1), coeff (n-i) x * coeff i y := by
  rw [mul_comm, coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i y * coeff j x)]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

lemma taylorSeries_rescale_linearCombination_eq_zero_iff {f : e → ℂ → ℂ} (h : ∀ i, AnalyticAt ℂ (f i) 0) (x : e → PowerSeries ℂ) :
    (∀ b : ℕ, ∑ i, x i * taylorSeries 0 (fun z => f i (b * z)) = 0) ↔
    (∀ d, ∀ᶠ z in 𝓝 0, ∑ i, coeff d (x i) * f i z = 0) := by
  let a (d r) : ℂ := ∑ i, coeff d (x i) * coeff r (taylorSeries 0 (f i))
  have rhs (d) : (∀ᶠ z in 𝓝 0, ∑ i, coeff d (x i) * f i z = 0) ↔ ∀ r, a d r = 0 := by
    have ha (i) (_ : i ∈ Finset.univ) : AnalyticAt ℂ (fun z => coeff d (x i) * f i z) 0 :=
      analyticAt_const.mul (h i)
    change (_ =ᶠ[𝓝 0] 0) ↔ _
    rw [← taylorSeries_eq_zero_iff (Finset.analyticAt_fun_sum _ ha), taylorSeries_fun_sum ha]
    rw [PowerSeries.ext_iff]
    simp [a, taylorSeries_const_mul]
  simp_rw [rhs]
  have key (b : ℕ) (n) :
      coeff n (∑ i, x i * taylorSeries 0 (fun z => f i (b * z))) =
      ∑ r ∈ Finset.range (n+1), a (n-r) r * b^r := by
    simp only [map_sum, coeff_mul_sum_range, coeff_taylorSeries_rescale (h _)]
    rw [Finset.sum_comm]
    simp only [a, Finset.sum_mul, mul_assoc]
  simp_rw [PowerSeries.ext_iff, key, map_zero]
  refine ⟨fun he d r => ?_, fun he _ _ => by simp [he]⟩
  let P := ∑ s ∈ Finset.range (d+r+1), Polynomial.monomial s (a (d+r-s) s)
  have zero : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨b,rfl⟩
    change P.eval (b:ℂ) = 0
    simpa [P, Polynomial.eval_finsetSum] using he b (d+r)
  have : P.coeff r = 0 := by simp [zero]
  simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] using this

end OAI.Analysis
