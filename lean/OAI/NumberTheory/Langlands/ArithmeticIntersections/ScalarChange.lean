module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairSparse

/-! Scalar spectra through all sparse omissions. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Complex _root_.MeasureTheory

private lemma eqn (S : Set Nat.Primes) :
    scalarResidual S + coeffSeries (weightedCoeff ∅ 1 - weightedCoeff S 1) =
      scalarResidual ∅ := by
  ext t
  simp only [Pi.add_apply, scalarResidual, coeffSeries, Set.notMem_empty, ite_false, tsum_zero,
    mul_zero, sub_zero]
  rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj, ←tsum_mul_left]
  apply tsum_congr
  intro m
  by_cases h : m.1 ∈ S <;>
    simp [weightedCoeff, Set.indicator, h, exp_re, mul_comm t]

private lemma back (S : Set Nat.Primes) :
    scalarResidual ∅ + coeffSeries (weightedCoeff S 1 - weightedCoeff ∅ 1) =
      scalarResidual S := by
  have neg (d) : coeffSeries (-d) = -coeffSeries d := by
    ext t
    simp only [coeffSeries,Pi.neg_apply,neg_mul,neg_re,mul_neg,tsum_neg]
  rw [←eqn S, ←neg_sub (weightedCoeff ∅ 1), neg]
  abel

public theorem ScalarSpectrum.change {S T : Set Nat.Primes} {μ : Measure ℝ}
    (h : ScalarSpectrum S μ) (hS : IsSparse S) (hT : IsSparse T) : ScalarSpectrum T μ := by
  have s := (h.to_pair hS).change_fast (S' := ∅) (b' := 1)
    (fastWeights_of_cosparse (by simp) (by simp) hS Set.Subset.rfl
      (Set.empty_subset _) (fun _ _ => rfl))
  rw [eqn] at s
  have t := s.change_fast (S' := T) (b' := 1)
    (fastWeights_of_cosparse (by simp) (by simp) hT (Set.empty_subset _)
      Set.Subset.rfl (fun _ _ => rfl))
  rw [back] at t
  exact ⟨t.represents,h.growth,h.zeros,h.gap,h.discrete⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
