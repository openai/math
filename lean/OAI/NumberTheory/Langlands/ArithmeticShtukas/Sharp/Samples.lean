module

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space.Budgets
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Space.Slot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp.Tests
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Polynomial dependence along station multiples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp

open Filter Topology

variable {n : ℕ}

open Polynomial

private lemma binomial {R : Type} [Ring R] [Algebra ℂ R] {u : R} {d : ℕ}
    (hu : (u-1)^(d+1) = 0) (m : ℕ) :
    u^m = ∑ j ∈ Finset.range (d+1), (m.choose j : ℂ) • (u-1)^j := by
  have h := (Commute.one_right (u-1)).add_pow m
  rw [sub_add_cancel] at h
  simp only [one_pow, mul_one] at h
  rw [h]
  simp_rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  rcases le_total m d with le | le
  · refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    simp [Nat.choose_eq_zero_of_lt (show m < i by simp at hi; omega)]
  · symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    simp [pow_eq_zero_of_le (show d+1 ≤ i by simpa using hi) hu]

namespace Space.Spec

variable {S : Space n} (a : S.Spec)

private lemma expansion {d : ℕ} (degree : S.Degree d) (k) (x : S.slot a) :
    ∃ v : ℕ → S.V, ∀ m : ℕ,
      (a.chi k)⁻¹ ^ m • S.step (m • k) x =
      ∑ j ∈ Finset.range (d+1), (m.choose j : ℂ) • v j := by
  refine ⟨fun j => ((a.U k - 1)^j) x, fun m => ?_⟩
  rw [a.step_U, binomial (degree a k)]
  simp

private lemma faded {r : ℂ} (hr : ‖r‖ < 1) (j : ℕ) :
    Tendsto (fun m : ℕ => r^m * (m.choose j : ℂ)) atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  rw [← summable_nat_add_iff j]
  refine ((summable_choose_mul_geometric_of_norm_lt_one j hr).mul_right (r^j)).congr fun m => ?_
  rw [mul_assoc, ← pow_add, mul_comm]

theorem fade (k : Lag n) (x : S.slot a) {b : ℂ} (h : ‖b * a.chi k‖ < 1) :
    Tendsto (fun m : ℕ => b^m • S.step (m • k) x) atTop (𝓝 0) := by
  obtain ⟨d, deg⟩ := S.exists_degree
  obtain ⟨v, hv⟩ := a.expansion deg k x
  have eqn (m : ℕ) : b^m • S.step (m • k) x =
      ∑ j ∈ Finset.range (d+1), ((b * a.chi k)^m * (m.choose j : ℂ)) • v j := by
    simp_rw [mul_smul, ← Finset.smul_sum]
    rw [← hv, smul_smul, ← mul_pow, mul_inv_cancel_right₀ (a.chi_ne _)]
  simp_rw [eqn]
  simpa using tendsto_finsetSum (Finset.range (d+1)) (fun j _ => (faded h j).smul_const (v j))

end Space.Spec

namespace Trial

variable (t : Trial n)

def rate (a : t.X.Spec) (b : t.Y.Spec) (s : Stop n) : ℂ :=
  a.chi (-s.1) * b.chi (-s.2)

lemma rate_ne (a b s) : t.rate a b s ≠ 0 :=
  mul_ne_zero (a.chi_ne _) (b.chi_ne _)

theorem samples {p q} (dx : t.X.Degree p) (dy : t.Y.Degree q)
    {a : t.X.Spec} {b : t.Y.Spec} (x : t.X.slot a) (y : t.Y.slot b) (B : t.Form) (s : Stop n) :
    ∃ f : Polynomial ℂ, f.natDegree ≤ p+q ∧ ∀ m : ℕ,
      (t.rate a b s)⁻¹ ^ m * t.adv B (m • s) x y = f.eval (m : ℂ) := by
  let c j := descPochhammer ℂ j * Polynomial.C (j.factorial : ℂ)⁻¹
  have eval_c (m j : ℕ) : (c j).eval (m : ℂ) = m.choose j := by
    simp [c, Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv]
  have deg_c {j r} (h : j ∈ Finset.range (r+1)) : (c j).natDegree ≤ r :=
    (natDegree_mul_C_le ..).trans <| by simpa [descPochhammer_natDegree] using h
  obtain ⟨v, hv⟩ := a.expansion dx (-s.1) x
  obtain ⟨w, hw⟩ := b.expansion dy (-s.2) y
  refine ⟨∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (q+1),
    c i * c j * Polynomial.C (B (v i) (w j)), ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
      natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (natDegree_mul_C_le ..).trans <|
          natDegree_mul_le.trans (add_le_add (deg_c hi) (deg_c hj))
  · intro m
    calc
      _ = B ((a.chi (-s.1))⁻¹ ^ m • t.X.step (m • -s.1) x)
          ((b.chi (-s.2))⁻¹ ^ m • t.Y.step (m • -s.2) y) := by
        simp [adv_apply, rate, mul_pow, mul_assoc]
      _ = _ := by
        rw [hv, hw, map_sum B, LinearMap.sum_apply]
        simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul, eval_finsetSum, eval_mul,
          eval_C, eval_c, mul_assoc, mul_left_comm]

end Trial

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sharp
