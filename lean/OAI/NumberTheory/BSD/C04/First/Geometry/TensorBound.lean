module
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi

/-!
## Tensoring sup norm bounds

`tensorBound` propagates inverse norm bounds to external products, e.g. to
recover all product coefficients from a sup bound. We state it with positive
weights multiplying absolute values and also use a cost form with
nonnegative fees on the RHS.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C04.First.GeoInj

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {X : ι → Type} [∀ i, Nonempty (X i)]

theorem tensorFeeBound (v : ℂ → ℝ)
    (f : ∀ i, J i → X i → ℂ) (fee : ∀ i, X i → ℝ) (U : ι → ℝ)
    (hf : ∀ i x, 0 ≤ fee i x) (hU : ∀ i, 0 ≤ U i)
    (h : ∀ i (c : J i → ℂ) (B : ℝ), 0 ≤ B →
      (∀ x, v (∑ j, c j * f i j x) ≤ fee i x * B) →
        ∀ j, v (c j) ≤ U i * B)
    (c : (∀ i, J i) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ x : ∀ i, X i, v (∑ j, c j * ∏ i, f i (j i) (x i)) ≤ (∏ i, fee i (x i)) * B)
    (j : ∀ i, J i) :
    v (c j) ≤ (∏ i, U i) * B := by
  classical
  let δ (i) (k : J i) : ℂ := if j i = k then 1 else 0
  let probe (s : Finset ι) (x : ∀ i, X i) (i) (k : J i) : ℂ :=
    if i ∈ s then δ i k else f i k (x i)
  let fee' (s : Finset ι) (x : ∀ i, X i) (i) : ℝ := if i ∈ s then U i else fee i (x i)
  have main (s : Finset ι) (x : ∀ i, X i) :
      v (∑ k, c k * ∏ i, probe s x i (k i)) ≤ (∏ i, fee' s x i) * B := by
    induction s using Finset.induction_on generalizing x with
    | empty => simpa [probe, fee'] using hc x
    | @insert i s hi ih =>
      let C (j' : J i) := ∑ k, (c k * ∏ l ∈ univ.erase i, probe s x l (k l)) *
        (if j' = k i then (1 : ℂ) else 0)
      rw [← mul_prod_erase _ _ (mem_univ i), mul_assoc]
      have eq : (∑ k, c k * ∏ l, probe (insert i s) x l (k l)) = C (j i) := by
        apply sum_congr rfl
        intro k _
        rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc]
        rw [show probe (insert i s) x i (k i) = _ from ite_eq_left (mem_insert_self ..)]
        congr 2
        refine prod_congr rfl fun l hl => ?_
        simp [probe, (mem_erase.mp hl).1]
      rw [eq, show fee' (insert i s) x i = U i from ite_eq_left (mem_insert_self ..)]
      apply h
      · exact mul_nonneg (prod_nonneg fun _ _ => by unfold fee'; split <;> [apply hU; apply hf]) hB
      · intro y
        let x' := Function.update x i y
        have eq2 : ∑ j', C j' * f i j' y = ∑ k, c k * ∏ l, probe s x' l (k l) := by
          simp only [C, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
          rw [← prod_erase_mul _ (fun l => probe s x' l (k l)) (mem_univ i), ← mul_assoc,
            show probe s x' i (k i) = f i (k i) y by simp [probe, hi, x']]
          congr 2
          refine prod_congr rfl fun l hl => ?_
          simp [probe, x', (mem_erase.mp hl).1]
        rw [eq2]
        refine le_trans (ih x') (le_of_eq ?_)
        rw [← mul_prod_erase _ _ (mem_univ i), mul_assoc,
          show fee' s x' i = fee i y by simp [fee', hi, x']]
        congr 2
        refine prod_congr rfl fun l hl => ?_
        simp [fee', x', (mem_erase.mp hl).1]
  have H := main univ (fun _ => Classical.ofNonempty)
  rw [sum_eq_single j] at H
  · simpa [probe, δ, fee'] using H
  · intro k _ hk
    obtain ⟨i, hi⟩ : ∃ i, j i ≠ k i := not_forall.mp (fun h => hk (funext h).symm)
    rw [prod_eq_zero (mem_univ i) (by simp [probe, δ, hi]), mul_zero]
  · simp

theorem tensorBound (v : ℂ → ℝ)
    (f : ∀ i, J i → X i → ℂ) (W : ∀ i, X i → ℝ) (U : ι → ℝ)
    (hW : ∀ i x, 0 < W i x) (hU : ∀ i, 0 ≤ U i)
    (h : ∀ i (c : J i → ℂ) (B : ℝ), 0 ≤ B →
      (∀ x, v (∑ j, c j * f i j x) * W i x ≤ B) →
        ∀ j, v (c j) ≤ U i * B)
    (c : (∀ i, J i) → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hc : ∀ x : ∀ i, X i, v (∑ j, c j * ∏ i, f i (j i) (x i)) * ∏ i, W i (x i) ≤ B)
    (j : ∀ i, J i) :
    v (c j) ≤ (∏ i, U i) * B := by
  refine tensorFeeBound v f (fun i x => (W i x)⁻¹) U
    (fun i x => inv_nonneg.mpr (hW i x).le) hU (fun i d r hr hb => h i d r hr ?_) c B hB ?_ j
  · intro x
    rw [mul_comm]
    exact (le_inv_mul_iff₀ (hW i x)).mp (hb x)
  · intro x
    rw [prod_inv_distrib, le_inv_mul_iff₀ (prod_pos (fun _ _ => hW ..)), mul_comm]
    exact hc x

end OAI.NumberTheory.BSD.C04.First.GeoInj
