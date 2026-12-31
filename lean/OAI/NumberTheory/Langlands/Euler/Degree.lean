module

public import OAI.NumberTheory.Langlands.Euler.Core

/-!
# Degree bounds under substitution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Euler

open MvPolynomial

variable {k σ τ : Type*} [CommSemiring k]

section General
variable (δ : MvPolynomial σ k → ℕ)
  (hC : ∀ c, δ (C c) = 0)
  (hadd : ∀ p q, δ (p + q) ≤ max (δ p) (δ q))
  (hmul : ∀ p q, δ (p * q) ≤ δ p + δ q)

include hC hadd hmul

/-- Abstract filtered degree estimate. -/
lemma filtration_le (p : MvPolynomial σ k) {n : ℕ}
    (h : ∀ m ∈ p.support, (m.sum fun i r => r * δ (X i)) ≤ n) :
    δ p ≤ n := by
  rw [p.as_sum]
  refine Finset.sum_induction _ (δ · ≤ n)
    (fun a b ha hb => (hadd a b).trans (max_le ha hb))
    (by rw [← C_0, hC]; exact Nat.zero_le _) ?_
  intro m hm
  rw [monomial_eq]
  apply (hmul _ _).trans
  rw [hC, zero_add]
  have h1 : δ 1 ≤ 0 := (hC 1).le
  apply (Finset.apply_prod_le_sum_apply _ δ h1 hmul).trans
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h m hm)
  change δ (X i ^ m i) ≤ m i * δ (X i)
  induction m i with
  | zero => simpa using h1
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (hmul _ _).trans (Nat.add_le_add_right ih _)

lemma filtration_le_totalDegree (hX : ∀ i, δ (X i) ≤ 1) (p : MvPolynomial σ k) :
    δ p ≤ p.totalDegree := by
  apply filtration_le δ hC hadd hmul p
  intro m hm
  refine le_trans ?_ (le_totalDegree hm)
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (Nat.zero_le _) (hX i)

lemma filtration_le_degreeOf (i : σ)
    (hXi : δ (X i) ≤ 1) (hX : ∀ j ≠ i, δ (X j) = 0) (p : MvPolynomial σ k) :
    δ p ≤ p.degreeOf i := by
  apply filtration_le δ hC hadd hmul p
  intro m hm
  rw [Finsupp.sum_eq_single i]
  · exact (mul_le_of_le_one_right (Nat.zero_le _) hXi).trans (degreeOf_le_iff.mp le_rfl m hm)
  · intro j _ h
    rw [hX j h, mul_zero]
  · simp

end General

lemma natDegree_line_X (x v : σ → k) (i : σ) :
    (line x v (X i)).natDegree ≤ 1 := by
  rw [line_X]
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans ?_))
  rw [Polynomial.natDegree_C, zero_add]
  exact Polynomial.natDegree_X_le

lemma natDegree_line_le (x v : σ → k) (p : MvPolynomial σ k) :
    (line x v p).natDegree ≤ p.totalDegree :=
  filtration_le_totalDegree (fun p => (line x v p).natDegree)
    (by simp)
    (fun _ _ => by rw [map_add]; apply Polynomial.natDegree_add_le)
    (fun _ _ => by rw [map_mul]; apply Polynomial.natDegree_mul_le)
    (natDegree_line_X x v) p

lemma natDegree_line_axis_le (x : σ → k) (i : σ) (p : MvPolynomial σ k) :
    (line x (axis i) p).natDegree ≤ p.degreeOf i := by
  classical
  refine filtration_le_degreeOf (fun p => (line x (axis i) p).natDegree)
    (by simp)
    (fun _ _ => by rw [map_add]; apply Polynomial.natDegree_add_le)
    (fun _ _ => by rw [map_mul]; apply Polynomial.natDegree_mul_le)
    i (natDegree_line_X ..) ?_ p
  introv h
  simp [axis_eq_single, h]

lemma totalDegree_algHom_le (f : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (h : ∀ i, (f (X i)).totalDegree ≤ 1) (p : MvPolynomial σ k) :
    (f p).totalDegree ≤ p.totalDegree :=
  filtration_le_totalDegree (fun p => (f p).totalDegree)
    (fun c => by rw [show f (C c) = C c from f.commutes c, totalDegree_C])
    (fun _ _ => by rw [map_add]; apply totalDegree_add)
    (fun _ _ => by rw [map_mul]; apply totalDegree_mul)
    h p

section Nontrivial
variable [Nontrivial k]

lemma totalDegree_dir_le [Finite σ] (v : σ → k) :
    (dir v).totalDegree ≤ 1 := by
  let := Fintype.ofFinite σ
  rw [dir_apply]
  exact totalDegree_finsetSum_le fun i _ =>
    (totalDegree_smul_le _ _).trans_eq (totalDegree_X i)

lemma totalDegree_pull_le [Finite σ] (x : τ → k) (L : (σ → k) →ₗ[k] (τ → k))
    (p : MvPolynomial τ k) : (pull x L p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_algHom_le _ (fun i => ?_) p
  rw [pull_X]
  exact (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_dir_le _))

lemma totalDegree_pushDir_le [Finite τ] (L : (σ → k) →ₗ[k] (τ → k))
    (p : MvPolynomial σ k) : (pushDir L p).totalDegree ≤ p.totalDegree :=
  totalDegree_algHom_le _ (fun i => by rw [pushDir_X]; apply totalDegree_dir_le) p

lemma totalDegree_shiftBy_le (x : σ → k) (p : MvPolynomial σ k) :
    (shiftBy x p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_algHom_le _ (fun i => ?_) p
  rw [shiftBy_X]
  exact (totalDegree_add _ _).trans (by simp [totalDegree_X])

lemma degreeOf_shiftBy_le (i : σ) (x : σ → k) (p : MvPolynomial σ k) :
    degreeOf i (shiftBy x p) ≤ degreeOf i p := by
  classical
  refine filtration_le_degreeOf (fun p => degreeOf i (shiftBy x p))
    (by simp)
    (fun _ _ => by rw [map_add]; apply degreeOf_add_le)
    (fun _ _ => by rw [map_mul]; apply degreeOf_mul_le)
    i ?_ ?_ p
  · rw [shiftBy_X]
    exact (degreeOf_add_le _ _ _).trans (by simp)
  · intro j h
    rw [shiftBy_X]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [degreeOf_X, h.symm]))

end Nontrivial

lemma support_pderiv {p : MvPolynomial σ k} {i : σ} {m : σ →₀ ℕ}
    (h : m ∈ (pderiv i p).support) : m + Finsupp.single i 1 ∈ p.support := by
  rw [mem_support_iff, coeff_pderiv] at h
  exact mem_support_iff.mpr (left_ne_zero_of_mul h)

lemma totalDegree_pderiv_le (p : MvPolynomial σ k) (i : σ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  refine Finset.sup_le fun m h => Nat.le_sub_one_of_lt ?_
  have H := le_totalDegree (support_pderiv h)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at H
  exact H

lemma degreeOf_pderiv_le (p : MvPolynomial σ k) (i j : σ) :
    degreeOf j (pderiv i p) ≤ degreeOf j p := by
  apply degreeOf_le_iff.mpr
  intro m h
  exact (Nat.le_add_right _ _).trans (degreeOf_le_iff.mp le_rfl _ (support_pderiv h))

lemma totalDegree_diff_le (A p : MvPolynomial σ k) :
    (diff A p).totalDegree ≤ p.totalDegree := by
  induction A using MvPolynomial.induction_on with
  | C c => rw [diff_C]; apply totalDegree_smul_le
  | add A B hA hB =>
    rw [map_add, LinearMap.add_apply]
    exact (totalDegree_add _ _).trans (max_le hA hB)
  | mul_X A i h =>
    rw [mul_comm, diff_mul, diff_X]
    exact (totalDegree_pderiv_le _ _).trans ((Nat.sub_le _ _).trans h)

lemma degreeOf_smul_le (i : σ) (c : k) (p : MvPolynomial σ k) :
    degreeOf i (c • p) ≤ degreeOf i p := by
  rw [← C_mul']
  exact (degreeOf_mul_le _ _ _).trans (by simp)

lemma degreeOf_diff_le (i : σ) (A p : MvPolynomial σ k) :
    degreeOf i (diff A p) ≤ degreeOf i p := by
  induction A using MvPolynomial.induction_on with
  | C c => rw [diff_C]; apply degreeOf_smul_le
  | add A B hA hB =>
    rw [map_add, LinearMap.add_apply]
    exact (degreeOf_add_le _ _ _).trans (max_le hA hB)
  | mul_X A j h =>
    rw [mul_comm, diff_mul, diff_X]
    exact (degreeOf_pderiv_le _ _ _).trans h

end OAI.NumberTheory.Langlands.Euler
