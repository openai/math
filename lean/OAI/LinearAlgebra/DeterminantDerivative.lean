module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Jacobi identity for the derivative of a determinant, and Newton
identities for characteristic polynomials
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.LinearAlgebra.DeterminantDerivative

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]



section
variable [Algebra S R] (D : Derivation S R R)

lemma derive_prod {J : Type*} [DecidableEq J] (s : Finset J) (x : J → R) :
    D (∏ i ∈ s, x i) = ∑ j ∈ s, ∏ i ∈ s, if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.sum_insert hi, Finset.prod_insert hi, ite_eq_left rfl, add_comm, Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (ite_eq_right (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi, ite_eq_right (by rintro rfl; contradiction)]

lemma jacobi (A : Matrix I I R) :
    D A.det = (A.adjugate * A.map D).trace := by
  change _ = ∑ i, A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_apply,Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul,derive_prod, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all


lemma jacobi_unit (A B : Matrix I I R) (h : A * B = 1) :
    D A.det = A.det * (B * A.map D).trace := by
  have hb : A.adjugate = A.det • B := by
    rw [← mul_one A.adjugate, ← h, ← mul_assoc, Matrix.adjugate_mul, smul_mul_assoc, one_mul]
  rw [jacobi, hb, smul_mul_assoc, Matrix.trace_smul,smul_eq_mul]
end


open PowerSeries

lemma derivative_charpolyRev (A : Matrix I I R) :
    derivative (R := R) (A.charpolyRev : PowerSeries R) =
      - (A.charpolyRev : PowerSeries R) * mk (fun n => (A^(n+1)).trace) := by
  let B := A.map (C : R →+* PowerSeries R)
  let M := 1 - (X : PowerSeries R) • B
  let L := Matrix.of (fun i j : I => mk (fun n => (A^(n+1)) i j))
  have h : M * L = B := by
    rw [show M = _ from rfl, sub_mul, one_mul, smul_mul_assoc]
    ext i j n
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,map_sub]
    cases n with
    | zero => simp [L,B]
    | succ n =>
      rw [coeff_succ_X_mul,Matrix.mul_apply,map_sum]
      simp [L,B,coeff_C_mul,pow_succ',Matrix.mul_apply]
  have lc : L.trace = mk (fun n => (A^(n+1)).trace) := by
    ext; simp [L,Matrix.trace]
  have d : M.map (derivative (R := R)) = -B := by
    ext i j : 2
    simp [M,B,Matrix.one_apply,apply_ite (derivative (R := R))]
  have det : (A.charpolyRev : PowerSeries R) = M.det := by
    change Polynomial.coeToPowerSeries.ringHom A.charpolyRev = _
    unfold M
    rw [Matrix.charpolyRev, RingHom.map_det,map_sub,map_one]
    congr 2
    ext i j : 2
    simp [B]
    exact mul_comm ..
  rw [det,jacobi,d,← h,mul_neg,← mul_assoc,Matrix.adjugate_mul,
    smul_mul_assoc, one_mul, Matrix.trace_neg, Matrix.trace_smul, lc,neg_mul,smul_eq_mul]


lemma newton (A : Matrix I I R) (n : ℕ) :
    A.charpolyRev.coeff (n+1) * ((n+1 : ℕ) : R) =
      - ∑ ij ∈ Finset.antidiagonal n,
        A.charpolyRev.coeff ij.1 * (A ^ (ij.2+1)).trace := by
  simpa [coeff_derivative,neg_mul,coeff_mul] using
    congrArg (coeff n) (derivative_charpolyRev A)

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma charpoly_eq_of_trace (A : Matrix I I R) (B : Matrix J J R)
    (e : Fintype.card I = Fintype.card J)
    (reg : ∀ n : ℕ, 1 ≤ n → n ≤ Fintype.card I → IsRightRegular (n : R))
    (trace : ∀ n : ℕ, 1 ≤ n → n ≤ Fintype.card I → (A^n).trace = (B^n).trace) :
    A.charpoly = B.charpoly := by
  nontriviality R
  have aux (n : ℕ) (hn : n ≤ Fintype.card I) :
      A.charpolyRev.coeff n = B.charpolyRev.coeff n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly]
        simp [Matrix.charpoly_monic]
      | succ n =>
        apply (reg (n+1) (by omega) hn)
        beta_reduce
        rw [newton,newton]
        refine congrArg Neg.neg (Finset.sum_congr rfl fun ij h => ?_)
        rw [Finset.mem_antidiagonal] at h
        rw [ih ij.1 (by omega) (by omega), trace _ (by omega) (by omega)]

  ext n
  rcases lt_or_ge (Fintype.card I) n with hn|hn
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim]),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim,←e])]
  have h := aux (Fintype.card I - n) (Nat.sub_le ..)
  rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly,
    Polynomial.coeff_reverse, Polynomial.coeff_reverse,
    Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim,←e] at h
  simpa [Nat.sub_sub_self hn] using h

end OAI.LinearAlgebra.DeterminantDerivative
