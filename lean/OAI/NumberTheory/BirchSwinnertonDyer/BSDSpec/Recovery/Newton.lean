module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.Total
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Newton transforms

For a polynomial with constant coefficient 1, computing coefficients
from traces and vice versa. FP via lower triangular solves.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

open FP Polynomial

@[simp] theorem coeff_toC (P : ℤ[X]) (j : ℕ) :
    (toC P).coeff j = P.coeff j := coeff_map (Int.castRingHom ℂ) _

@[simp] theorem natDegree_toC (P : ℤ[X]) :
    (toC P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective) P

variable {P : ℤ[X]} (hP : P.coeff 0 = 1)
section
include hP

theorem trailing_toC : (toC P).natTrailingDegree = 0 :=
  natTrailingDegree_eq_zero.mpr (.inr (by simp [hP]))

theorem card_eigen : (eigen P).card = P.natDegree := by
  rw [eigen, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    reverse_natDegree, trailing_toC hP, Nat.sub_zero, natDegree_toC]

theorem powers_zero : powers P 0 = P.natDegree := by
  simp [powers, card_eigen hP]

theorem reverse_toC_monic : (toC P).reverse.Monic := by
  rw [Monic, reverse_leadingCoeff, trailingCoeff, trailing_toC hP]
  simp [hP]

theorem toC_eq_prod :
    toC P = ((eigen P).map (fun z => (1 : ℂ[X]) - C z * X)).prod := by
  have h := (IsAlgClosed.splits _).eq_prod_roots_of_monic (reverse_toC_monic hP)
  have hr : (toC P).reverse.reverse = toC P := by
    rw [reverse, reverse_natDegree, trailing_toC hP, Nat.sub_zero, reverse, reflect_reflect]
  rw [← hr, h, eigen]
  induction (toC P).reverse.roots using Multiset.induction with
  | empty => simpa using (reverse_C (1 : ℂ))
  | cons z s ih =>
    have hl : (X - C z).reverse = 1 - C z * X := by
      rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]
    simp only [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, hl, ih]

end

open scoped PowerSeries

private theorem moment_letter (z : ℂ) :
    (((1 : ℂ[X]) - C z * X : ℂ[X]) : ℂ⟦X⟧) *
      PowerSeries.mk (fun i => if i = 0 then 0 else z^i) +
      ((derivative (1 - C z * X) * X : ℂ[X]) : ℂ⟦X⟧) = 0 := by
  simp only [map_sub, derivative_one, derivative_C_mul_X, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
    sub_mul, one_mul, mul_assoc, zero_sub, Polynomial.coe_neg]
  ext i
  match i with
  | 0 => simp
  | 1 => simp
  | i+2 => simp [pow_succ]; ring

include hP in
private theorem moment_identity :
    (toC P : ℂ⟦X⟧) * PowerSeries.mk (fun i => if i = 0 then 0 else powers P i) +
      ((derivative (toC P) * X : ℂ[X]) : ℂ⟦X⟧) = 0 := by
  rw [toC_eq_prod hP]
  unfold powers
  induction eigen P using Multiset.induction with
  | empty => ext; simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    let M := PowerSeries.mk (fun i => if i = 0 then 0 else z^i)
    let N := PowerSeries.mk (fun i => if i = 0 then 0 else (s.map (·^i)).sum)
    have hm : PowerSeries.mk (fun i => if i = 0 then 0 else z^i + (s.map (·^i)).sum) = M + N := by
      ext i; simp [M,N]; split <;> simp
    rw [hm, derivative_mul]
    have hz := moment_letter z
    let L := 1 - C z * X
    let S := (s.map fun z => 1 - C z * X).prod
    simp only [Polynomial.coe_mul, Polynomial.coe_add] at ih hz ⊢
    linear_combination (L : ℂ⟦X⟧) * ih + (S : ℂ⟦X⟧) * hz

include hP in
theorem newton (j : ℕ) :
    (∑ i ∈ Finset.range (j+1),
      (P.coeff i : ℂ) * (if j - i = 0 then 0 else powers P (j - i))) +
      (P.coeff j : ℂ) * (j : ℂ) = 0 := by
  have h := congrArg (PowerSeries.coeff j) (moment_identity hP)
  rw [map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have hd : (derivative (toC P) * X).coeff j = (P.coeff j : ℂ) * j := by
    cases j <;> simp [coeff_derivative]
  simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mk, hd, coeff_toC, map_zero] using h

include hP in
theorem newton' (j : ℕ) :
    (∑ i ∈ Finset.range (j+1),
      (P.coeff (j-i) : ℂ) * (if i = 0 then 0 else powers P i)) +
      (P.coeff j : ℂ) * (j : ℂ) = 0 := by
  rw [← Finset.sum_range_reflect]
  refine Eq.trans ?_ (newton hP j)
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.add_sub_cancel, show j - (j-i) = i by omega]

namespace Newton

variable {K : Type} [CommRing K]

def lower (a : ℕ → ℕ → K) (j i : ℕ) : K := if i ≤ j then a j i else 0

private theorem solve (d : ℕ) (a : ℕ → ℕ → K) (ι : K →+* ℂ)
    (x : ℕ → ℂ) (ha : ∀ i ≤ d, IsUnit (a i i))
    (hx : ∀ j ≤ d, ∑ i ∈ Finset.range (j+1), ι (a j i) * x i =
      if j = 0 then 1 else 0)
    (i : ℕ) (hi : i ≤ d) :
    ι (invN (d+1) (lower a) i 0) = x i := by
  let A := matN (d+1) (lower a)
  have hu : IsUnit A.det := by
    rw [_root_.Matrix.det_of_isLowerTriangular]
    · apply Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      intro k _
      simpa [A, lower] using ha k (Nat.le_of_lt_succ k.isLt)
    · intro r c h
      have : r.val < c.val := h
      simp [A, lower, this.not_ge]
  have hm : ι.mapMatrix A⁻¹ * ι.mapMatrix A = 1 := by
    rw [← map_mul, Matrix.nonsing_inv_mul A hu, map_one]
  let X : Fin (d+1) → ℂ := fun j => x j
  have he : (ι.mapMatrix A).mulVec X = Pi.single 0 1 := by
    ext j
    change (∑ i : Fin (d+1), ι (lower a j i) * x i) = _
    rw [Fin.sum_univ_eq_sum_range (fun i => ι (lower a j i) * x i)]
    have hr : (Finset.range (d+1)).filter (· ≤ j.val) = Finset.range (j.val+1) := by
      ext; simp; omega
    simp only [lower, apply_ite ι, map_zero, ite_mul, zero_mul, ← Finset.sum_filter]
    rw [hr, hx _ (Nat.le_of_lt_succ j.isLt)]
    simp [Pi.single_apply]
  have h := congrArg (ι.mapMatrix A⁻¹).mulVec he
  rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec] at h
  have hi' := Nat.lt_succ_of_le hi
  simpa [invN, entryN, hi', X, A] using (congrFun h ⟨i,hi'⟩).symm

def traceRow (c : ℕ → ℤ) (j i : ℕ) : ℤ :=
  if i = 0 then (if j = 0 then 1 else c j * j) else c (j-i)

def calcTrace (c : ℕ → ℤ) (j : ℕ) : ℤ :=
  invN (j+1) (lower (traceRow c)) j 0

include hP in
theorem calcTrace_eq (k : ℕ) (hk : k ≠ 0) :
    (calcTrace P.coeff k : ℂ) = powers P k := by
  suffices (calcTrace P.coeff k : ℂ) = if k = 0 then 1 else powers P k by simpa [hk]
  apply solve k (traceRow P.coeff) (Int.castRingHom ℂ)
    (fun i => if i = 0 then 1 else powers P i) _ _ k le_rfl
  · intro i _
    by_cases hi : i = 0 <;> simp [traceRow, hP, hi]
  · intro j _
    by_cases hj : j = 0
    · subst j
      simp [traceRow]
    rw [_root_.ite_eq_right hj]
    refine Eq.trans ?_ (newton' hP j)
    rw [show (P.coeff j : ℂ) * j = ∑ i ∈ Finset.range (j+1),
      if i = 0 then (P.coeff j : ℂ) * j else 0 by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i = 0 <;> simp [traceRow, hi, hj]

def coeffRow (t : ℕ → ℤ) (j i : ℕ) : ℚ :=
  if i = j then (if j = 0 then 1 else j) else t (j-i)

def calcCoeff (t : ℕ → ℤ) (j : ℕ) : ℤ :=
  ⌊invN (j+1) (lower (coeffRow t)) j 0⌋

include hP in
theorem calcCoeff_eq (t : ℕ → ℤ) (k : ℕ)
    (ht : ∀ i, 1 ≤ i → i ≤ k → (t i : ℂ) = powers P i) :
    calcCoeff t k = P.coeff k := by
  suffices ((invN (k+1) (lower (coeffRow t)) k 0 : ℚ) : ℂ) = P.coeff k by
    have : invN (k+1) (lower (coeffRow t)) k 0 = (P.coeff k : ℚ) := by exact_mod_cast this
    rw [calcCoeff, this, Int.floor_intCast]
  apply solve k (coeffRow t) (Rat.castHom ℂ) (fun i => P.coeff i) _ _ k le_rfl
  · intro i _
    by_cases hi : i = 0 <;> simp [coeffRow, hi]
  · intro j hj
    by_cases hj' : j = 0
    · subst j
      simp [coeffRow, hP]
    rw [_root_.ite_eq_right hj']
    refine Eq.trans ?_ (newton hP j)
    rw [show (P.coeff j : ℂ) * j = ∑ i ∈ Finset.range (j+1),
      if i = j then (P.coeff j : ℂ) * j else 0 by simp, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hij : i = j
    · subst i; simp [coeffRow, hj', mul_comm]
    · simp [coeffRow, hij, show j - i ≠ 0 by omega, ht (j-i) (by omega) (by omega), mul_comm]

variable {α : Type} [Code α] {c : α → ℕ → ℤ} {j : α → ℕ}

@[fun_prop] theorem f_trace (hc : F (fun x : α × ℕ => c x.1 x.2)) (hj : F j) :
    F (fun x => calcTrace (c x) (j x)) := by
  unfold calcTrace lower traceRow
  fun_prop

@[fun_prop] theorem f_coeff (hc : F (fun x : α × ℕ => c x.1 x.2)) (hj : F j) :
    F (fun x => calcCoeff (c x) (j x)) := by
  unfold calcCoeff lower coeffRow
  fun_prop

end Newton

/-- Compute traces from the list of coefficients (through degree). -/
def toTrace (cs : List ℤ) (j : ℕ) : ℤ :=
  if j = 0 then ((cs.length - 1 : ℕ) : ℤ)
  else Newton.calcTrace (fun i => cs[i]?.getD 0) j

theorem row_get (P : ℤ[X]) (i : ℕ) :
    ((List.range (P.natDegree+1)).map P.coeff)[i]?.getD 0 = P.coeff i := by
  by_cases hi : i < P.natDegree+1
  · simp [hi]
  · have ho : P.natDegree < i := by omega
    simp [hi, coeff_eq_zero_of_natDegree_lt ho]

include hP in
theorem toTrace_eq (j : ℕ) :
    (toTrace ((List.range (P.natDegree+1)).map P.coeff) j : ℂ) = powers P j := by
  by_cases hj : j = 0
  · simp [toTrace, hj, powers_zero hP]
  · rw [toTrace, _root_.ite_eq_right hj, funext (row_get P), Newton.calcTrace_eq hP j hj]

/-- Compute the list of coefficients through degree, given a degree upper
bound and the corresponding number of traces. Correct regardless of the
value of t at zero. -/
def ofTrace (d : ℕ) (t : ℕ → ℤ) : List ℤ :=
  let c := Newton.calcCoeff t
  let k := Nat.findGreatest (fun i => c i ≠ 0) d
  (List.range (k+1)).map c

include hP in
theorem ofTrace_eq (d : ℕ) (t : ℕ → ℤ) (hd : P.natDegree ≤ d)
    (ht : ∀ i, 1 ≤ i → i ≤ d → (t i : ℂ) = powers P i) :
    ofTrace d t = (List.range (P.natDegree+1)).map P.coeff := by
  have hc (i) (hi : i ≤ d) : Newton.calcCoeff t i = P.coeff i :=
    Newton.calcCoeff_eq hP t i fun _ hj hj' => ht _ hj (hj'.trans hi)
  have hk : Nat.findGreatest (fun i => Newton.calcCoeff t i ≠ 0) d = P.natDegree := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hd, ?_, ?_⟩
    · intro _
      rw [hc _ hd, coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro h
      simp [h] at hP
    · intro i hi hid
      simp [hc i hid, coeff_eq_zero_of_natDegree_lt hi]
  simp only [ofTrace, hk]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact hc i (by omega)

theorem poly_eq_of_row_eq {U V : ℤ[X]}
    (h : (List.range (U.natDegree+1)).map U.coeff = (List.range (V.natDegree+1)).map V.coeff) :
    U = V := by
  ext i
  rw [← row_get U, ← row_get V, h]

variable {α : Type} [Code α] {n : α → ℕ}

@[fun_prop] theorem f_toTrace {cs : α → List ℤ} (hc : F cs) (hn : F n) :
    F (fun x => toTrace (cs x) (n x)) := by
  unfold toTrace
  fun_prop

@[fun_prop] theorem f_ofTrace {t : α → ℕ → ℤ}
    (hn : F n) (ht : F (fun x : α × ℕ => t x.1 x.2)) :
    F (fun x => ofTrace (n x) (t x)) := by
  simp only [ofTrace]
  fun_prop

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
