module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Companion matrices

Companion matrix in row convention (ones on superdiagonal). Its powers
advance the formal column of consecutive powers according to the monic
polynomial recurrence.
-/

set_option autoImplicit false

namespace OAI.LinearAlgebra.Langlands

open Polynomial Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Companion matrix with final row the negatives of `c`. -/
@[expose] public def companion (c : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j =>
    if i.val + 1 = n then -c j
    else if i.val + 1 = j.val then 1 else 0

namespace companion

variable (c : Fin n → R)

public theorem entries (i j : Fin n) :
    companion c i j = 0 ∨ companion c i j = 1 ∨ companion c i j = -c j := by
  simp only [companion, of_apply]
  split_ifs <;> simp

public theorem map {S : Type*} [CommRing S] (f : R →+* S) :
    (companion c).map f = companion (fun i => f (c i)) := by
  ext
  simp only [Matrix.map_apply, companion, of_apply]
  split_ifs <;> simp

private theorem shift {i k : Fin n} (h : i.val + 1 = k.val) (j) :
    companion c i j = if j = k then 1 else 0 := by
  simp only [companion, of_apply, h, ite_eq_right k.isLt.ne, Fin.val_inj]
  simp [eq_comm]

private theorem start [NeZero n] (m : ℕ) (hm : m < n) :
    ∀ j, (companion c ^ m) 0 j = if j = ⟨m, hm⟩ then 1 else 0 := by
  induction m with
  | zero =>
    intro j
    change (companion c ^ 0) 0 j = if j = 0 then 1 else 0
    simp [Matrix.one_apply, eq_comm]
  | succ m ih =>
    intro j
    have hm' := Nat.lt_of_succ_lt hm
    simp only [pow_succ, Matrix.mul_apply, ih hm', ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact shift c rfl j

public theorem start_row [NeZero n] (i j : Fin n) :
    (companion c ^ i.val) 0 j = if j = i then 1 else 0 :=
  start c i i.isLt j

public theorem end_row [NeZero n] (j : Fin n) :
    (companion c ^ n) 0 j = -c j := by
  have hm : n - 1 < n := by have := NeZero.ne n; omega
  have hn : n - 1 + 1 = n := by omega
  have hp : companion c ^ n = companion c ^ (n - 1) * companion c := by
    rw [← pow_succ, hn]
  rw [hp]
  simp [Matrix.mul_apply, start c _ hm]
  simp [companion, hn]

/-- Cayley–Hamilton in power-sum form. -/
public theorem ch_sum (A : Matrix (Fin n) (Fin n) R) :
    (∑ i : Fin n, A.charpoly.coeff i • A ^ i.val) + A ^ n = 0 := by
  nontriviality R
  have hm : A.charpoly.coeff n = 1 := by
    simpa using A.charpoly_monic.coeff_natDegree
  have h := A.aeval_self_charpoly
  rw [aeval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_fin,
    Finset.sum_range_succ, hm, one_smul, ← Fin.sum_univ_eq_sum_range] at h
  exact h

public theorem coeff_charpoly (i : Fin n) :
    (companion c).charpoly.coeff i = c i := by
  let : NeZero n := ⟨by have := i.isLt; omega⟩
  have h := congrArg (fun A => A 0 i) (ch_sum (companion c))
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg, Matrix.sum_apply, start_row, end_row] using h

public theorem det [NeZero n] :
    (companion c).det = (-1) ^ n * c 0 := by
  rw [det_eq_sign_charpoly_coeff, Fintype.card_fin]
  rw [← coeff_charpoly c 0]
  rfl

public theorem coeff_charpoly_top : (companion c).charpoly.coeff n = 1 := by
  nontriviality R
  simpa using (companion c).charpoly_monic.coeff_natDegree

public theorem charpoly_eq {p : R[X]} (hp : p.Monic) (hn : p.natDegree = n)
    (h : ∀ i : Fin n, p.coeff i = c i) :
    (companion c).charpoly = p := by
  nontriviality R
  ext j
  rcases lt_trichotomy j n with hj | hj | hj
  · exact (coeff_charpoly c ⟨j,hj⟩).trans (h _).symm
  · rw [hj, coeff_charpoly_top]
    simpa [hn] using hp.coeff_natDegree.symm
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj),
      coeff_eq_zero_of_natDegree_lt (by simpa [hn] using hj)]

public theorem of_charpoly {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ i : Fin n, A.charpoly.coeff i = c i) :
    (companion c).charpoly = A.charpoly := by
  nontriviality R
  exact charpoly_eq c A.charpoly_monic (by simp) h

private theorem row0_aux (m : ℕ) (c : Fin (m+1) → R) (D)
    (h : companion c * D = 1)
    (hd : ∀ (k : Fin m) (j), D k.succ j = if k.castSucc = j then 1 else 0)
    (j : Fin (m+1)) :
    c 0 * D 0 j = -1 ∨ ∃ k, c 0 * D 0 j = -c k := by
  have he := congrArg (fun A => A (Fin.last m) j) h
  change (companion c * D) (Fin.last m) j = _ at he
  simp only [Matrix.mul_apply, companion, of_apply, Fin.val_last, ite_true, Matrix.one_apply] at he
  rw [Fin.sum_univ_succ] at he
  simp_rw [hd] at he
  induction j using Fin.lastCases with
  | last =>
    left
    simp at he
    exact neg_eq_iff_eq_neg.mp he
  | cast k =>
    right
    refine ⟨k.succ, ?_⟩
    simp at he
    rw [ite_eq_right (by apply Ne.symm; simp), ← sub_eq_add_neg] at he
    exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp he)

public theorem inv_entries [NeZero n] (D)
    (h : companion c * D = 1) (i j) :
    D i j = 0 ∨ D i j = 1 ∨ c 0 * D i j = -1 ∨ ∃ k, c 0 * D i j = -c k := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hd (k : Fin m) (j) : D k.succ j = if k.castSucc = j then 1 else 0 := by
      have he := congrArg (fun A => A k.castSucc j) h
      have hk : k.castSucc.val + 1 = k.succ.val := rfl
      simpa [Matrix.mul_apply, Matrix.one_apply, shift c hk] using he
    induction i using Fin.cases with
    | zero => exact Or.inr (Or.inr (row0_aux _ c D h hd j))
    | succ k =>
      rw [hd]
      split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

private theorem shift_all {B : (Matrix (Fin n) (Fin n) R)ˣ}
    {v : ℤ → Fin n → R}
    (h : ∀ k, B.val *ᵥ v k = v (k+1)) (k : ℤ) :
    (B ^ k).val *ᵥ v 0 = v k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show B ^ ((k : ℤ) + 1) = B * B ^ (k : ℤ) from by rw [add_comm, zpow_add, zpow_one],
      Units.val_mul, ← mulVec_mulVec, ih, h]
  | pred k ih =>
    rw [show B ^ (-(k : ℤ) - 1) = B⁻¹ * B ^ (-(k : ℤ)) from by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one], Units.val_mul, ← mulVec_mulVec, ih]
    have e := h (- (k : ℤ) - 1)
    rw [sub_add_cancel] at e
    rw [← e, mulVec_mulVec, Units.inv_mul, one_mulVec]

private theorem shift_pow {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ j : Fin n, A.charpoly.coeff j = c j) (i : Fin n) :
    ∑ j, companion c i j • A ^ j.val = A ^ (i.val + 1) := by
  by_cases hi : i.val + 1 = n
  · have ha := ch_sum A
    simp_rw [h] at ha
    simp only [companion, of_apply, hi, ite_true, neg_smul, Finset.sum_neg_distrib]
    exact (eq_neg_of_add_eq_zero_right ha).symm
  · let k : Fin n := ⟨_, lt_of_le_of_ne i.isLt hi⟩
    have hk : i.val + 1 = k.val := rfl
    simp [shift c hk, hk]

/-- Powers of the companion advance the list of powers by any signed
offset. No diagonalizability needed. -/
public theorem advance
    (A B : (Matrix (Fin n) (Fin n) R)ˣ)
    (ha : ∀ j : Fin n, A.val.charpoly.coeff j = c j)
    (hb : B.val = companion c)
    (k : ℤ) (i : Fin n) :
    ∑ j : Fin n, (B ^ k).val i j • A.val ^ j.val = (A ^ k).val * A.val ^ i.val := by
  ext a b
  let v := fun (l : ℤ) (j : Fin n) => ((A ^ l).val * A.val ^ j.val) a b
  have hv (l) : B.val *ᵥ v l = v (l+1) := by
    funext j
    rw [hb]
    have ht := congrArg (fun C => ((A ^ l).val * C) a b) (shift_pow c ha j)
    simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] at ht
    unfold v
    rw [zpow_add, zpow_one, Units.val_mul, mul_assoc, ← pow_succ']
    exact ht
  have he := congrFun (shift_all hv k) i
  simpa [mulVec, dotProduct, v, Matrix.sum_apply] using he

end companion

end OAI.LinearAlgebra.Langlands
