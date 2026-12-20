module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Ghost
import Mathlib.Algebra.Polynomial.Div

/-! # Leading terms -/

@[expose] public section
noncomputable section
open Polynomial

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
variable {K E : Type*} [Field K] [Field E]
variable (L : PolyFrac K)

lemma den_ne_zero : L.den ≠ 0 := by
  intro h; simpa [h] using L.den0

lemma num_ne_zero : L.num ≠ 0 := (L⁻¹).den_ne_zero

lemma exists_lead : ∃ r a, L.IsLead r a := by
  have aux (P : K[X]) (h : P ≠ 0) :
      ∃ m : ℕ, ∃ Q, P = (1-X)^m * Q ∧ Q.eval 1 ≠ 0 := by
    obtain ⟨Q,e,hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h 1
    rw [dvd_iff_isRoot] at hQ
    rw [map_one, ← neg_sub (1 : K[X]) X, ← mul_neg_one, mul_pow, mul_assoc] at e
    refine ⟨_,_,e,?_⟩
    rw [eval_mul,eval_pow,eval_neg,eval_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hQ
  obtain ⟨m,P,e,h⟩ := aux _ L.num_ne_zero
  obtain ⟨n,Q,f,k⟩ := aux _ L.den_ne_zero
  exact ⟨_,_,m,n,P,Q,e,f,h,k,rfl,rfl⟩

variable {L} {M : PolyFrac K} {r s : ℤ} {a b : K}

lemma IsLead.ne (h : L.IsLead r a) : a ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,h,k,_,rfl⟩ := h
  exact div_ne_zero h k

lemma IsLead.map (h : L.IsLead r a) (i : K →+* E) : (L.map i).IsLead r (i a) := by
  obtain ⟨m,n,P,Q,e,f,h,k,rfl,rfl⟩ := h
  refine ⟨m,n,P.map i,Q.map i, by simp [e], by simp [f], ?_, ?_, rfl, ?_⟩
  · rw [← map_one i, eval_map_apply]; exact (map_ne_zero i).mpr h
  · rw [← map_one i, eval_map_apply]; exact (map_ne_zero i).mpr k
  · rw [map_div₀, ← map_one i, eval_map_apply, eval_map_apply]

lemma IsLead.mul (h : L.IsLead r a) (h' : M.IsLead s b) :
    (L * M).IsLead (r+s) (a*b) := by
  obtain ⟨m,n,P,Q,e,f,h,k,rfl,rfl⟩ := h
  obtain ⟨m',n',P',Q',e',f',h',k',rfl,rfl⟩ := h'
  refine ⟨m+m',n+n',P*P',Q*Q', ?_, ?_, ?_, ?_, by omega, ?_⟩
  · rw [num_mul,e,e',pow_add,mul_mul_mul_comm]
  · rw [den_mul,f,f',pow_add,mul_mul_mul_comm]
  · rw [eval_mul]; exact mul_ne_zero h h'
  · rw [eval_mul]; exact mul_ne_zero k k'
  · rw [eval_mul,eval_mul,div_mul_div_comm]


lemma IsLead.inv (h : L.IsLead r a) : (L⁻¹).IsLead (-r) a⁻¹ := by
  obtain ⟨m,n,P,Q,e,f,h,k,rfl,rfl⟩ := h
  exact ⟨n,m,Q,P,f,e,k,h,neg_sub ..,inv_div ..⟩

private lemma le_aux {m n : ℕ} {P Q : K[X]} (h : P.eval 1 ≠ 0)
    (e : (1-X)^m * P = (1-X)^n * Q) : n ≤ m := by
  have k : (1-X : K[X]) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr (by simpa using X_sub_C_ne_zero (1:K))
  by_contra! hmn
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hmn
  rw [add_assoc,pow_add,mul_assoc] at e
  apply h
  rw [mul_left_cancel₀ (pow_ne_zero _ k) e]
  simp

lemma IsLead.of_num_eq_den (h : L.IsLead r a) (e : L.num = L.den) : r=0 ∧ a=1 := by
  obtain ⟨m,n,P,Q,l,t,g,h,rfl,rfl⟩ := h
  rw [l,t] at e
  obtain rfl := le_antisymm (le_aux g e) (le_aux h e.symm)
  have k : (1-X : K[X]) ≠ 0 := by
    rw [← neg_sub]; exact neg_ne_zero.mpr (by simpa using X_sub_C_ne_zero (1:K))
  rw [mul_left_cancel₀ (pow_ne_zero _ k) e]
  exact ⟨sub_self _, div_self h⟩


lemma IsLead.unique_cross (h : L.IsLead r a) (k : M.IsLead s b) (e : L.Cross M) :
    r=s ∧ a=b := by
  have hd := (h.mul k.inv).of_num_eq_den
    (show L.num * M.den = L.den * M.num by rw [e,mul_comm])
  exact ⟨by omega, (div_eq_one_iff_eq k.ne).mp (by rw [div_eq_mul_inv,hd.2])⟩

lemma IsLead.unique (h : L.IsLead r a) (k : L.IsLead s b) : r=s ∧ a=b :=
  h.unique_cross k rfl

lemma IsLead.congr (h : L.IsLead r a) (e : L.Cross M) : M.IsLead r a := by
  obtain ⟨_,_,k⟩ := M.exists_lead
  obtain ⟨rfl,rfl⟩ := h.unique_cross k e
  exact k

lemma Cross.eval_eq (h : L.Cross M) (x : K)
    (hl : L.den.eval x ≠ 0) (hm : M.den.eval x ≠ 0) :
    L.eval x = M.eval x :=
  (div_eq_div_iff hl hm).mpr (by rw [← eval_mul,h,eval_mul])

lemma eval_map_apply (F : PolyFrac K) (i : K →+* E) (x : K) :
    (F.map i).eval (i x) = i (F.eval x) := by
  simp [eval, Polynomial.eval_map_apply]

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
