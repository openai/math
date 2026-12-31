module

import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Reverse

/-!
# Two polynomial charts for an integral change of projective coordinate
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Polynomial

variable {R : Type} [CommRing R]

structure Leaf (R : Type) [CommRing R] where
  p : R[X]
  q : R[X]
  p0 : p.eval 0 = 1
  q0 : q.eval 0 = 0
  monic : q.Monic
  degree : p.natDegree < q.natDegree
  prime : ∀ {K : Type} [Field K] (f : R →+* K) (x : K),
    q.eval₂ f x = 0 → p.eval₂ f x ≠ 0

namespace Leaf

def Reverses (a b : Leaf R) (N : ℕ) : Prop :=
  ∀ {K : Type} [Field K] (f : R →+* K) (x y : K), x*y=1 →
    a.q.eval₂ f x = b.p.eval₂ f y * x^N

def Pair (a b : Leaf R) : Prop :=
  ∃ N, a.Reverses b N ∧ b.Reverses a N

lemma Pair.symm {a b : Leaf R} (h : a.Pair b) : b.Pair a :=
  let ⟨n,h,k⟩ := h; ⟨n,k,h⟩

/-- The degree-N reciprocal has good degree and exchanges values. -/
private lemma mirror [Nontrivial R] (s : R[X]) (s0 : s.eval 0 = 1)
    (N) (d : s.natDegree < N) :
    ∃ v : R[X], v.eval 0 = 0 ∧ v.Monic ∧ v.natDegree = N ∧
      ∀ {K : Type} [Field K] (f : R →+* K) (x y : K), x*y=1 →
        v.eval₂ f x = s.eval₂ f y * x^N := by
  have c : (reflect N s).coeff N = 1 := by
    simpa [coeff_reflect, coeff_zero_eq_eval_zero] using s0
  have e : (reflect N s).natDegree = N :=
    le_antisymm (natDegree_reflect_le.trans (max_le le_rfl d.le))
      (le_natDegree_of_ne_zero (by rw [c];exact one_ne_zero))
  refine ⟨_, ?_, ?_,e,?_⟩
  · rw [← coeff_zero_eq_eval_zero,coeff_reflect]
    simpa using coeff_eq_zero_of_natDegree_lt d
  · exact show (reflect N s).leadingCoeff = 1 from by rw [leadingCoeff,e,c]
  · intro K _ f x y h
    let := invertibleOfNonzero (left_ne_zero_of_mul_eq_one h)
    have l := eval₂_reflect_mul_pow f x N (reflect N s) e.le
    rwa [reflect_reflect,invOf_eq_inv,inv_eq_of_mul_eq_one_right h,eq_comm] at l

/-- Given a finite-locus-avoidance condition on each chart, finds a change
of coordinates whose denominators are multiples of the avoidance polynomials. -/
lemma find_pair [Nontrivial R] (P Q : R[X] → Prop)
    (left : ∀ v : R[X], v.Monic → ∃ g : R[X], P (1 - v*g))
    (right : ∀ v : R[X], v.Monic → ∃ g : R[X], Q (1 - v*g)) :
    ∃ a b : Leaf R, a.Pair b ∧ P a.p ∧ ∃ s, Q s ∧ s ∣ b.p := by
  obtain ⟨h,hh⟩ := right X monic_X
  let s := 1 - X*h
  have s0 : s.eval 0 = 1 := by simp [s]
  let m := s.natDegree + 1
  obtain ⟨v,v0,mv,dv,r⟩ := mirror s s0 m (Nat.lt_succ_self _)
  obtain ⟨g,hg⟩ := left v mv
  let p := 1 - v*g
  have p0 : p.eval 0 = 1 := by simp [p,v0]
  let d := p.natDegree + 1
  let N := d*m
  have l : p.natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨w,w0,mw,dw,t⟩ := mirror p p0 N l
  have d0 : d ≠ 0 := Nat.succ_ne_zero _
  have q0 : (v^d).eval 0 = 0 := by rw [eval_pow,v0,zero_pow d0]
  have l1 : p.natDegree < (v^d).natDegree := by rwa [mv.natDegree_pow,dv]
  have l2 : (s^d).natDegree < w.natDegree := by
    rw [dw]
    exact natDegree_pow_le.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_self _) (Nat.succ_pos _))
  let a : Leaf R := ⟨p,v^d,p0,q0,mv.pow d,l1,by
    intro K _ f x hx
    rw [eval₂_pow] at hx
    simp [p,eval₂_sub,eval₂_mul,eq_zero_of_pow_eq_zero hx]⟩
  let b : Leaf R := ⟨s^d,w, by rw [eval_pow,s0,one_pow],w0,mw,l2,by
    intro K _ f x hx ex
    rw [eval₂_pow] at ex
    have z := eq_zero_of_pow_eq_zero ex
    have nx : x ≠ 0 := by
      intro e
      rw [e, ← map_zero f,eval₂_at_apply,s0,map_one,map_zero] at z
      exact one_ne_zero z
    rw [t _ _ _ (mul_inv_cancel₀ nx)] at hx
    have y := r f _ _ (inv_mul_cancel₀ nx)
    rw [z,zero_mul] at y
    exact (mul_ne_zero (by simp [p,eval₂_sub,eval₂_mul,y]) (pow_ne_zero _ nx)) hx⟩
  refine ⟨a,b,⟨N,?_,t⟩,hg,s,hh,dvd_pow_self s d0⟩
  intro K _ f x y hxy
  change (v^d).eval₂ f x = (s^d).eval₂ f y * x^(d*m)
  rw [eval₂_pow,r _ _ _ hxy,eval₂_pow,mul_pow,← pow_mul,Nat.mul_comm]

end Leaf
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
