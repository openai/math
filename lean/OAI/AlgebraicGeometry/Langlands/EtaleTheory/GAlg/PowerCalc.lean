module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg.Expansion
import Mathlib.Algebra.Ring.Parity

/-! # Calculations with divisor powers -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
variable {K : Type} [CommRing K] (A : GAlg K)
variable {i j k n a : ℕ}

lemma comm_even (e : i+j=k) (h : Even (i*j)) (x : A i) (y : A j) :
    A.cup e x y = A.cup (by omega) y x := by
  rw [A.cup_comm, h.neg_one_pow, one_smul]

lemma comm_even_left (e : 2*i+j=k) (x : A (2*i)) (y : A j) :
    A.cup e x y = A.cup (by omega) y x :=
  A.comm_even e ((even_two_mul _).mul_right _) x y

lemma comm_divisor (e : 2+j=k) (x : A 2) (y : A j) :
    A.cup e x y = A.cup (by omega) y x :=
  A.comm_even_left (i := 1) e x y

@[simp] lemma pow_first (x : A 2) : A.pow x 1 = x := A.one_cup rfl x

lemma pow_smul (r : K) (x : A i) (m : ℕ) : A.pow (r • x) m = r^m • A.pow x m := by
  induction m with
  | zero => simp
  | succ _ ih => simp [pow_succ, _root_.pow_succ, ih, smul_smul, mul_comm]

lemma pow_zero_of_pos (hn : 0 < n) : A.pow (0 : A i) n = 0 := by
  cases n with
  | zero => contradiction
  | succ => rw [pow_succ, map_zero]

lemma cup_zero_comm (e : i+j=k) {x : A i} {y : A j} (h : A.cup e x y = 0) :
    A.cup (by omega : j + i = k) y x = 0 := by rw [A.cup_comm, h, smul_zero]

lemma cup_pow_zero {x : A i} {t : A 2} (h : A.cup rfl x t = 0)
    (hn : 0 < n) (e : i+2*n=k) : A.cup e x (A.pow t n) = 0 := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [pow_succ, A.comm_even_left, ← A.cup_assoc rfl (by omega), h]
    simp

lemma pow_cup_zero {x : A i} {t : A 2} (h : A.cup rfl t x = 0)
    (hn : 0 < n) (e : 2*n+i=k) : A.cup e (A.pow t n) x = 0 := by
  cases n with
  | zero => contradiction
  | succ n => rw [pow_succ, cup_assoc _ _ _ rfl, h, map_zero]

lemma cup_mul_pow_zero {x : A i} {t : A 2} (h : A.cup rfl x t = 0)
    (hn : 0 < n) (d : j+2*n=a) (e : i+a=k) (y : A j) :
    A.cup e x (A.cup d y (A.pow t n)) = 0 := by
  rw [A.comm_even d ((even_two_mul _).mul_left _), ← A.cup_assoc rfl (by omega),
    A.cup_pow_zero h hn]
  simp

lemma pow_add {x y : A 2} (h : A.cup rfl x y = 0) (hn : 0 < n) :
    A.pow (x+y) n = A.pow x n + A.pow y n := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [pow_succ, ih hn, pow_succ, pow_succ]
    simp [A.pow_cup_zero h hn, A.pow_cup_zero (A.cup_zero_comm _ h) hn]

lemma pow_succ_of_sub_zero {x y : A 2} (h : A.cup rfl (x-y) y = 0) (n : ℕ) :
    A.pow y (n+1) = A.cup rfl (A.pow x n) y := by
  rw [pow_succ]
  rcases n.eq_zero_or_pos with rfl | hn
  · rfl
  conv_rhs =>
    rw [← sub_add_cancel x y, A.pow_add h hn]
  simp [A.pow_cup_zero h hn]

namespace BasisOver

universe u
variable {A} {B : GAlg K} {f : A.Hom B} {ι : Type u} [Finite ι]
variable {d : ι → ℕ} {v : ∀ i, B (d i)} (h : BasisOver f d v)
variable {C : Type*} [AddCommMonoid C] [Module K C]
variable (g : ∀ s : Slot d n, A s.j →ₗ[K] C)

def desc : B n →ₗ[K] C := by
  classical
  exact (LinearMap.lsum K _ K g).comp h.coord.toLinearMap

lemma desc_apply (x : B n) :
    h.desc g x = ∑ s, g s (h.coord x s) := by
  classical
  simp [desc, LinearMap.lsum_apply]

lemma desc_slot (s : Slot d n) (x : A s.j) :
    h.desc g (B.cup s.eq (f _ x) (v s.i)) = g s x := by
  classical
  rw [← expand_single, desc_apply, coord_expand, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · simp
  · intro t _ ht
    simp [ht]

end BasisOver

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.GAlg
