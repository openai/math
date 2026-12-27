module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Switch.Solver.Kronecker
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Proof rules for `splash`
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset

namespace BSD.Modular.Switch.Solver

/-- Assignment for circuit expressions. -/
structure Scene where
  K : Type*
  [field : Field K]
  [zero : CharZero K]
  slots : List K

attribute [instance] Scene.field Scene.zero

namespace Scene

def env (s : Scene) (i : ℕ) : s.K := s.slots[i]?.getD 0

def ev (s : Scene) (p : C) : s.K := p.val s.env

def E (s : Scene) (p q : C) : Prop := s.ev p = s.ev q

def Z (s : Scene) (p : C) : Prop := s.ev p = 0

def N (s : Scene) (p : C) : Prop := s.ev p ≠ 0

variable (s : Scene)

lemma reflex (p : C) : s.E p p := rfl

lemma same (p q : C) (h : (p.add q.neg).test = true) : s.E p q := by
  apply eq_of_sub_eq_zero
  rw [sub_eq_add_neg]
  exact ((p.add q.neg).test_sound h s.env)

lemma eNat (n : ℕ) : s.ev (.nat n) = n := rfl
lemma eX (n : ℕ) : s.ev (.x n) = s.env n := rfl
lemma eNeg (p : C) : s.ev p.neg = -s.ev p := rfl
lemma eAdd (p q : C) : s.ev (p.add q) = s.ev p + s.ev q := rfl
lemma eMul (p q : C) : s.ev (p.mul q) = s.ev p * s.ev q := rfl
lemma ePow (p : C) (n : ℕ) : s.ev (p.pow n) = s.ev p ^ n := rfl

lemma zZero : s.Z (.nat 0) := Nat.cast_zero

lemma nPos (n : ℕ) : s.N (.nat (n+1)) :=
  (Nat.cast_ne_zero (R := s.K)).mpr (Nat.succ_ne_zero n)

lemma absurd (p : C) (z : s.Z p) (n : s.N p) : False := n z

lemma split (p : C) (z : s.Z p → False) (n : s.N p → False) : False := n z

lemma non (p : C) (z : s.Z p → False) : s.N p := z

lemma zChange (p q : C) (e : s.E p q) : s.Z p → s.Z q :=
  ((congrArg (· = 0) e)).mp

lemma nChange (p q : C) (e : s.E p q) : s.N p → s.N q :=
  ((congrArg (· ≠ 0) e)).mp

lemma zMul (p q : C) (h : s.Z p) : s.Z (p.mul q) :=
  mul_eq_zero_of_left h (s.ev q)

lemma nNeg (p : C) (h : s.N p) : s.N p.neg :=
  neg_ne_zero.mpr h

lemma nMul (p q : C) (hp : s.N p) (hq : s.N q) : s.N (p.mul q) :=
  mul_ne_zero hp hq

lemma nPow (p : C) (n : ℕ) (hp : s.N p) : s.N (p.pow n) :=
  pow_ne_zero n hp

lemma nLeft (p q : C) (h : s.N (p.mul q)) : s.N p :=
  left_ne_zero_of_mul (a := s.ev p) (b := s.ev q) h

lemma nRight (p q : C) (h : s.N (p.mul q)) : s.N q :=
  right_ne_zero_of_mul (a := s.ev p) (b := s.ev q) h

lemma zCancel (p q : C) (h : s.Z (p.mul q)) (n : s.N q) : s.Z p := by
  rw [Z,eMul,mul_eq_zero] at h
  exact h.resolve_right n

lemma zAdd (p q : C) (hp : s.Z p) (hq : s.Z q) : s.Z (p.add q) := by
  unfold Z at *
  rw [eAdd,hp,hq,add_zero]

lemma nAdd (p q : C) (hp : s.N p) (hq : s.Z q) : s.N (p.add q) := by
  unfold Z at hq
  rwa [N,eAdd,hq,add_zero]

lemma oneMul (p : C) : s.E ((C.nat 1).mul p) p := by
  simp [E,eMul,eNat]

lemma mulOne (p : C) : s.E (p.mul (.nat 1)) p := by
  simp [E,eMul,eNat]

lemma onePow (n : ℕ) : s.E ((C.nat 1).pow n) (.nat 1) := by
  simp [E,ePow,eNat]

/-! ### Reification, clearing denominators -/

def Q (x : s.K) (p d : C) : Prop := s.N d ∧ x * s.ev d = s.ev p

lemma qZero : s.Q 0 (.nat 0) (.nat 1) := by
  simp [Q,N,eNat]

lemma qOne : s.Q 1 (.nat 1) (.nat 1) := by
  simp [Q,N,eNat]

lemma qNat (n : ℕ) : s.Q n (.nat n) (.nat 1) := by
  simp [Q,N,eNat]

lemma qX (n : ℕ) : s.Q (s.env n) (.x n) (.nat 1) := by
  simp [Q,N,eNat,eX]

lemma qDen (x : s.K) (p d : C) (h : s.Q x p d) : s.N d := h.1

lemma qNeg (x : s.K) (p d : C) (h : s.Q x p d) : s.Q (-x) p.neg d :=
  ⟨h.1,by rw [neg_mul,h.2,eNeg]⟩

lemma qAdd (x y : s.K) (p q d : C)
    (h : s.Q x p d) (k : s.Q y q d) :
    s.Q (x+y) (p.add q) d :=
  ⟨h.1,by rw [add_mul,h.2,k.2,eAdd]⟩

lemma qSub (x y : s.K) (p q d : C)
    (h : s.Q x p d) (k : s.Q y q d) :
    s.Q (x-y) (p.add q.neg) d := by
  rw [sub_eq_add_neg]
  exact s.qAdd _ _ _ _ _ h (s.qNeg _ _ _ k)

lemma qMul (x y : s.K) (p d q e f : C)
    (h : s.Q x p d) (k : s.Q y q e)
    (m : s.E (d.mul e) f) :
    s.Q (x*y) (p.mul q) f :=
  ⟨s.nChange _ _ m (s.nMul _ _ h.1 k.1), by
    unfold E at m
    rw [← m,eMul,eMul, ← h.2, ← k.2]
    ac_rfl⟩

lemma qPow (x : s.K) (n : ℕ) (p d f : C)
    (h : s.Q x p d)
    (m : s.E (d.pow n) f) :
    s.Q (x^n) (p.pow n) f :=
  ⟨s.nChange _ _ m (s.nPow _ _ h.1), by
    unfold E at m
    rw [← m,ePow,ePow, ← h.2,mul_pow]⟩

lemma qInv (x : s.K) (p d : C) (h : s.Q x p d) (n : s.N p) : s.Q x⁻¹ d p := by
  have nx : x ≠ 0 := left_ne_zero_of_mul (b := s.ev d) (by rw [h.2]; exact n)
  exact ⟨n,by rw [← h.2,inv_mul_cancel_left₀ nx]⟩

lemma qDiv (x y : s.K) (p d q e f : C)
    (h : s.Q x p d) (k : s.Q y q e)
    (n : s.N q) (m : s.E (d.mul q) f) :
    s.Q (x/y) (p.mul e) f := by
  rw [div_eq_mul_inv]
  exact s.qMul _ _ _ _ _ _ _ h (s.qInv _ _ _ k n) m

lemma qShift (x : s.K) (p d r f : C)
    (h : s.Q x p d) (m : s.E (d.mul r) f) (n : s.N f) :
    s.Q x (p.mul r) f := by
  unfold E at m
  exact ⟨n,by rw [← m,eMul,← mul_assoc,h.2,eMul]⟩

lemma qChangeD (x : s.K) (p d f : C) (h : s.Q x p d) (m : s.E d f) :
    s.Q x p f := by
  unfold E at m
  exact ⟨s.nChange d f m h.1,by rw [← m,h.2]⟩

lemma qCancel (x : s.K) (p d q f r : C)
    (h : s.Q x p d) (ep : s.E p (q.mul r)) (ed : s.E d (f.mul r)) : s.Q x q f := by
  have n := s.nChange _ _ ed h.1
  unfold E at ep ed
  refine ⟨s.nLeft _ _ n, mul_right_cancel₀ (s.nRight _ _ n) ?_⟩
  rw [mul_assoc, ← eMul, ← ed,h.2,ep,eMul]

lemma qEqual (x y : s.K) (p d : C) (h : s.Q (x-y) p d) (e : x = y) : s.Z p := by
  rw [Z,← h.2,e,sub_self,zero_mul]

lemma qUnequal (x y : s.K) (p d : C) (h : s.Q (x-y) p d) (e : x ≠ y) : s.N p := by
  rw [N,← h.2]
  exact mul_ne_zero (sub_ne_zero.mpr e) h.1

/-! ### Using a transcendental slot -/

def Const (k : Subfield s.K) (n : ℕ) : Prop :=
  ∀ i < n, s.env i ∈ k

def Mark (k : Subfield s.K) (n : ℕ) : Prop :=
  s.Const k n ∧ Transcendental k (s.env n)

lemma const0 (k : Subfield s.K) : s.Const k 0 :=
  fun _ h => False.elim (Nat.not_lt_zero _ h)

lemma constStep (k : Subfield s.K) (n : ℕ) (h : s.Const k n) (m : s.env n ∈ k) :
    s.Const k (n+1) := by
  intro i hi
  by_cases e : i = n
  · rwa [e]
  exact h i (by omega)

variable (k : Subfield s.K) (n : ℕ)

lemma mark (h : s.Const k n) (t : Transcendental k (s.env n)) : s.Mark k n := ⟨h,t⟩

lemma markNonzero (m : s.Mark k n) : s.N (.x n) := by
  intro h
  change s.env n = 0 at h
  apply m.2
  rw [h]
  exact isAlgebraic_zero

lemma ev_mem (c : s.Const k n) (p : C) (hp : p.arity ≤ n) :
    s.ev p ∈ k := by
  induction p with
  | nat => rw [eNat]; exact natCast_mem k _
  | x => exact c _ hp
  | neg _ ih => exact k.neg_mem (ih hp)
  | pow _ _ ih => exact k.pow_mem (ih hp) _
  | add p q a b =>
    change max p.arity q.arity ≤ n at hp
    rw [eAdd]
    exact k.add_mem (a (by omega)) (b (by omega))
  | mul p q a b =>
    change max p.arity q.arity ≤ n at hp
    rw [eMul]
    exact k.mul_mem (a (by omega)) (b (by omega))

open Polynomial

def Band (i j : ℕ) (p : C) : Prop :=
  i ≤ j ∧ ∃ f : Polynomial k, aeval (s.env n) f = s.ev p ∧
    ∀ d, f.coeff d ≠ 0 → i ≤ d ∧ d ≤ j

lemma bandOne (i : ℕ) (p : C) (m : s.Mark k n) (h : Nat.ble p.arity n = true) :
    s.Band k n i i (p.mul ((Solver.C.x n).pow i)) := by
  let y : k := ⟨s.ev p, s.ev_mem k n m.1 p (Nat.le_of_ble_eq_true h)⟩
  refine ⟨le_rfl, monomial i y, ?_, ?_⟩
  · rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,eMul,ePow,eX]; rfl
  intro d
  rw [coeff_monomial]
  split <;> simp_all

variable (i j u v : ℕ) (p q : Solver.C)

lemma bandAdd (a : s.Band k n i j p) (b : s.Band k n u v q) (e : Nat.ble (j+1) u = true) :
    s.Band k n i v (p.add q) := by
  obtain ⟨_,f,hf,bf⟩ := a
  obtain ⟨_,g,hg,bg⟩ := b
  have : j < u := Nat.le_of_ble_eq_true e
  refine ⟨by omega,f+g,by rw [map_add,hf,hg,eAdd], ?_⟩
  intro d h
  rw [coeff_add] at h
  by_cases z : f.coeff d = 0
  · rw [z,zero_add] at h
    have := bg d h
    omega
  have := bf d z
  omega

lemma bandCut (m : s.Mark k n)
    (a : s.Band k n i j p) (b : s.Band k n u v q) (e : Nat.ble (j+1) u = true)
    (z : s.Z (p.add q)) : s.Z p ∧ s.Z q := by
  obtain ⟨_,f,hf,bf⟩ := a
  obtain ⟨_,g,hg,bg⟩ := b
  have : j < u := Nat.le_of_ble_eq_true e
  have r : f + g = 0 := transcendental_iff_injective.mp m.2 (by
    rw [map_add,map_zero,hf,hg]; exact z)
  have ef : f = 0 := by
    ext d : 1
    rw [coeff_zero]
    by_contra nz
    have ng : g.coeff d ≠ 0 := by
      rw [eq_neg_of_add_eq_zero_right r, coeff_neg]
      exact neg_ne_zero.mpr nz
    have := bf d nz
    have := bg d ng
    omega
  rw [ef,zero_add] at r
  exact ⟨by rw [Z,← hf,ef,map_zero], by rw [Z,← hg,r,map_zero]⟩

end Scene

end BSD.Modular.Switch.Solver

end OAI.NumberTheory.BirchSwinnertonDyer
