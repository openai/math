module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Syntax for testing systems of eigenvalues
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B

open Nat (Primes)

/-- Noncommutative expressions over ℤp. -/
inductive Expr (p : Primes) (I : Type*)
  | C (c : ℤ_[p])
  | X (i : I)
  | add (u v : Expr p I)
  | mul (u v : Expr p I)

namespace Expr

variable {p : Primes} {I J R S : Type*}

instance : Add (Expr p I) := ⟨add⟩
instance : Mul (Expr p I) := ⟨mul⟩
instance : Zero (Expr p I) := ⟨C 0⟩
instance : One (Expr p I) := ⟨C 1⟩
instance : Neg (Expr p I) := ⟨fun u => C (-1) * u⟩
instance : Sub (Expr p I) := ⟨fun u v => u + -v⟩
instance : Pow (Expr p I) ℕ := ⟨fun u n => Nat.rec 1 (fun _ r => r * u) n⟩

@[simp] lemma add_def (u v : Expr p I) : add u v = u + v := rfl
@[simp] lemma mul_def (u v : Expr p I) : mul u v = u * v := rfl

def eval₂ [Add R] [Mul R] (f : ℤ_[p] → R) (x : I → R) : Expr p I → R
  | C c => f c
  | X i => x i
  | add u v => eval₂ f x u + eval₂ f x v
  | mul u v => eval₂ f x u * eval₂ f x v

def eval [Ring R] [Algebra ℤ_[p] R] (x : I → R) : Expr p I → R :=
  eval₂ (algebraMap _ _) x

variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

/-- Interpretation at additive operators. -/
def op (x : I → AddMonoid.End V) : Expr p I → AddMonoid.End V :=
  eval₂ (Module.toAddMonoidEnd _ _) x

section Eval

variable [Ring R] [Algebra ℤ_[p] R] (x : I → R) (u v : Expr p I)

@[simp] lemma eval_C (c : ℤ_[p]) : eval x (C c) = algebraMap _ _ c := rfl
@[simp] lemma eval_X (i) : eval x (X (p := p) i) = x i := rfl
@[simp] lemma eval_add : eval x (u+v) = eval x u + eval x v := rfl
@[simp] lemma eval_mul : eval x (u*v) = eval x u * eval x v := rfl

@[simp] lemma eval_zero : eval (p := p) x 0 = 0 := map_zero (algebraMap ℤ_[p] _)
@[simp] lemma eval_one : eval (p := p) x 1 = 1 := map_one (algebraMap ℤ_[p] _)

@[simp] lemma eval_neg : eval x (-u) = -eval x u := by
  change eval x (C (-1)*u) = _
  simp

@[simp] lemma eval_sub : eval x (u-v) = eval x u - eval x v := by
  rw [sub_eq_add_neg, ← eval_neg, ← eval_add]
  rfl

@[simp] lemma eval_pow (n : ℕ) : eval x (u^n) = eval x u ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact eval_one _
  | succ n ih => rw [pow_succ, ← ih]; exact eval_mul ..

lemma map_eval [Ring S] [Algebra ℤ_[p] S] (g : R →ₐ[ℤ_[p]] S) (y : I → S)
    (e : ∀ i, g (x i) = y i) :
    g (eval x u) = eval y u := by
  induction u <;> simp_all

lemma eval_mem (A : Subalgebra ℤ_[p] R) (h : ∀ i, x i ∈ A) : eval x u ∈ A := by
  induction u with
  | C c => exact A.algebraMap_mem _
  | X i => exact h i
  | add _ _ f g => exact A.add_mem f g
  | mul _ _ f g => exact A.mul_mem f g

lemma exists_eval {z : R} (hz : z ∈ Algebra.adjoin ℤ_[p] (Set.range x)) :
    ∃ u : Expr p I, eval x u = z := by
  induction hz using Algebra.adjoin_induction with
  | mem y h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨X i,rfl⟩
  | algebraMap c => exact ⟨C c,rfl⟩
  | add _ _ _ _ ihy ihz =>
    obtain ⟨a,rfl⟩ := ihy
    obtain ⟨b,rfl⟩ := ihz
    exact ⟨a+b,rfl⟩
  | mul _ _ _ _ ihy ihz =>
    obtain ⟨a,rfl⟩ := ihy
    obtain ⟨b,rfl⟩ := ihz
    exact ⟨a*b,rfl⟩

end Eval

section Op

variable (x : I → AddMonoid.End V) (u v : Expr p I)

@[simp] lemma op_C (c : ℤ_[p]) : op x (C c) = Module.toAddMonoidEnd _ _ c := rfl
@[simp] lemma op_X (i) : op x (X (p := p) i) = x i := rfl
@[simp] lemma op_add : op x (u+v) = op x u + op x v := rfl
@[simp] lemma op_mul : op x (u*v) = op x u * op x v := rfl

@[simp] lemma op_zero : op (p := p) x 0 = 0 := map_zero (Module.toAddMonoidEnd ℤ_[p] _)
@[simp] lemma op_one : op (p := p) x 1 = 1 := map_one (Module.toAddMonoidEnd ℤ_[p] _)

@[simp] lemma op_neg : op x (-u) = -op x u := by
  change op x (C (-1)*u) = _
  simp

@[simp] lemma op_sub : op x (u-v) = op x u - op x v := by
  rw [sub_eq_add_neg, ← op_neg, ← op_add]
  rfl

@[simp] lemma op_pow (n : ℕ) : op x (u^n) = op x u ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact op_one _
  | succ n ih => rw [pow_succ, ← ih]; exact op_mul ..


lemma op_C_apply (c : ℤ_[p]) (y : V) : op x (C c) y = c • y := rfl

lemma op_mem (H : AddSubgroup V) (scalar : ∀ (c : ℤ_[p]), ∀ y ∈ H, c • y ∈ H)
    (h : ∀ i, ∀ y ∈ H, x i y ∈ H) (y : V) (hy : y ∈ H) : op x u y ∈ H := by
  induction u generalizing y with
  | C c => exact scalar c y hy
  | X i => exact h i y hy
  | add _ _ f g => exact H.add_mem (f y hy) (g y hy)
  | mul _ _ f g => exact f _ (g y hy)

lemma map_op {V' : Type*} [AddCommGroup V'] [Module ℤ_[p] V'] (x' : I → AddMonoid.End V')
    (f : V →+ V') (scalar : ∀ (c : ℤ_[p]) y, f (c • y) = c • f y)
    (h : ∀ i y, f (x i y) = x' i (f y)) (y : V) : f (op x u y) = op x' u (f y) := by
  induction u generalizing y with
  | C c => exact scalar c y
  | X i => exact h i y
  | add u v a b =>
    change f (op x u y + op x v y) = op x' u (f y) + op x' v (f y)
    rw [map_add,a,b]
  | mul _ _ a b => simp [a,b]

end Op
end Expr
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.B
