module

public import Mathlib.Algebra.Order.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-!
# Wallets and extension by pivots

A filtration on a semiring. Adjoining a token costs a fixed penalty on
all payouts together if some power is already affordable.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock

/-- A cost filtration on R, multiplicative with respect to addition of
costs. -/
structure Wallet (C R : Type*) [AddCommMonoid C] [PartialOrder C] [CommSemiring R] where
  has : R → C → Prop
  zero (c) : has 0 c
  one : has 1 0
  add {x y c} : has x c → has y c → has (x+y) c
  mul {x y c d} : has x c → has y d → has (x*y) (c+d)
  mono {x c d} : has x c → c ≤ d → has x d

namespace Wallet

variable {C R : Type*} [AddCommMonoid C] [PartialOrder C] [CommSemiring R]
variable (w : Wallet C R)

lemma sum {ι : Type*} {s : Finset ι} {x : ι → R} {c : C}
    (h : ∀ i ∈ s, w.has (x i) c) : w.has (∑ i ∈ s, x i) c := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact w.zero c
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact w.add (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma pow {x : R} {c : C} (h : w.has x c) (n : ℕ) : w.has (x^n) (n • c) := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; exact w.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact w.mul ih h

instance : Preorder (Wallet C R) where
  le a b := ∀ ⦃x c⦄, a.has x c → b.has x c
  le_refl _ := fun _ _ h => h
  le_trans _ _ _ h k := fun _ _ g => k (h g)

instance : OrderTop (Wallet C R) where
  top := ⟨fun _ _ => True, fun _ => trivial, trivial,
    fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial⟩
  le_top _ := fun _ _ _ => trivial

/-- Extension with at most a fixed penalty. -/
structure Step (w u : Wallet C R) (d : C) : Prop where
  inc : w ≤ u
  cover {x c} : u.has x c → w.has x (c+d)

variable {w} {u v : Wallet C R}

lemma Step.refl (w : Wallet C R) : Step w w 0 :=
  ⟨le_refl _, fun h => by rwa [add_zero]⟩

lemma Step.trans {c d} (h : Step w u c) (k : Step u v d) :
    Step w v (c+d) := by
  refine ⟨h.inc.trans k.inc, ?_⟩
  intro x a hx
  rw [add_comm c d, ← add_assoc]
  exact h.cover (k.cover hx)

lemma Step.mono [IsOrderedAddMonoid C] {c d} (h : Step w u c) (k : c ≤ d) :
    Step w u d :=
  ⟨h.inc, fun hx => w.mono (h.cover hx) (add_le_add le_rfl k)⟩

/-- Sums of things in a given radius. -/
inductive Cone (atom : R → C → Prop) : R → C → Prop
  | single {x c d} (hx : atom x c) (h : c ≤ d) : Cone atom x d
  | zero (c) : Cone atom 0 c
  | add {x y c} (hx : Cone atom x c) (hy : Cone atom y c) : Cone atom (x+y) c

section cone

variable {atom : R → C → Prop}

omit [AddCommMonoid C] in
lemma Cone.mono {x c d} (hx : Cone atom x c) (h : c ≤ d) : Cone atom x d := by
  induction hx with
  | zero => exact .zero _
  | add _ _ A B => exact .add (A h) (B h)
  | single hx k => exact .single hx (k.trans h)

lemma Cone.mul [IsOrderedAddMonoid C]
    (h : ∀ x y c d, atom x c → atom y d → Cone atom (x*y) (c+d))
    {x y c d} (hx : Cone atom x c) (hy : Cone atom y d) :
    Cone atom (x*y) (c+d) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero _
  | add _ _ A B => rw [add_mul]; exact .add A B
  | single hx k =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero _
    | add _ _ A B => rw [mul_add]; exact .add A B
    | single hy l =>
      exact (h _ _ _ _ hx hy).mono (add_le_add k l)

def span [IsOrderedAddMonoid C] (atom : R → C → Prop)
    (h1 : Cone atom 1 0)
    (h : ∀ x y c d, atom x c → atom y d → Cone atom (x*y) (c+d)) :
    Wallet C R :=
  ⟨Cone atom, Cone.zero, h1, Cone.add, Cone.mul h, Cone.mono⟩

end cone

section adjoin

variable [IsOrderedAddMonoid C] {x : R} {c : C}

def shot (w : Wallet C R) (x : R) (c : C) (y : R) (d : C) : Prop :=
  ∃ z a, w.has z a ∧ ∃ n : ℕ, y = z * x^n ∧ d = a + n • c

def adjoin (w : Wallet C R) (x : R) (c : C) : Wallet C R :=
  span (w.shot x c)
    (.single ⟨1,0,w.one,0,by simp,by simp⟩ le_rfl) <| by
      rintro _ _ _ _ ⟨_,_,hz,n,rfl,rfl⟩ ⟨_,_,hu,m,rfl,rfl⟩
      refine .single ⟨_,_,w.mul hz hu,n+m,?_,?_⟩ le_rfl
      · rw [pow_add, mul_mul_mul_comm]
      · rw [add_nsmul, add_add_add_comm]

lemma le_adjoin : w ≤ w.adjoin x c := by
  intro z a hz
  exact Cone.single ⟨z,a,hz,0,by simp,by simp⟩ le_rfl

lemma in_adjoin : (w.adjoin x c).has x c :=
  Cone.single ⟨1,0,w.one,1,by simp,by rw [one_nsmul, zero_add]⟩ le_rfl

lemma adjoin_le (h : w ≤ v) (hx : v.has x c) : w.adjoin x c ≤ v := by
  intro z a hz
  change Cone (w.shot x c) z a at hz
  induction hz with
  | zero => exact v.zero _
  | add _ _ A B => exact v.add A B
  | single hz k =>
    obtain ⟨_,_,hz,n,rfl,rfl⟩ := hz
    exact v.mono (v.mul (h hz) (v.pow hx n)) k

lemma step_adjoin {d : C} {m : ℕ} (hm : 0 < m) (hd : 0 ≤ d)
    (hx : w.has x (c+d)) (pivot : w.has (x^m) (m • c)) :
    w.Step (w.adjoin x c) (m • d) := by
  have P (n : ℕ) : w.has (x^n) (n • c + m • d) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m
      · refine w.mono (w.pow hx n) ?_
        rw [nsmul_add]
        exact add_le_add le_rfl (nsmul_le_nsmul_left hd hn.le)
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
        rw [pow_add, add_nsmul, add_assoc]
        exact w.mul pivot (ih k (by omega))
  refine ⟨le_adjoin,?_⟩
  intro z a hz
  change Cone (w.shot x c) z a at hz
  induction hz with
  | zero => exact w.zero _
  | add _ _ A B => exact w.add A B
  | single hz k =>
    obtain ⟨_,_,hz,n,rfl,rfl⟩ := hz
    apply w.mono _ (add_le_add k le_rfl)
    rw [add_assoc]
    exact w.mul hz (P n)

end adjoin

end Wallet

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock
