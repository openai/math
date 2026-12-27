module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Packing circuit identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Finset

namespace BSD.Modular.Switch.Solver

/-- An expression for an integer polynomial. -/
inductive C where
 | nat : ℕ → C
 | x : ℕ → C
 | neg : C → C
 | add : C → C → C
 | mul : C → C → C
 | pow : C → ℕ → C

namespace C

variable {R : Type*} [CommRing R]

def val (f : ℕ → R) : C → R
 | .nat n => n
 | .x i => f i
 | .neg p => -p.val f
 | .add p q => p.val f + q.val f
 | .mul p q => p.val f * q.val f
 | .pow p n => p.val f ^ n

def arity : C → ℕ :=
  C.rec (motive := fun _ => ℕ)
    (fun _ => 0) Nat.succ (fun _ r => r)
    (fun _ _ => Nat.max) (fun _ _ => Nat.max) (fun _ _ r => r)

def mass (f : ℕ → ℕ) : C → ℕ :=
  C.rec (motive := fun _ => ℕ)
    (fun n => n) f (fun _ r => r)
    (fun _ _ => Nat.add) (fun _ _ => Nat.mul) (fun _ n x => Nat.pow x n)

/-- Iterate, substituting for each variable 1 + total mass of the current expression
(evaluated without signs and at 1 for all variables not yet assigned). -/
def tower (p : C) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun i f j => Bool.rec (motive := fun _ => ℕ)
      (f j) (Nat.add (p.mass f) 1) (Nat.beq j i))

def signed (f : ℕ → ℕ) : C → ℤ :=
  C.rec (motive := fun _ => ℤ)
    Int.ofNat (fun i => Int.ofNat (f i)) (fun _ => Int.neg)
    (fun _ _ => Int.add) (fun _ _ => Int.mul) (fun _ n x => Int.pow x n)

/-- Kronecker zero test. -/
def test (p : C) : Bool :=
  Nat.beq (p.signed (p.tower p.arity)).natAbs 0

lemma signed_eq (p : C) (f : ℕ → ℕ) :
    p.signed f = p.val (fun i => (f i : ℤ)) := by
  induction p with
  | nat | x => rfl
  | neg p ih => exact congrArg Neg.neg ih
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | mul _ _ a b => exact congrArg₂ (·*·) a b
  | pow _ n a => exact congrArg (· ^ n) a

lemma tower_next (p : C) (i j : ℕ) :
    p.tower (i+1) j =
      if j = i then p.mass (p.tower i) + 1 else p.tower i j := by
  change Bool.rec (motive := fun _ => ℕ)
      (p.tower i j) (p.mass (p.tower i) + 1) (Nat.beq j i) = _
  simp only [← @Nat.beq_eq j i]
  cases Nat.beq j i <;> rfl

lemma tower_one (p : C) {i j : ℕ} (h : i ≤ j) : p.tower i j = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tower_next, _root_.ite_eq_right (by omega), ih (by omega)]

lemma val_congr (p : C) {f g : ℕ → R} (h : ∀ i < p.arity, f i = g i) :
    p.val f = p.val g := by
  induction p with
  | nat => rfl
  | x i => exact h i (Nat.lt_succ_self _)
  | neg _ a | pow _ _ a => rw [val,val,a h]
  | add p q a b | mul p q a b =>
    change ∀ i < max p.arity q.arity, f i = g i at h
    rw [val,val,a (fun _ _ => h _ (by omega)),b (fun _ _ => h _ (by omega))]

/-! ### Expansion -/

structure Term where
  c : ℤ
  l : List ℕ

namespace Term

def run (f : ℕ → R) (t : Term) : R :=
  t.c * (t.l.map f).prod

def neg (t : Term) : Term := ⟨-t.c,t.l⟩
def mul (t s : Term) : Term := ⟨t.c * s.c, t.l ++ s.l⟩

lemma run_neg (f : ℕ → R) (t : Term) : t.neg.run f = -t.run f := by
  simp [neg,run]

lemma run_mul (f : ℕ → R) (t s : Term) :
    (t.mul s).run f = t.run f * s.run f := by
  simp [run,mul]
  ac_rfl

lemma run_one (t : Term) :
    t.run (fun _ => (1 : R)) = t.c := by
  simp [run]

end Term

def Expands (u : (ℕ → R) → R) (v : (ℕ → ℤ) → ℤ) (w : (ℕ → ℕ) → ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Term),
    (∀ f, u f = ∑ i, (t i).run f) ∧
    (∀ f, v f = ∑ i, (t i).run f) ∧
    (∀ f, w f = ∑ i, ((t i).run fun j => (f j : ℤ)).natAbs)

lemma Expands.nat (n : ℕ) :
    Expands (fun _ => (n : R)) (fun _ => n) (fun _ => n) :=
  ⟨Unit, inferInstance, (fun _ => ⟨n,[]⟩), by simp [Term.run]⟩

lemma Expands.mul {u u' : (ℕ → R) → R} {v v' : (ℕ → ℤ) → ℤ} {w w' : (ℕ → ℕ) → ℕ}
    (e : Expands u v w) (e' : Expands u' v' w') :
    Expands (fun f => u f * u' f) (fun f => v f * v' f) (fun f => w f * w' f) := by
  obtain ⟨I,_,t,a,b,c⟩ := e
  obtain ⟨J,_,s,a',b',c'⟩ := e'
  exact ⟨I × J, inferInstance, (fun ij => (t ij.1).mul (s ij.2)), by
    simp [a,b,c,a',b',c', sum_mul_sum, Fintype.sum_prod_type,Term.run_mul,Int.natAbs_mul]⟩

lemma expands (p : C) :
    Expands (R := R) (fun f => p.val f) (fun f => p.val f) (fun f => p.mass f) := by
  induction p with
  | nat n => exact Expands.nat n
  | x i =>
    change Expands (R := R) (· i) (· i) (· i)
    exact ⟨Unit, inferInstance, (fun _ => ⟨1,[i]⟩), by simp [Term.run]⟩
  | neg p e =>
    obtain ⟨I,_,t,a,b,c⟩ := e
    exact ⟨I, inferInstance, (fun i => (t i).neg),
      (by simp [val,a,Term.run_neg]),
      (by simp [val,b,Term.run_neg]),
      fun f => show p.mass f = _ by simp [c,Term.run_neg]⟩
  | add p q e e' =>
    obtain ⟨I,_,t,a,b,c⟩ := e
    obtain ⟨J,_,s,a',b',c'⟩ := e'
    refine ⟨I ⊕ J, inferInstance, Sum.elim t s, ?_, ?_, fun f => ?_⟩
    · simp [val,a,a',Fintype.sum_sum_type]
    · simp [val,b,b',Fintype.sum_sum_type]
    · change p.mass f + q.mass f = _
      simp [c,c',Fintype.sum_sum_type]
  | mul p q e e' => exact e.mul e'
  | pow p n e =>
    change Expands (R := R) (fun f => p.val f ^ n)
      (fun f => p.val f ^ n) (fun f => p.mass f ^ n)
    induction n with
    | zero => simpa using Expands.nat (R := R) 1
    | succ n ih => simp only [pow_succ]; exact ih.mul e

/-! ### Unpacking -/

lemma digits (a : ℕ) (d : ℕ) (c : ℕ → ℤ) (b : ∀ j, (c j).natAbs < a)
    (h : ∑ j ∈ range d, c j * (a : ℤ)^j = 0) : ∀ j ∈ range d, c j = 0 := by
  induction d generalizing c with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ',pow_zero,mul_one] at h
    simp only [pow_succ, ← mul_assoc, ← sum_mul] at h
    have dv : (a : ℤ) ∣ c 0 := by
      rw [eq_neg_of_add_eq_zero_right h]
      simp
    have hc : c 0 = 0 := by
      by_contra ne
      have := Int.natAbs_le_of_dvd_ne_zero dv ne
      have := b 0
      omega
    rw [hc,add_zero,mul_eq_zero] at h
    rintro (_|j) hj
    · exact hc
    exact ih (c <| ·+1) (fun _ => b _) (h.resolve_right (by have := b 0; omega))
      j (by simpa using hj)

lemma Term.split (f g : ℕ → R) (n : ℕ) (h : ∀ i, g i = if i = n then 1 else f i)
    (t : Term) :
    t.run f = t.run g * f n ^ t.l.count n := by
  simp only [Term.run,mul_assoc]
  congr 1
  induction t.l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,ih,List.count_cons]
    by_cases e : i = n
    · subst i
      simp [h,pow_succ]
      ac_rfl
    · simp [e,h,mul_assoc]

lemma split {I : Type} (t : I → Term) (n d : ℕ) (s : Finset I)
    (hd : ∀ i ∈ s, (t i).l.count n ∈ range d)
    (f g : ℕ → R) (h : ∀ i, g i = if i = n then 1 else f i) :
    ∑ i ∈ s, (t i).run f = ∑ j ∈ range d,
      (∑ i ∈ s with (t i).l.count n = j, (t i).run g) * f n ^ j := by
  rw [← sum_fiberwise_of_maps_to hd]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [Term.split f g n h,(mem_filter.mp hi).2]

theorem unroll (p : C)
    {I : Type} [Fintype I] (t : I → Term)
    (m : ∀ f, p.mass f = ∑ i, ((t i).run (fun j => (f j : ℤ))).natAbs)
    (n : ℕ) (s : Finset I)
    (h : ∑ i ∈ s, (t i).run (fun j => (p.tower n j : ℤ)) = 0)
    (f : ℕ → R) (hf : ∀ i, n ≤ i → f i = 1) :
    ∑ i ∈ s, (t i).run f = 0 := by
  induction n generalizing s f with
  | zero =>
    change ∑ i ∈ s, (t i).run (fun _ => ((1 : ℕ) : ℤ)) = 0 at h
    simp [Term.run_one] at h
    rw [show f = fun _ => 1 from funext fun i => hf i (Nat.zero_le i)]
    simp [Term.run_one, ← Int.cast_sum,h]
  | succ n ih =>
    let d := (s.sup fun i => (t i).l.count n) + 1
    have hd : ∀ i ∈ s, (t i).l.count n ∈ range d := fun i hi =>
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := fun j => (t j).l.count n) hi))
    rw [split t n d s hd _ (fun j => (p.tower n j : ℤ))] at h
    swap
    · intro j
      rw [tower_next]
      split
      · subst j; simp [tower_one _ le_rfl]
      · rfl
    have hc := digits _ _ _ ?_ h
    swap
    · intro j
      rw [tower_next,_root_.ite_eq_left rfl,m]
      exact Nat.lt_succ_of_le ((Int.natAbs_sum_le ..).trans
        (sum_le_sum_of_subset (subset_univ _)))
    rw [split t n d s hd f _ (fun _ => rfl)]
    apply sum_eq_zero
    intro j hj
    rw [ih _ (hc j hj), zero_mul]
    intro i h
    split
    · rfl
    · exact hf _ (by omega)

theorem test_sound (p : C) (h : p.test = true) (f : ℕ → R) :
    p.val f = 0 := by
  obtain ⟨I,_,t,u,v,m⟩ := expands (R := R) p
  dsimp only at u v
  rw [test,Nat.beq_eq,Int.natAbs_eq_zero,signed_eq,v] at h
  let g i := if p.arity ≤ i then 1 else f i
  rw [val_congr p (g := g) (fun _ h => (_root_.ite_eq_right (not_le_of_gt h)).symm),u]
  exact unroll p t m p.arity univ h g (fun _ h => _root_.ite_eq_left h)

end C

end BSD.Modular.Switch.Solver

end OAI.NumberTheory.BirchSwinnertonDyer
