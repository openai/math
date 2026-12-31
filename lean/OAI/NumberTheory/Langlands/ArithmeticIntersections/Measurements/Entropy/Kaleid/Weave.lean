module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Chord

/-!
# Symmetric weaving of operations

Representation of a kernel depending on a multiset of slot
parameters, each carrying input, plus one extra argument.
Construction by "weaving": in each slot independently we can
take any finite integer linear combination of

* keeping the slot (in the target parameters), possibly
  changing its input;
* dropping the slot and feeding some function of its input
  as a multiplier into the last argument.

This gives another symmetric kernel. For reasoning on specific
slots there is an interface via **numbered slots** (a finite
set of naturals), supporting partially-woven stages, with a
recursion identity clearing any one chosen pending slot.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Function (update)
open Air Mesh

variable {P Q : Type}

/-- Action on numbered slots depending on tube and scratch index. -/
abbrev Loom := (D : Tube) → ℕ → Lamp D

def Solid (s : Finset ℕ) (f : Loom) : Prop := ∀ D k, Clean s (f D k)

/-- Symmetric table on parameters P. -/
structure Tile (P : Type) where
  raw : (D : Tube) → ℕ → Shard → Multiset (P × Air D) → Air D → Air D

def bag {α : Type*} (s : Finset ℕ) (f : ℕ → α) := s.val.map f

lemma bag_congr {α : Type*} {s : Finset ℕ} {f g : ℕ → α}
    (e : ∀ i ∈ s, f i = g i) : bag s f = bag s g :=
  Multiset.map_congr rfl e

lemma bag_erase {α : Type*} {s : Finset ℕ} {i} (hi : i ∈ s) (f : ℕ → α) :
    bag s f = f i ::ₘ bag (s.erase i) f := by
  conv => lhs; rw [← Finset.insert_erase hi]
  rw [bag,Finset.insert_val_of_notMem (Finset.notMem_erase _ _), Multiset.map_cons]; rfl

lemma map_bag {α β : Type*} (s : Finset ℕ) (f : ℕ → α) (g : α → β) :
    (bag s f).map g = bag s (fun i => g (f i)) :=
  Multiset.map_map ..

@[simp] lemma bag_empty {α : Type*} (f : ℕ → α) : bag ∅ f = 0 :=
  Multiset.map_zero _

@[simp] lemma card_bag {α : Type*} (s : Finset ℕ) (f : ℕ → α) :
    Multiset.card (bag s f) = s.card := Multiset.card_map ..

namespace Tile

/-- Reading the table on numbered slots. -/
def see (F : Tile P) (s : Finset ℕ) (p : ℕ → P) : Loom :=
  fun D k w x => F.raw D k w (bag s (fun i => (p i,x i)))

lemma see_congr (F : Tile P) {s : Finset ℕ} {p q}
    (e : ∀ i ∈ s, p i = q i) : see F s p = see F s q := by
  unfold see
  funext D k w x
  exact congrArg _ (bag_congr fun i hi => by rw [e i hi])

end Tile

inductive Move (P : Type) (D : Tube)
  | keep (p : P) (x : Air D)
  | drop (x : Air D)

namespace Combo

variable {D : Tube}
abbrev Test (P : Type) (D : Tube) := Move P D → Air D

inductive Formed : (Test P D → Air D) → Prop
  | zero : Formed 0
  | single (a : Move P D) : Formed (fun t => t a)
  | sub {f g} : Formed f → Formed g → Formed (f-g)

lemma Formed.add {f g : Test P D → Air D} (h : Formed f) (k : Formed g) :
    Formed (f+g) := by
  simpa using h.sub (.sub .zero k)

lemma Formed.sum {α : Type*} (s : Finset α) {f : α → Test P D → Air D}
    (h : ∀ i, Formed (f i)) : Formed (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | insert i _ hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

variable {f g : Test P D → Air D}

lemma Formed.diff (h : Formed f) (x y) : f (x-y) = f x - f y := by
  induction h with
  | zero => simp
  | single => rfl
  | sub _ _ i j => rw [Pi.sub_apply,i,j,Pi.sub_apply,Pi.sub_apply]; abel

lemma Formed.comm (h : Formed f) (k : Formed g) (H : Move P D → Test P D) :
    f (fun a => g (H a)) = g (fun b => f (fun a => H a b)) := by
  induction h with
  | zero =>
    have : g 0 = 0 := by simpa using k.diff 0 0
    exact this.symm
  | single => rfl
  | sub _ _ i j => rw [Pi.sub_apply,i,j, ← k.diff]; rfl

end Combo

/-- Finite integer linear combination of slot moves. -/
structure Combo (P : Type) (D : Tube) where
  run : Combo.Test P D → Air D
  formed : Combo.Formed run

namespace Combo

variable {D : Tube}

def keep (p : P) (x : Air D) : Combo P D := ⟨_,.single (.keep p x)⟩

abbrev Root (P : Type) (D : Tube) := Multiset (P × Air D) → Air D → Air D

def first (r : Root P D) (a : Move P D) : Root P D :=
  match a with
  | .keep p x => fun m z => r ((p,x) ::ₘ m) z
  | .drop x => fun m z => r m (x*z)

def act (c : Combo P D) (r : Root P D) : Root P D :=
  fun m z => c.run (fun a => first r a m z)

lemma first_act (d : Combo P D) (r) (a m z) :
    first (act d r) a m z = d.run (fun b => first (first r b) a m z) := by
  cases a <;> rfl

instance : LeftCommutative (act (P := P) (D := D)) where
  left_comm c d r := by
    funext m z
    rw [act]
    change _ = d.run _
    simp_rw [first_act]
    rw [c.formed.comm d.formed]
    apply congrArg
    funext b
    apply congrArg
    funext a
    cases a <;> cases b <;> simp only [first]
    · rw [Multiset.cons_swap]
    · rw [mul_left_comm]

def tuck (r : Root P D) (m : Multiset (Combo P D)) : Air D → Air D :=
  m.foldr act r 0

def call (add : P → Air D → Air D) (less : Air D → Air D) : Test P D
  | .keep p x => add p x
  | .drop x => less x

lemma tuck_first (r : Root P D) (c m z) :
    tuck r (c ::ₘ m) z =

    c.run (call (fun p y => tuck r (keep p y ::ₘ m) z) (fun y => tuck r m (y*z))) := by
  rw [tuck,Multiset.foldr_cons,act]
  apply congrArg
  funext a
  cases a with
  | keep p y => rw [call,tuck,Multiset.foldr_cons]; rfl
  | drop => rfl

lemma put_back (r : Root P D) (m t : Multiset (P × Air D)) :
    (m.map (fun a => keep a.1 a.2)).foldr act r t = r (m+t) := by
  induction m using Multiset.induction_on generalizing t with
  | empty => rw [Multiset.map_zero,Multiset.foldr_zero,zero_add]
  | cons p m ih =>
    rw [Multiset.map_cons,Multiset.foldr_cons]
    change (m.map _).foldr act r (p ::ₘ t) = _
    rw [ih,Multiset.add_cons,Multiset.cons_add]

lemma plain (r : Root P D) (s : Finset ℕ) (p : ℕ → P) (x : ℕ → Air D) :
    tuck r (bag s (fun i => keep (p i) (x i))) =
      r (bag s (fun i => (p i,x i))) := by
  have := put_back r (bag s (fun i => (p i,x i))) 0
  rw [map_bag,add_zero] at this
  exact this

end Combo

/-- One-slot operation. -/
abbrev Shuttle (Q P : Type) :=
  Q → (D : Tube) → ℕ → Shard → Air D → Combo P D

namespace Tile

variable (F : Tile P) (A : Shuttle Q P)

def weave : Tile Q where
  raw D k w m := Combo.tuck (F.raw D k w) (m.map fun a => A a.1 D k w a.2)

lemma see_weave (s q D k w x) :
    (F.weave A).see s q D k w x =
      Combo.tuck (F.raw D k w) (bag s (fun i => A (q i) D k w (x i))) := by
  unfold weave see
  dsimp only
  rw [map_bag]

/-- Partial weave with pending slots t. -/
def part (s t : Finset ℕ) (p : ℕ → P) (q : ℕ → Q) : Loom :=
  fun D k w x => Combo.tuck (F.raw D k w) (bag s (fun i =>
    if i ∈ t then A (q i) D k w (x i)
    else Combo.keep (p i) (x i)))

lemma start (s p q) : F.part A s ∅ p q = F.see s p := by
  unfold part see
  simp [Combo.plain]

lemma finish (s p q) : F.part A s s p q = (F.weave A).see s q := by
  funext D k w x
  rw [see_weave,part]
  exact congrArg _ (bag_congr fun i hi => ite_eq_left hi)


lemma part_congr {s t : Finset ℕ} {p p' : ℕ → P} {q q' : ℕ → Q}
    (h : ∀ i ∈ s, i ∉ t → p i = p' i) (e : ∀ i ∈ s, i ∈ t → q i = q' i) :
    F.part A s t p q = F.part A s t p' q' := by
  unfold part
  funext D k w x
  apply congrArg _ (bag_congr _)
  intro i hi
  split
  · rw [e i hi ‹_›]
  · rw [h i hi ‹_›]

lemma pass {s t : Finset ℕ} {i} (hi : i ∈ s) (ht : i ∉ t) (p q D k w x z) :
    F.part A s (insert i t) p q D k w x z =
      (A (q i) D k w (x i)).run (Combo.call
        (fun r y => F.part A s t (update p i r) q D k w (update x i y) z)
        (fun y => F.part A (s.erase i) t p q D k w x (y*z))) := by
  unfold part
  rw [bag_erase hi, ite_eq_left (Finset.mem_insert_self ..)]
  rw [Combo.tuck_first]
  congr 2
  · funext r y
    rw [bag_erase hi]
    rw [ite_eq_right ht,Function.update_self,Function.update_self]
    congr 2
    apply bag_congr
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  · funext y
    congr 1
    apply bag_congr
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]

end Tile

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
