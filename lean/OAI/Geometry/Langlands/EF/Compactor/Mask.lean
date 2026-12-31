module

public import OAI.Geometry.Langlands.EF.DSLOps
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selecting packets through a mask on the incident edges
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.Geometry.Langlands.EF.Compactor

open Finset

variable {I J α : Type}

/-- Join of active bits. -/
def someBit (x : I → Bool) : Bool := !(every fun i => !(x i))

@[simp] lemma someBit_eq (x : I → Bool) : someBit x = true ↔ ∃ i, x i = true := by
  rw [← not_iff_not]
  simp [someBit]

@[tv_rule] lemma tc_someBit [Fintype I] :
    TC (4 * Fintype.card I + 2) (@someBit I) := by
  unfold someBit
  tvolume
  simp [Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
  omega

/-- Among a finite set, check if 0 / 1 active edge. -/
def check (s : Finset I) (x : I → Bool) : Bool × Bool :=
  (decide ({i ∈ s | x i}.card = 0), decide ({i ∈ s | x i}.card = 1))

@[tv_rule] lemma tc_check [Finite I] (s : Finset I) : TC (6 * s.card) (check s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      unfold check
      simpa [check] using (TC.rewire (α := I → Bool) (.const (true, false)))
  | @insert i s hi ih =>
      have h : TC (6 * (insert i s).card) (fun x =>
          let y := check s x
          bif x i then (false, y.1) else y) := by
        tvolume [ih]
        simp [card_insert_of_notMem hi]
        omega
      refine h.congr fun x => ?_
      have hi' : i ∉ {i ∈ s | x i} := by simp [hi]
      cases e : x i <;> simp [check, filter_insert, e, card_insert_of_notMem hi']

/-- Leftmost active from the list (or default). -/
def takeFirst : List I → (I → Bool) → (I → α) → α → α
  | [], _, _, d => d
  | i :: l, x, f, d => bif x i then f i else takeFirst l x f d

@[tv_rule] lemma tc_takeFirst [Finite I] [Bits α] (l : List I) :
    TC (l.length * (3 * width α)) (
      fun p : (I → Bool) × (I → α) × α => takeFirst l p.1 p.2.1 (p.2.2 : α)) := by
  induction l with
  | nil => unfold takeFirst; tvolume; simp
  | cons i l ih =>
      rw [List.length_cons]
      simp only [takeFirst]
      tvolume [ih]
      simp [Nat.succ_mul, Nat.add_comm]

lemma takeFirst_eq {l : List I} {x : I → Bool} {f : I → α} {d v : α}
    (h : ∀ i ∈ l, x i = true → f i = v) (h' : (∀ i ∈ l, x i = false) → d = v) :
    takeFirst l x f d = v := by
  induction l with
  | nil => exact h' (by simp)
  | cons i l ih =>
      simp only [List.forall_mem_cons] at h h'
      cases e : x i
      · rw [takeFirst, e]
        exact ih h.2 (fun g => h' ⟨e, g⟩)
      · rw [takeFirst, e]
        exact h.1 e

section
variable [Fintype I] [DecidableEq J] (g : I → J)

/-- The edges incident at each target. -/
def port (j : J) : Finset I := {i | g i = j}

lemma sum_port [Fintype J] : ∑ j, (port g j).card = Fintype.card I := by
  simp [port, sum_card_fiberwise_eq_card_filter]

/-- Signal on targets with exactly one active edge. -/
def uniqueAt (x : I → Bool) (j : J) : Bool := (check (port g j) x).2

lemma uniqueAt_eq (x : I → Bool) (j : J) :
    uniqueAt g x j = true ↔ ({i ∈ ({i | x i} : Finset I) | g i = j}).card = 1 := by
  simp [uniqueAt, check, port, filter_filter, and_comm]

@[tv_rule] lemma tc_uniqueAt [Fintype J] : TC (6 * Fintype.card I) (uniqueAt g) := by
  unfold uniqueAt
  tvolume
  simp [finsum_eq_sum_of_fintype, ← mul_sum, sum_port]

/-- Routing along active edges. -/
def route (x : I → Bool) (f : I → α) (d : J → α) (j : J) : α :=
  takeFirst (port g j).toList x f (d j)

@[tv_rule] lemma tc_route [Fintype J] [Bits α] :
    TC (Fintype.card I * (3 * width α))
      (fun p : (I → Bool) × (I → α) × (J → α) => route g p.1 p.2.1 p.2.2) := by
  unfold route
  tvolume
  simp [finsum_eq_sum_of_fintype, ← sum_mul, sum_port]

variable {g} {x : I → Bool} {f : I → α} {d : J → α}

/-- If exactly one active at target. -/
lemma route_single {i : I} (hi : x i = true)
    (h : ∀ i', x i' = true → g i' = g i → i' = i) :
    route g x f d (g i) = f i := by
  apply takeFirst_eq
  · simpa [port] using (show ∀ i', g i' = g i → x i' = true → f i' = f i from
      fun i' e hx => congrArg f (h i' hx e))
  · intro he
    have := he i (by simp [port])
    rw [hi] at this
    contradiction

lemma route_none {j : J} (h : ∀ i, x i = true → g i ≠ j) :
    route g x f d j = d j := by
  apply takeFirst_eq
  · simp [port]
    exact fun i e hx => (h i hx e).elim
  · exact fun _ => rfl

end

/-- Active indices. -/
def marked [Fintype I] (x : I → Bool) : Finset I := {i | x i}

@[simp] lemma mem_marked [Fintype I] (x : I → Bool) (i : I) :
    i ∈ marked x ↔ x i = true := by simp [marked]

end OAI.Geometry.Langlands.EF.Compactor
