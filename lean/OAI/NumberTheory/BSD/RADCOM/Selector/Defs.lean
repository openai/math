module
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Selectors

`Selector R α` encodes resolution of unity in ring R by commuting idempotents, indexed
by *all* events in α, with Boolean rules. Like `Label` with discrete σ-algebra but
without any continuity or metric. In particular **not** necessarily countably additive:
we use e.g. for the grid action with every singleton acting by zero.

* Write `P s : R` for event projector (`s : Set α`); `P {a}` for an individual term.
* `P.map f` for mapping underlying space; `P.post φ` for mapping ring.
* `P.Commutes x` asserts every projector commutes with x.
* `Selector.ofPi φ` from any algebra of functions acting in R (via indicator).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Set

/-- Resolution of unity indexed by all events (finite additivity). -/
structure Selector (R α : Type*) [Ring R] where
  event : Set α → R
  event_univ : event Set.univ = 1
  event_compl (s : Set α) : event sᶜ = 1 - event s
  event_inter (s t : Set α) : event (s ∩ t) = event s * event t

namespace Selector

variable {R S α β γ : Type*} [Ring R] [Ring S]
  (P : Selector R α) {s t : Set α}

instance : CoeFun (Selector R α) (fun _ => Set α → R) := ⟨event⟩

@[ext (iff := false)]
theorem ext {P Q : Selector R α} (h : ∀ s, P s = Q s) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

attribute [simp] event_univ

@[simp]
theorem event_empty : P ∅ = 0 := by
  rw [← compl_univ, P.event_compl, P.event_univ, sub_self]

theorem event_mul (s t) : P s * P t = P (s ∩ t) := (P.event_inter s t).symm

theorem commute (s t) : Commute (P s) (P t) := by
  show _ * _ = _ * _
  rw [P.event_mul, P.event_mul, inter_comm]

theorem idem (s) : IsIdempotentElem (P s) := by
  show _ * _ = _
  rw [P.event_mul, inter_self]

@[simp]
theorem mul_self (s) : P s * P s = P s := P.idem s

theorem mul_of_subset (h : s ⊆ t) : P s * P t = P s := by
  rw [P.event_mul, inter_eq_left.mpr h]

theorem mul_of_superset (h : s ⊆ t) : P t * P s = P s := by
  rw [(P.commute _ _).eq, P.mul_of_subset h]

theorem mul_of_disjoint (h : Disjoint s t) : P s * P t = 0 := by
  rw [P.event_mul, disjoint_iff_inter_eq_empty.mp h, P.event_empty]

theorem event_sdiff (h : s ⊆ t) : P (t \ s) = P t - P s := by
  rw [sdiff_eq, P.event_inter, P.event_compl, mul_sub, mul_one, P.mul_of_superset h]

theorem event_union (h : Disjoint s t) : P (s ∪ t) = P s + P t := by
  rw [← sub_eq_iff_eq_add, ← P.event_sdiff subset_union_right,
    union_sdiff_cancel_right (disjoint_iff_inter_eq_empty.mp h).le]

theorem event_insert {a} (ha : a ∉ s) : P (insert a s) = P {a} + P s :=
  P.event_union (disjoint_singleton_left.mpr ha)

theorem event_finset (s : Finset α) : P ↑s = ∑ i ∈ s, P {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hs ih =>
    rw [Finset.coe_insert, P.event_insert hs, ih, Finset.sum_insert hs]

theorem sum_event [Fintype α] : ∑ i, P {i} = 1 := by
  rw [← P.event_finset, Finset.coe_univ, P.event_univ]

theorem ext_finite [Finite α] {P Q : Selector R α} (h : ∀ a, P {a} = Q {a}) :
    P = Q := by
  apply ext
  intro s
  rw [← (Set.toFinite s).coe_toFinset, P.event_finset, Q.event_finset]
  simp_rw [h]

/-- Push the selector along a function on the indexing set. -/
def map (f : α → β) : Selector R β where
  event s := P (f ⁻¹' s)
  event_univ := P.event_univ
  event_compl _ := P.event_compl _
  event_inter _ _ := P.event_inter _ _

theorem map_event (f : α → β) (s) : P.map f s = P (f ⁻¹' s) := rfl

@[simp] theorem map_id : P.map id = P := rfl

theorem map_map (f : α → β) (g : β → γ) : (P.map f).map g = P.map (g ∘ f) := rfl

section
variable {F : Type*} [FunLike F R S] [RingHomClass F R S]

/-- Compose with a ring homomorphism. -/
def post (φ : F) : Selector S α where
  event s := φ (P s)
  event_univ := by rw [P.event_univ, map_one]
  event_compl s := by rw [P.event_compl, map_sub, map_one]
  event_inter s t := by rw [P.event_inter, map_mul]

theorem post_event (φ : F) (s) : P.post φ s = φ (P s) := rfl
end

/-- Assertion that every event projector commutes with x. -/
def Commutes (x : R) : Prop := ∀ s, Commute (P s) x

theorem commutes_event (s : Set α) : P.Commutes (P s) :=
  fun t => P.commute t s

/-- Pointwise selector on the function ring. -/
def pi (R α : Type*) [Ring R] : Selector (α → R) α where
  event s := s.indicator 1
  event_univ := by simp
  event_compl s := by
    funext a
    by_cases h : a ∈ s <;> simp [h]
  event_inter s t := by
    funext a
    by_cases h : a ∈ s <;> by_cases h' : a ∈ t <;> simp [h, h']

theorem pi_event (s : Set α) : pi R α s = s.indicator 1 := rfl

variable {F : Type*} [FunLike F (α → R) S] [RingHomClass F (α → R) S]
  (φ : F)

/-- Selector from a function-ring action. -/
def ofPi : Selector S α := (pi R α).post φ

theorem ofPi_event (s) : ofPi φ s = φ (s.indicator 1) := rfl

theorem ofPi_mul (s) (f : α → R) : ofPi φ s * φ f = φ (s.indicator f) := by
  rw [ofPi_event, ← map_mul]
  congr 1
  funext a
  by_cases h : a ∈ s <;> simp [h]

theorem mul_ofPi (s) (f : α → R) : φ f * ofPi φ s = φ (s.indicator f) := by
  rw [ofPi_event, ← map_mul]
  congr 1
  funext a
  by_cases h : a ∈ s <;> simp [h]

theorem commutes_ofPi (f : α → R) : (ofPi φ).Commutes (φ f) := by
  intro s
  show _ * _ = _ * _
  rw [ofPi_mul, mul_ofPi]

end Selector
end OAI.NumberTheory.BSD.RADCOM
