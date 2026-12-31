module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-!
# Basic Grid and Actor API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid

open scoped Ac

variable {C : Ac.{0}} [Abel C] {P : Type} [SemilatticeSup P] [Nonempty P]
variable {g : Grid C P} {p p' q q' r : P}

@[simp] theorem incl_eq_iff {x y} : g.incl p x = g.incl p y ↔ x = y :=
  (g.incl_injective p).eq_iff

@[simp] theorem incl_eq_zero {x} : g.incl p x = 0 ↔ x = 0 := by
  rw [← map_zero (g.incl p), incl_eq_iff]

theorem incl_mem_wire_iff (h : p ≤ q) {x} :
    g.incl q x ∈ g.wire p ↔ ∃ y, g.inc h y = x := by
  simp only [g.mem_wire, ← g.incl_inc h, incl_eq_iff]

variable (g)

theorem exists_wire {ι : Type*} [Finite ι] (x : ι → g.Space) :
    ∃ p, ∀ i, x i ∈ g.wire p := by
  have h i : ∃ p, x i ∈ g.wire p := g.exists_incl (x i)
  choose q hq using h
  obtain ⟨p, hp⟩ := (Set.finite_range q).bddAbove
  exact ⟨p, fun i => g.wire_mono (hp (Set.mem_range_self i)) (hq i)⟩

theorem exists_incl_pi {ι : Type*} [Finite ι] (x : ι → g.Space) :
    ∃ p, ∃ y : ι → El (g.obj p), ∀ i, g.incl p (y i) = x i := by
  obtain ⟨p, hp⟩ := g.exists_wire x
  exact ⟨p, Classical.skolem.mp hp⟩

theorem natural_of_mono {v} (hv : Monotone v)
    (f : ∀ p, Mor (g.obj p) (g.obj (v p)))
    (hn : ∀ {p q} (h : p ≤ q), g.inc h ≫ₐ f q = f p ≫ₐ g.inc (hv h)) :
    g.Natural v f := by
  intro p q h
  rw [← Mor.seq_assoc, hn, Mor.seq_assoc, trans]

@[simp] theorem actor_mor (v f) (hn : g.Natural v f) (p) :
    (g.actor_sends v f hn p).mor = f p :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

namespace Actor

variable {g} {a b : g.Actor}

/-- Evaluating actors at one element. -/
def eval (x : g.Space) : g.Actor →+ g.Space where
  toFun a := a x
  map_zero' := zero_apply x
  map_add' a b := add_apply a b x

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (a : ι → g.Actor) (x) :
    (∑ i ∈ s, a i) x = ∑ i ∈ s, a i x :=
  map_sum (eval x) a s

theorem sends_iff : a.Sends p q ↔ ∀ x, a (g.incl p x) ∈ g.wire q :=
  ⟨fun h _ => h (g.incl_mem ..), by rintro h _ ⟨_, rfl⟩; exact h _⟩

namespace Sends

theorem mono (h : a.Sends p q) (hq : q ≤ q') : a.Sends p q' :=
  fun _ hx => g.wire_mono hq (h hx)

theorem anti (h : a.Sends p q) (hp : p' ≤ p) : a.Sends p' q :=
  fun _ hx => h (g.wire_mono hp hx)

theorem natural (h : a.Sends p q) (k : a.Sends p' q') (hp : p ≤ p') (hq : q ≤ q') :
    g.inc hp ≫ₐ k.mor = h.mor ≫ₐ g.inc hq :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

theorem natural_sup (h : a.Sends p q) (k : a.Sends p' q') (hp : p ≤ p') :
    g.inc hp ≫ₐ k.mor ≫ₐ g.inc (le_sup_right (a := q)) = h.mor ≫ₐ g.inc le_sup_left :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

theorem zero : (0 : g.Actor).Sends p q := by
  intro x _
  rw [zero_apply]
  exact AddSubgroup.zero_mem _

theorem one : (1 : g.Actor).Sends p p := by
  intro x hx
  rwa [one_apply]

theorem add (ha : a.Sends p q) (hb : b.Sends p q) : (a + b).Sends p q := by
  intro x hx
  rw [add_apply]
  exact AddSubgroup.add_mem _ (ha hx) (hb hx)

theorem neg (ha : a.Sends p q) : (-a).Sends p q := by
  intro x hx
  rw [neg_apply]
  exact AddSubgroup.neg_mem _ (ha hx)

theorem mul (ha : a.Sends q r) (hb : b.Sends p q) : (a * b).Sends p r := by
  intro x hx
  rw [mul_apply]
  exact ha (hb hx)

theorem sum {ι : Type*} {s : Finset ι} {a : ι → g.Actor}
    (h : ∀ i ∈ s, (a i).Sends p q) : (∑ i ∈ s, a i).Sends p q := by
  intro x hx
  rw [sum_apply]
  exact sum_mem fun _ hi => h _ hi hx

@[simp] theorem mor_zero (p q) : (zero : (0 : g.Actor).Sends p q).mor = 0 :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

@[simp] theorem mor_one (p) : (one : (1 : g.Actor).Sends p p).mor = aid _ :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

-- Not simp: proof arguments on RHS not determined by LHS.
theorem mor_add (ha : a.Sends p q) (hb : b.Sends p q) :
    (ha.add hb).mor = ha.mor + hb.mor :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

theorem mor_neg (ha : a.Sends p q) : ha.neg.mor = -ha.mor :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

theorem mor_mul (ha : a.Sends q r) (hb : b.Sends p q) :
    (ha.mul hb).mor = hb.mor ≫ₐ ha.mor :=
  Mor.ext fun _ => (g.incl_injective _) (by simp)

end Sends

namespace Shifts

variable {s t : P} [AddCommMonoid P]

theorem sends (h : a.Shifts s) (hp : p + s ≤ q) : a.Sends p q :=
  (h p).mono hp

theorem mono [IsOrderedAddMonoid P] (h : a.Shifts s) (hst : s ≤ t) : a.Shifts t :=
  fun _ => h.sends (add_le_add le_rfl hst)

theorem zero : (0 : g.Actor).Shifts s := fun _ => .zero

theorem one : (1 : g.Actor).Shifts 0 := fun _ => by rw [add_zero]; exact .one

theorem add (ha : a.Shifts s) (hb : b.Shifts s) : (a + b).Shifts s :=
  fun p => (ha p).add (hb p)

theorem neg (ha : a.Shifts s) : (-a).Shifts s := fun p => (ha p).neg

theorem sum {ι : Type*} {u : Finset ι} {a : ι → g.Actor}
    (h : ∀ i ∈ u, (a i).Shifts s) : (∑ i ∈ u, a i).Shifts s :=
  fun _ => .sum fun _ hi => h _ hi _

theorem mul (ha : a.Shifts s) (hb : b.Shifts t) : (a * b).Shifts (s + t) := by
  intro p
  rw [add_comm s, ← add_assoc]
  exact (ha _).mul (hb _)

end Shifts
end Actor

variable [AddCommMonoid P] [IsOrderedAddMonoid P]

/-- Actors admitting a uniform bound on shifts form a subring. -/
def bounded : Subring g.Actor where
  carrier := {a | ∃ s, a.Shifts s}
  zero_mem' := ⟨0, .zero⟩
  add_mem' := by
    rintro _ _ ⟨s, ha⟩ ⟨t, hb⟩
    exact ⟨s ⊔ t, .add (ha.mono le_sup_left) (hb.mono le_sup_right)⟩
  neg_mem' := by
    rintro _ ⟨s, ha⟩
    exact ⟨s, ha.neg⟩
  one_mem' := ⟨0, .one⟩
  mul_mem' := by
    rintro _ _ ⟨s, ha⟩ ⟨t, hb⟩
    exact ⟨s + t, ha.mul hb⟩

theorem mem_bounded {a} : a ∈ g.bounded ↔ ∃ s, a.Shifts s := Iff.rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Grid
