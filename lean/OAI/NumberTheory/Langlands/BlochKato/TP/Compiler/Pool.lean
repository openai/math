module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Driver and passenger pools

For accumulating the finite set of atoms needed to compile a script.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler

/-- A pool consists of drivers, and a further finset to add as passengers. -/
abbrev Pool (R : Type*) := Finset R × Finset R

namespace Pool

variable {R : Type*}

open Classical in
def actors (p : Pool R) : Finset R :=
  p.1 ∪ p.2

open Classical in
lemma mem_actors {p : Pool R} {x : R} :
    x ∈ p.actors ↔ x ∈ p.1 ∨ x ∈ p.2 := Finset.mem_union

lemma driver {p : Pool R} {x : R} (h : x ∈ p.1) : x ∈ p.actors :=
  mem_actors.mpr (.inl h)

lemma passenger_mem {p : Pool R} {x : R} (h : x ∈ p.2) : x ∈ p.actors :=
  mem_actors.mpr (.inr h)

abbrev Atom (p : Pool R) := {x : R // x ∈ p.actors}

open Classical in
def passenger (p : Pool R) (a : p.Atom) : Bool :=
  if (a : R) ∈ p.1 then false else true

lemma driver_iff {p : Pool R} {a : p.Atom} :
    p.passenger a = false ↔ (a : R) ∈ p.1 := by simp [passenger]

lemma driver_card (p : Pool R) : Nat.card {a // p.passenger a = false} ≤ p.1.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun a => ⟨a.1.1,driver_iff.mp a.2⟩)
    (fun _ _ h => by
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))

lemma passenger_card (p : Pool R) : Nat.card {a // p.passenger a = true} ≤ p.2.card := by
  have aux {a : p.Atom} (ha : p.passenger a = true) : (a : R) ∈ p.2 :=
    (mem_actors.mp a.property).resolve_left (fun h => (by decide : true ≠ false)
      (ha.symm.trans (driver_iff.mpr h)))
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective (fun a => ⟨a.1.1,aux a.2⟩)
    (fun _ _ h => by
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))

/-- Within cost and using acceptable atoms we can ensure the demand
on any final pool. -/
def Can (Ok : R → Prop) (cost : ℝ × ℝ) (P : Pool R → Prop) : Prop :=
  ∃ p : Pool R, (∀ x ∈ p.actors, Ok x) ∧
    p.1.card ≤ cost.1 ∧ p.2.card ≤ cost.2 ∧
    ∀ q ≥ p, P q

namespace Can

variable {Ok : R → Prop} {u v : ℝ × ℝ} {P Q : Pool R → Prop}

lemma mono (h : Can Ok u P) (hle : u ≤ v) : Can Ok v P := by
  obtain ⟨p,ok,d,c,get⟩ := h
  exact ⟨p,ok,d.trans hle.1,c.trans hle.2,get⟩

lemma free (hu : 0 ≤ u) (h : ∀ p, P p) : Can Ok u P :=
  ⟨(∅,∅),by simp [mem_actors],by simpa using hu.1,by simpa using hu.2,fun _ _ => h _⟩

lemma imp (h : Can Ok u P) (k : ∀ p, P p → Q p) : Can Ok u Q := by
  obtain ⟨p,ok,d,c,get⟩ := h
  exact ⟨p,ok,d,c,fun q hq => k q (get q hq)⟩

lemma and (h : Can Ok u P) (k : Can Ok v Q) :
    Can Ok (u+v) (fun p => P p ∧ Q p) := by
  classical
  obtain ⟨p,op,d,c,get⟩ := h
  obtain ⟨q,oq,e,b,gq⟩ := k
  refine ⟨p ⊔ q,?_,?_,?_,fun r hr =>
    ⟨get r (le_sup_left.trans hr),gq r (le_sup_right.trans hr)⟩⟩
  · intro x hx
    rcases mem_actors.mp hx with hx | hx
    · exact (Finset.mem_union.mp hx).elim (fun h => op x (driver h)) (fun h => oq x (driver h))
    · exact (Finset.mem_union.mp hx).elim (fun h => op x (passenger_mem h)) (fun h => oq x (passenger_mem h))
  · refine le_trans ?_ (add_le_add d e)
    exact_mod_cast Finset.card_union_le ..
  · refine le_trans ?_ (add_le_add c b)
    exact_mod_cast Finset.card_union_le ..

lemma all {ι : Type*} {S : Finset ι} {F : ι → Pool R → Prop}
    (h : ∀ i ∈ S, Can Ok u (F i)) :
    Can Ok (S.card • u) (fun p => ∀ i ∈ S, F i p) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,zero_smul]
    exact free le_rfl (by simp)
  | @insert i S hi ih =>
    simp_rw [Finset.forall_mem_insert] at h ⊢
    rw [Finset.card_insert_of_notMem hi,add_comm S.card,add_nsmul,one_nsmul]
    exact h.1.and (ih h.2)

lemma drivers {S : Finset R} (hs : ∀ x ∈ S, Ok x)
    (hc : S.card ≤ u.1) (hu : 0 ≤ u.2) :
    Can Ok u (fun p => S ⊆ p.1) :=
  ⟨(S,∅),by simpa [mem_actors],hc,by simpa,fun _ h => h.1⟩

lemma passengers {S : Finset R} (hs : ∀ x ∈ S, Ok x)
    (hc : S.card ≤ u.2) (hu : 0 ≤ u.1) :
    Can Ok u (fun p => S ⊆ p.actors) :=
  ⟨(∅,S),by simpa [mem_actors],by simpa,hc,
    fun _ h _ hx => passenger_mem (h.2 hx)⟩

end Can
end Pool
end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler
