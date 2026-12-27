module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Box
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
Some helper lemmas on factoring networks through computations.

* `Easy.bind`: feed a computed value to a second kernel.
* `Sim.localize`: pull back along local computations on a full box.
* `Sim.send`: pull back along adding a shifted set of bits.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

open scoped Classical
open Fintype (card)

variable {α β γ : Type} [View α] [View β] [View γ] {a b c : ℕ}

namespace Easy

lemma graph [Fintype α] [DecidableEq β] {x : α → ℚ} (h : Easy a x)
    {u : α → β} (r : Runs b u) :
    Easy (a+b) (fun t : α × β ↦ if u t.1 = t.2 then x t.1 else 0) := by
  have := h.map_runs (Reads.both r)
  convert this using 1
  ext ⟨p,q⟩
  simp [ite_and]

lemma bind [Fintype α] [Fintype β]
    {x : α → ℚ} (h : Easy a x)
    {y : β × γ → ℚ} (k : Easy b y)
    {u : α → β} (r : Runs c u) :
    Easy (a+c+b) (fun t : α × γ ↦ x t.1 * y (u t.1,t.2)) := by
  have h₁ := (h.graph r).tensor k
  have h₂ : Easy (a+c+b) (fun t : (α × γ) × β ↦
      (if u t.1.1 = t.2 then x t.1.1 else 0) * y (t.2,t.1.2)) :=
    h₁.pull
      ((Wired.id.fst.fst.pair Wired.id.snd).pair (Wired.id.snd.pair Wired.id.fst.snd))
      ((Wired.id.fst.fst.pair Wired.id.snd.snd).pair Wired.id.fst.snd) (fun _ ↦ rfl)
  simpa [ite_mul] using h₂.sum_right

end Easy

namespace Sim

variable {L : Type} [AddMonoid L] [Masks L] [Fintype L]

lemma box (h : Box a α) : Sim a (fun _ : L → α ↦ 1) := by
  simpa using Sim.of_easy (L := L) h.easy

lemma localize [Fintype α] [Fintype β]
    {x : (L → β) → ℚ} (h : Sim a x)
    (full : Box b α) {u : α → β} (r : Runs c u) :
    Sim (a + b + c) (fun z ↦ x (fun l ↦ u (z l))) := by
  have g := of_easy (L := L) (full.easy.graph r)
  have g' : Sim (b+c) (fun z : L → α × β ↦
      if (fun l ↦ u (z l).1) = (fun l ↦ (z l).2) then 1 else 0) := by
    convert g using 1
    funext z
    simp [funext_iff,Fintype.prod_boole]
  have t := (g'.join h Wired.id.snd).sum_right
  simpa [ite_mul,add_comm (b+c),← add_assoc] using t

lemma send {P B : Type} [Fintype P] [Fintype B]
    {x : (L → α × (P → B → Bool)) → ℚ} (h : Sim a x)
    {u : α → P → B → Bool} (w : Wired u) (shift : P → L) :
    Sim (a + card P * card B) (fun z ↦ x (fun l ↦
      (z l, fun p ↦ u (z (l + shift p)) p))) := by
  have t := (h.glue (fun i : P × B ↦ shift i.1)
    (u := fun i z ↦ u z.1 i.1 i.2) (v := fun i z ↦ z.2 i.1 i.2)
    (fun i ↦ (((w.comp Wired.id.fst).app i.1).app i.2))
    (fun i ↦ ((Wired.id.snd.app i.1).app i.2))).sum_right
  rw [← Fintype.card_prod]
  convert t using 1
  funext z
  symm
  rw [Fintype.sum_eq_single (fun l p ↦ u (z (l + shift p)) p)]
  · exact _root_.ite_eq_left (by intros; rfl)
  · intro y ne
    exact _root_.ite_eq_right (fun he ↦ ne <| by
      funext l p b
      exact (he (p,b) l).symm)

end Sim
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
