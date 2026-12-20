module
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Cut

/-!
# Shingles

A shingle is the sum of meets of two oppositely ordered chains
(one on a finite grid). We give a local characterization using
meets *and joins*, then a valuation by telescoping.

Given a descending ladder X within sector S and ascending Y,
a cut is such a sum iff it lies in S and at each grade t
it is between X(t) ∩ Y(t) and X(t+) + Y(t).
(The reverse direction doesn't require Y ascending.)

In external product applications, X and Y are cylinders over
the two factors, so the meets and joins considered are precisely
the elementary rectangles and crosses. This makes the characterization
especially useful for specialization or pullback, where these have
particularly good behavior.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Ridge
open Sheet

variable {C : Sheet}

structure Shingle (G : Finset ℝ) (S : C.Cut) (X Y : ℝ → C.Cut) (F : C.Cut) : Prop where
  ladder : Ladder S X
  grid : OnGrid G X
  top : F ≤ S
  lower (t) : X t ⊓ Y t ≤ F
  upper (t) : F ≤ after X t ⊔ Y t

namespace Shingle
variable {G : Finset ℝ} {S : C.Cut} {X Y : ℝ → C.Cut} {F : C.Cut}
variable (h : Shingle G S X Y F)

include h

theorem grade (t) :
    X t ⊓ F = (X t ⊓ Y t) ⊔ (after X t ⊓ F) := by
  have e : X t ⊓ Y t ≤ F := h.lower t
  rw [← sup_inf_assoc_of_le _ e, sup_comm, inf_comm (X t) (Y t),
    ← sup_inf_assoc_of_le _ (h.ladder.after_le t), inf_comm _ (X t), inf_assoc,
    inf_of_le_right (h.upper t)]

theorem eq : F = G.sup (fun t => X t ⊓ Y t) := by
  classical
  apply le_antisymm _ (Finset.sup_le fun t _ => h.lower t)
  let Z := G.sup (fun t => X t ⊓ Y t)
  let k (A : C.Cut) : ℝ := if A ⊓ F ≤ Z then 0 else 1
  have m (t) (ht : t ∈ G) : k (X t) - k (after X t) = 0 := by
    simp [k, h.grade t, show X t ⊓ Y t ≤ Z from Finset.le_sup (f := fun t => X t ⊓ Y t) ht]
  by_contra e
  change ¬ F ≤ Z at e
  have := h.grid.telescope h.ladder.full h.ladder.nil k
  rw [Finset.sum_eq_zero m] at this
  simp [k, inf_of_le_right h.top, e] at this

theorem charge (q : C.Charge) :
    q F = ∑ t ∈ G, (q (X t ⊓ Y t) - q (after X t ⊓ Y t)) := by
  convert! (h.grid.telescope h.ladder.full h.ladder.nil (fun A => q (A ⊓ F))).symm using 1
  · simp [inf_of_le_right h.top]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e := q.val (X t ⊓ Y t) (after X t ⊓ F)
  rw [← h.grade, inf_comm _ (_ ⊓ F), inf_assoc, inf_of_le_right (h.lower t),
    ← inf_assoc, inf_of_le_left (h.ladder.after_le t)] at e
  linear_combination -e

omit h in
theorem build (l : Ladder S X) (g : OnGrid G X) (m : Monotone Y) :
    Shingle G S X Y (G.sup fun t => X t ⊓ Y t) where
  ladder := l
  grid := g
  top := Finset.sup_le fun t _ => inf_le_left.trans (l.le t)
  lower t := by
    by_cases e : X t = ⊥
    · simp [e]
    obtain ⟨u,hu,lt,e⟩ := g.pick l.nil e
    exact (inf_le_inf e.le (m lt)).trans (Finset.le_sup (f := fun t => X t ⊓ Y t) hu)
  upper t := Finset.sup_le fun u _ => by
    rcases le_or_gt u t with le|lt
    · exact inf_le_right.trans ((m le).trans le_sup_right)
    · exact inf_le_left.trans ((l.le_after lt).trans le_sup_left)

end Shingle
end OAI.NumberTheory.BSD.RADCOM.C14.Ridge
