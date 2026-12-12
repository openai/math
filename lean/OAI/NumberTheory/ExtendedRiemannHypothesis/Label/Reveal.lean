module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Convexity
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.Cell
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LocalCost

/-!
# Reveal from a region

Specialize `cost_reveal` to the plane with holdings, then
to centered contexts. We state bounds using the width of
the affected cell (rather than a particular finite site set).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Price

open scoped Classical

variable {E K : Type} [Finite E] [Field K]

lemma center_copies_width {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (E : Type) [Finite E] (s : Finset Plane) :
    p.center (View.copies s (id : E → E)) = (Cell.hull s).width * Real.log (Nat.card E) := by
  rw [center_copies, Cell.width_hull]

variable (p : PlanePrice (trivAV K))

lemma cost_reveal_width {X : Type} [Finite X] [Nonempty X]
    (V : View Plane E) (T : E → K) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.HoldsOn U x) :
    p.cost (V ⊔ View.copies s x) T ≤
      p.cost V T + ↑(((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X)) := by
  have ha : V.HoldsOn (insert 0 U.vertices : Finset Plane) x := by
    refine hx.subset ?_
    rw [Finset.coe_insert]
    exact Set.insert_subset U.zero_mem U.vertices_subset
  have h := p.cost_reveal (V ⊔ View.copies (insert 0 U.vertices) x) T x
    (insert 0 U.vertices) s (Finset.insert_nonempty ..)
    (fun _ hz => (View.has_copies hz x).mono le_sup_right)
  have hu : Cell.hull (U.vertices ∪ s) = U ⊔ Cell.hull s := by
    rw [Cell.hull_eq_sup, Finset.sup_union, ← Cell.hull_eq_sup, Cell.hull_vertices,
      ← Cell.hull_eq_sup]
  rw [p.cost_sup_copies T ha, Finset.insert_union,
    ← Cell.width_hull, hu, ← Cell.width_hull, Cell.hull_vertices] at h
  exact le_trans (p.cost_mono (sup_le_sup_right le_sup_left _) T) h

variable [Nonempty E]

lemma center_reveal_width {X : Type} [Finite X]
    (V : View Plane E) (x : E → X)
    (U : Cell) (s : Finset Plane) (hx : V.center.HoldsOn U x) :
    p.center (V ⊔ View.copies s x) ≤
      p.center V + ((U ⊔ Cell.hull s).width - U.width) * Real.log (Nat.card X) := by
  have : Nonempty X := ⟨x Classical.ofNonempty⟩
  rw [← WithBot.coe_le_coe, WithBot.coe_add, coe_center, coe_center, View.center_sup_left]
  exact p.cost_reveal_width V.center 1 x U s hx

lemma center_reveal_many {ι : Type*} [Fintype ι] {X : ι → Type} [∀ i, Finite (X i)]
    (V : View Plane E) (x : ∀ i, E → X i)
    (U : ι → Cell) (s : ι → Finset Plane) (hx : ∀ i, V.center.HoldsOn (U i) (x i)) :
    p.center (V ⊔ View.join fun i => View.copies (s i) (x i)) ≤
      p.center V +
        ∑ i, ((U i ⊔ Cell.hull (s i)).width - (U i).width) * Real.log (Nat.card (X i)) := by
  rw [View.join_eq_sup]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sup_insert, sup_comm (View.copies _ _), ← sup_assoc,
      Finset.sum_insert hi, add_comm _ (∑ _ ∈ _, _), ← add_assoc]
    exact (p.center_reveal_width _ (x i) (U i) (s i)
      ((hx i).mono (View.center_mono le_sup_left))).trans (add_le_add_left ih _)

end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
