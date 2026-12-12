module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Coeff
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Sector.Rate
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.View.Push

/-!
# Price dominance implies pressure dominance

A price comparison on ordinary tensors over a common source coefficient ring,
as in reduction/specialization, lifts to the possibly infinite arrays of
Bose systems.
-/

public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

attribute [local implicit_reducible] map

open OAI.NumberTheory.Transcendence.Tensor Graded

variable {R K K' L X : Type} [CommRing R] [Field K] [Field K'] [Finite L] [Finite X]
  (T : Bose R L X)

/-- The cost in a sector is a price on the image of an ordinary tensor
over the coefficient ring. -/
lemma sector_cost (P : Pricing R K) (t : ℝ) (w : BoseWeight R L X)
    (n : ℕ) (d : Deg X T.I) :
    let a := T.graded t w
    let b := (T.map P.map).graded t (BoseWeight.map P.map w)
    b.cost P.price n d =
      P.price.val (a.sectorView n d).layout (P.map ∘ (a.sectorView n d).expand (a.sector n d)) := by
  intro a b
  have h : b.sector n d = P.map ∘ a.sector n d :=
    funext (sector_map a b P.map (graded_map_coeff T t P.map w))
  rw [cost, h, Price.cost, View.expand_hom]
  rfl

variable (P : Pricing R K) (Q : Pricing R K') (t : ℝ)
  (h : ∀ {Y : Type} [Finite Y] (A : Layout Plane Y) (x : Y → R),
    P.price.val A (P.map ∘ x) ≤ Q.price.val A (Q.map ∘ x))

include h

lemma press_le_withWeight (w : BoseWeight R L X) :
    T.press P t (BoseWeight.map P.map w) ≤ T.press Q t (BoseWeight.map Q.map w) := by
  unfold press
  refine pressure_le_of_cost_le rfl fun n _ d => ?_
  exact (sector_cost T P t w n d).trans_le ((h _ _).trans_eq (sector_cost T Q t w n d).symm)

/-- Pressure comparison by price comparison over the source ring. -/
lemma press_le : T.press P t ≤ T.press Q t := by
  simpa only [map_one] using press_le_withWeight T P Q t h 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
