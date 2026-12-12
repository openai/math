module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Read.Certificates
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Cell

/-!
# Copies on a polytope give free knowledge
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {E : Type} {V : View Plane E} {q : ℕ} {G : Type} [AddCommGroup G] {x : E → G}

/-- The polytope of available copies gives a profile for free reading. -/
theorem HoldsOn.knows {U : Cell} (hx : V.center.HoldsOn U x) :
    V.Knows q x U.support := by
  refine .of_holds U.vertices (fun _ ha => hx _ (U.vertices_subset ha)) fun P => .inr ?_
  rw [U.support_eq]
  exact (Finset.le_sup'_iff _).mp le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.View
