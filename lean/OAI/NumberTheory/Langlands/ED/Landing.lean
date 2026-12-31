module

public import OAI.NumberTheory.Langlands.ED.RelDiagram
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Rel

/-!
# Recovering bundle diagrams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections Arith

variable [Division]
variable {d : Type} [Fintype d]
variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

/-- Recovery of a diagram of bundles from relational diagrams, with specified
comparison isomorphisms. Requires recovery for every arrow (all widths). -/
structure Landing (p : Passage U R S) (X : ∀ i, RelDiagram d (R i)) (A : Diagram d S.B) where
  bridge : ∀ W, Bridge p (fun i => X i W) (A W)
  lifts {W V} (f : Division.Arrow W V) :
    (bridge W).Lifts (bridge V) (fun i => (X i).rel f) (A.map f)

/-- Recovery, as a property. -/
def Lands (p : Passage U R S) (X : ∀ i, RelDiagram d (R i)) (A : Diagram d S.B) : Prop :=
  Nonempty (Landing p X A)

end OAI.NumberTheory.Langlands.ED
