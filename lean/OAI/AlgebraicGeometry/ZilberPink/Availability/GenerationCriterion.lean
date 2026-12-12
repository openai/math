module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Generation
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Predicate

/-! # Predicate criterion for the build condition -/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Period Nonstandard

def Builds [Tangent.Current] (R : DegreeEstimates.Predicate) : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] (X : InternalSystem),
    ☆X.X.Good → LimitedSize X → R X → Build X

end OAI.AlgebraicGeometry.ZilberPink.Availability
