module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.Conclusion
public import OAI.AlgebraicGeometry.ZilberPink.Availability.Generation
public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedSize

/-!
# Build to availability service

Part of the availability objective (this + ArcCertification).
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open Period Nonstandard

abbrev GenerationImpliesAvailability [Tangent.Current] : Prop :=
  ∀ᵂ M, ∀ [AutWorld M] [Grid.BandRules M] (X : InternalSystem),
    ☆X.X.Good → LimitedSize X → Build X → Available X

end OAI.AlgebraicGeometry.ZilberPink.Availability
