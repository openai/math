module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.JetRank
import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.OrbitInputs
import OAI.AlgebraicGeometry.ZilberPink.Jet.Field.Conclusion

/-!
# Jet rank

Main result of Jet.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jet

open Nonstandard Period

theorem rank : ∀ᵂ M, ∀ [AutWorld M] [Grid.BandRules M] (X : InternalSystem),
    ☆(X.X.Good) → LimitedSize X → Availability.Available X → Rank X := by
  eventually M =>
  intro _ _ X
  exact ‡FieldMotion.day (by apply ‡FieldMotion.mail) X

theorem task : DegreeEstimates.JetRankEstimate := rank

end OAI.AlgebraicGeometry.ZilberPink.Jet
