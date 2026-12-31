module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Leg.SkyTranspose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Actual

/-!
# Supplying the AF last-cut witness

The centered launch sequence has exact-static ends. Late in the sequence,
we can use an actual core as the center of the singular AF comparison and
prepare a particular quiet past and fold. This assigns it a true AF last
cut, to which we can compare cuts during insertion of this seed in a
reflecting experiment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star

set_option autoImplicit false

@[expose] public section

open Filter

/-- The actual cores come with AF legs and genuine final cuts. -/
class Issuer [ECore] [Run] [Chambers] [EmitterStart] [Closed.Passage] [Folds] : Prop where
  ev : ∀ᶠ n in atTop, ∃ (leg : Leg) (mass : ℝ),
    leg.Valid afOrder ∧ leg.Match (actual n) mass ∧ leg.HasCut ∧ leg.Transposes (Run.d n)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star
