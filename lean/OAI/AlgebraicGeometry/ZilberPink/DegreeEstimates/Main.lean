module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Extraction
public import OAI.AlgebraicGeometry.ZilberPink.Availability.GenerationCriterion

/-!
# DegreeEstimates top output
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

def PeriodEstimates [Tangent.Current] : Prop :=
  ∀ R : Predicate, Stable R → Availability.Builds R →
    ∀ T : Tile, T.Spec → Ready (Native R) T → Extracts T

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
