module

public import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcCertification
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.RealizationCost
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.JumpData
public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Predicate

/-!
# Realization with a uniform gauge exponent
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags

open Period Availability Nonstandard Transport

variable [Tangent.Current]
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]

section
variable (S : Scale) [Giant S.k]

def gaugeCost : InductionSystem.Tariff S.dust where
  x := rootK S.k
  le := rootK_ge_one _
  cost d := Cost S.k d
  add _ := inferInstance
  one := inferInstance
  mono h := BoundLE.cost (by exact_mod_cast h)
  mul d e := by rw [Nat.cast_add]; infer_instance
  absorb _ := inferInstance

abbrev gaugeExponent (c : DiscChoices S) : RealizationRules S.diagram := (mill S).realizationRules (gaugeCost S) c.millRules

end

def UniformRealization (X : InternalSystem) (d : ℕ) : Prop :=
  ∀ (S : Scale) [Giant S.k] (c : DiscChoices S) (g : JumpContext S X),
    RealizableFamily (gaugeExponent S c) g.low d g.root

-- Avoid implicit inclusion of the world above.
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
open Availability Nonstandard

def RealizableData [Tangent.Current] : DegreeEstimates.Predicate :=
  fun {M} _ X => ∀ [AutWorld M] [TwoAdic M], ∃ d, UniformRealization X d

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization
