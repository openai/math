module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.SeedBoundary
public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
import all OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyLogarithm

/-!
# Turn logarithm
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace BoundaryVariation

open Groups

variable [Tangent.Current] {b : NearbyMark B} {V : PeriodVariation B n}
    (c : BoundaryVariation b V)

lemma nil_nc : IsNilpotent c.nc := c.nil.map (algebraMap ℚ ℂ).mapMatrix

lemma exp_nc : NormedSpace.exp c.nc =
    (turn b V.toArithmeticSystem).val.map (algebraMap ℚ ℂ) := c.exp

lemma nilExp_N : nilExp c.N = turn b V.toArithmeticSystem := by
  have f : Function.Injective (GeneralLinearGroup.map (n := n) (algebraMap ℚ ℂ)) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ ℂ).injective)
  apply f
  rw [← nilExp_map]
  exact Units.ext ((OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy.exp_eq_nil c.nil_nc).symm.trans c.exp_nc)

lemma nilLog_turn : nilLog (turn b V.toArithmeticSystem) = c.N := by
  rw [← c.nilExp_N, nilLog_nilExp c.nil]

end BoundaryVariation

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
