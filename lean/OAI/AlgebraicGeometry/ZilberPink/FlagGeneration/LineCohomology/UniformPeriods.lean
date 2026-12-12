module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.PeriodConditions
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.CostConditions

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# First periods in series

 Our version of Zilber–Pink §G constructing
seed systems: see FlagGeneration.LineCohomology plans.
This is the interface to CurveDetection, supplying the first-cohomology PeriodVariation:
analytic and algebraic dR study with weight and width, and
economic bounds, once geometry, coefficients, and the Betti
arithmetic extension are provided.

We phrase as a uniform statement in native series, with
*fixed* underlying family of curves.
-/

open Matrix Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}

open OAI.NumberTheory.Transcendence.Groups (FI)
open HodgeMetric GrowthBounds

variable {G : Geometry B} {n : ℕ → FI}

/-- UniformCost assumptions on input series: affordability of algebraic
data, upper bounds on coefficient comparison on smooth semialgebraic
placements, and costs of Betti shifts. -/
structure BoundedSeries (T : ∀ m, Line G (n m)) : Prop where
  prices : BoundExists fun t => ∀ m,
    let K := (T m).K
    WithinBound ⟨m,.two⟩
      (Fintype.card (n m), (T m).V.grade, (T m).V.w, K.δ, K.S, K.T, K.num, K.Q.val) t
  upper (p : Placement G.H) (g : Coefficients.Growth p.X) :
    g.marks p.f → BoundExists fun t => ∀ m x,
      WithinBound ⟨m,g.base x,g.two x⟩ ((T m).V.P (p.f x)).val t
  shifts (s t h) : BoundExists fun u => ∀ m,
    WithinBound ⟨m,.two⟩ ((T m).X.shift s t h).val u
  ext_shifts (s t h) : BoundExists fun u => ∀ m,
    WithinBound ⟨m,.two⟩ ((T m).L.shift s t h).val u

class Rules : Prop where
  rise {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {G : Geometry B} (M : G.Choice) {n : ℕ → FI}
    (T : ∀ m, Line G (n m)) :
    G.Good → M.Good → (∀ m, (T m).Good M) → BoundedSeries T →
      ∃ W : ∀ m, PeriodVariation B (G.Index (n m)),
        (∀ m, (T m).SweepEstimates M (W m)) ∧
          GeometricDetection.UniformCost (n := fun m => .of (G.Index (n m))) W
