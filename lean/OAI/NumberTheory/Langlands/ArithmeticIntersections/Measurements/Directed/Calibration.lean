module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.System
public import OAI.Probability.Langlands.Capped
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.SingularNumbers

/-!
# Directed price calibration

Paper 1 measurements:D:prices(5). Heat formulas on generic and local singular
numbers. Colors scale Harder–Narasimhan flags on the generic side (0 gives
the zero score), ignored on the local side. Units: all singular numbers here
in original arithmetic units; multiply by r in pricing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open scoped Ac NNReal
open MeasureTheory
open Arith
open Tensor (Format)

/-- Heat formula for one arrow. Includes finiteness and upper support condition. -/
structure Price.Heated {C : Ac.{0}} [Tensor C] {H : Type}
    (p : Price C H) (r : ℝ) (c d : ℝ≥0) {X Y : C} (f : Mor X Y) (μ : Measure ℝ) : Prop where
  capped : Capped μ
  cost {s t : ℝ} (h : s ≤ t) :
    p.cost (.leaf X s c) (.leaf Y t d) f = (↑r : WithBot ℝ) * thermal μ ((t-s)/r)

variable {R : Arith} [SlopeTensor R] [Coherent R]
  {W : Set R.Place} [∀ v : W, v.val.Central] {N : Type}

/-- Calibration on arithmetic arrows. -/
structure System.Calibration (p : System W N) (r : ℝ) : Prop where
  gen {X Y : R.boundCat W} (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
      (c d : ℝ≥0) (f : Mor X Y) :
    p.gen.Heated r c d f
      (singLaw ((Bundle.hn X).scale c) ((Bundle.hn Y).scale d) f.1)
  loc (v : W) (w : p.world v) {X Y : v.val.L}
      (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
      (c d : ℝ≥0) (f : Mor X Y) :
    (p.loc v w).Heated r c d f (v.val.singLaw ((p.world v).eval w) f)

/-- Arithmetic directed price theorem target (for a given set of places and book).
Uses slope-color and small-leg tag formulation.
-/
def HasPrices (W : Set R.Place) [∀ v : W, v.val.Central] (N : Type) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ p : System W N, p.Law r ∧ p.Calibration r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
