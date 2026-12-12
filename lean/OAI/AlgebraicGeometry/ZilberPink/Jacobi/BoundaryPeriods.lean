module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.AtomPeriods
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Generation
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data

/-!
# BoundaryPeriods interface
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

variable [DomainLaws] [PureDomainLaws] {s : System} {J : PointedDomain} {S B : Flank s}
  (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
  (sng : JacobiPresentation s J S B) (k : GeometricPeriods B)

open Period DegreeEstimates FlagGeneration.CurveDetection Arith.Local

variable {E sng k} [HodgeRealization] (r : Scene E sng k)
  (c : IntegralCoordinates sng.toScore) (t : Tune r c)

/-- Raw arithmetic panel. -/
structure BoundaryPeriods where
  V : Panel 2 r.X.H c.t
  f : C(r.X.H.Mark,J.dom)
  loc (x) : sng.π (f x) = r.j (r.X.H.loc x)
  fiber (x) : V.fiber x = c.toRateQuotient.fiber (f x)
  period (x) : (V.P x).val = (r.spot (loc x)).play.period c.toRateQuotient t.cut
  four : LevelFour V.toArithmeticSystem

  g (x y : r.X.H.Mark) (w : r.X.H.Route (r.X.H.loc x) (r.X.H.loc y)) : J.P
  tr (x y w) : Purity.dyad (V.tr x y w) = c.T.rep (g x y w)
  scale (x y w) : sng.n ≠ 1 → (sng.m (g x y w)).val = stdEmb 2 (r.X.H.chi 2 w).val

  escapes (x : r.X.H.Mark) (F : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ F)
    (h : ∀ a, r.X.H.loc x a ∈ F) (u : ℂˣ →* S.P) (test : Purity.Test u) :
    ∃ σ hσ, ¬ Purity.Extends u (sng.p (g x x (Purity.loop h σ hσ)))

/-- Finishing module: any successful anchored recital yields the
instrument on some (possibly smaller) chart. -/
class Finish [Tangent.Current] : Prop where
  finish (Q : Qualification) (start : GenerationCriterion Q)
    {s : System} {J : PointedDomain} {S B : Flank s}
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {sng : JacobiPresentation s J S B} {k : GeometricPeriods B}
    {r : Scene E sng k} {c : IntegralCoordinates sng.toScore} {t : Tune r c}
    (a : BoundaryPeriods r c t) (anchor : Anchor a.V) :
    ∃ (i : FI) (X : AffineSystem i),
      X.Good ∧ (sng.n ≠ 1 → X.HasTate) ∧ Q X ∧ Purity X ∧ ∃ e, PeriodChartLaws sng.π X e

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
