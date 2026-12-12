module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Boundary.Data
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Basic

/-!
# Moderate growth inputs
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
open scoped Flank
open PeriodBounds.MarkedSystems

class GrowthCriterion [DomainLaws] [PureDomainLaws] : Prop where
  interior {s : System} {B : Flank s} {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {k : GeometricPeriods B} (L : Leaf E k)
    (f : L.V.H.Mark → B.dom) (c : Continuous f)
    (h : ∀ x, B.π (f x) = L.big (L.V.H.loc x)) (P : L.V.H.Mark → GL B.P.n ℂ)
    (e : ∀ x, (P x).val = k.P.e (f x)) :
    Coefficients.Moderate P
  shore {s : System} {J : PointedDomain} {S B : Flank s} {E : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ E] {sng : JacobiPresentation s J S B} {k : GeometricPeriods B}
    (r : Scene E sng k) (f : r.X.H.Mark → J.dom) (c : Continuous f)
    (h : ∀ x, sng.π (f x) = r.j (r.X.H.loc x)) :
    Coefficients.Moderate (fun x => (r.spot (h x)).play.P)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
