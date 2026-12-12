import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions
import OAI.Geometry.Skein.WeightedTangle.Crossing.StandardPosition
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
The triangle condition for a local crossing specializes to the standard paths on either side of the
double point.
-/

namespace OAI.Geometry.Skein.WeightedTangle.OrdinaryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle Crossing

variable {M : Manifold.Collars.CollaredPiece 2}

abbrev tangleCategory (A : OrdinaryTheory) {s : WeightedTangle.Boundary M}
    (x : DecoratedTangle s) :=
  A.interpretation.category (Site.weightZero s ⟨x⟩)

abbrev tangleObj (A : OrdinaryTheory) {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    A.tangleCategory x :=
  A.interpretation.eval (ClosedTerm.weightZero A.labels x)

def CrossingTriangles (A : OrdinaryTheory) : Prop :=
  ∀ {I : Type} [Finite I] (r : Bool → EndpointConfig I), (∀ t, (r t).InStandardPosition) →
    ∀ {k} {a b i : DecoratedTangle (Crossing.boundary r)}, CrossingTriple I k a b i →
    (A.tangleCategory a).AdmitsCrossing (A.tangleObj a) (A.tangleObj b) (A.tangleObj i)

theorem CrossingTriangles.standardCrossing {A : OrdinaryTheory} (h : A.CrossingTriangles)
    (e d : Offset) (n : e.val < 0) (p : 0 < d.val) :
    (A.tangleCategory straight).AdmitsCrossing (A.tangleObj
        (underlyingCrossing standardFraming e n.ne)) (A.tangleObj
        (underlyingCrossing standardFraming d p.ne'))
      (A.tangleObj straight) :=
  h _ endpoints_ready (crossingTriple_standardFraming _ _ n p)

end

end OAI.Geometry.Skein.WeightedTangle.OrdinaryTheory
