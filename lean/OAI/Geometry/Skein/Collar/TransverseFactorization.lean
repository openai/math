import OAI.Geometry.Skein.Collar.CupsAndCaps
import OAI.Geometry.Skein.EnhancedSewing.SplitPlacements

/-!
The transverse factorization condition expresses the value of a closed movie as the composite of two
seam closures.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray EnhancedSewing PhasedTangle
open SeamAction Cylinder CylinderReparam

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}
variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {p q r : SurfacePoints h Y}
open Skein BallGerm CylinderMovie CupCap OAI.CategoryTheory.DG.BarGluing
namespace MovieEvaluation

variable {K : BallOperations} [HasMovieOperations]

variable {w : PhasedSite h} {σ : EnhancedSewing.Seam w Y} (c : σ.Split)
variable {T : MovieEvaluation K E}

def HasTransverseEvaluation (T : MovieEvaluation K E) (c : σ.Split) :=
  ∀ {p q : SurfacePoints h Y} (x : MarkedObject E (c.cutColor p p))
    (y : MarkedObject E (c.cutColor q q))
    (P : WireMovie K
      (x.one (c.closeOperation p)).wire (y.one (c.closeOperation q)).wire),
    ∃ (a : MarkedObject E (intervalColor p q)) (m : MarkedObject E (c.cutColor q p))
      (f : WireMovie K x.wire (a.two (c.insertLeft p q) m).wire)
      (g : WireMovie K (a.two (c.insertRight p q) m).wire y.wire),
      f.val.labeledGerms = [] ∧
      T.evaluatedArrow (x.one (c.closeOperation p)) (y.one (c.closeOperation q)) P =
        (T.evaluatedArrow (x.one (c.closeOperation p))
          ((a.two (c.insertLeft p q) m).one (c.closeOperation p))
          (mapWire (c.closeOperation p).uno f)).compTotal
          (T.evaluatedArrow ((a.two (c.insertRight p q) m).one (c.closeOperation q))
            (y.one (c.closeOperation q))
            (mapWire (c.closeOperation q).uno g))

end MovieEvaluation

end

end OAI.Geometry.Skein.Collar
