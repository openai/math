import OAI.Geometry.ExoticSphere.Pages.ParallelCircles
import OAI.Geometry.Skein.EnhancedSewing.ForgettingPhases
import OAI.Geometry.Skein.PerfectAction

/-!
The generators of the annular category also generate its perfect hull.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace PageResolution
open Set Function Filter _root_.Topology
open Skein.EnhancedSewing Skein.FramedCurve
open Pages.PlanarCurves Manifold.PlanarMulticurve

open AnnularWords

abbrev annulusBoundary (h : PhaseMode) := nil h annulusSlab

abbrev annulusBoundaryColor (h : PhaseMode) := Skein.TangleOperad.Color.ofBoundary (annulusBoundary h)

variable (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) (R : PhasedCategories)

abbrev annulusHull (h : PhaseMode) := H.hull (R.C (annulusBoundary h))

abbrev annulusCategory (h : PhaseMode) := (annulusHull H R h).category

variable {H R}

/-- Erasure fully faithful on closed annular chambers. -/
structure AnnularGeneration (F : Skein.TangleOperad.PerfectAction H R) (d : PhaseErasure R)
    (b : CylinderOps) :
    Prop where
  erase_fullyFaithful : (d.forgetPhase (annulusBoundary .lifted)).FullyFaithful
  ff : (F.action.forgetPhase (annulusBoundaryColor .lifted)).underlying.FullyFaithful

  windingEquiv : ∃ e : Topology.HermitianLine.Hc annulusInterior.X 2 ≃+ ℤ, ∀ (x : Signs) (s) (f),
    ParallelCircles x s f → e (cohomologyClass smoothAnnulus f) = x.weight

  admits_phase {x : Signs} {s} (y : PhasedTangle (annulusBoundary .bare)) :
    ParallelCircles x s y.tangle.w → x.weight = 0 → ∃ z : PhasedTangle (annulusBoundary .lifted), z.forget = y

  lit (c : WordRealization .lifted models.annulus) :
    HasStraightRows models c → (SurfaceCategory R .lifted models.annulus).Generates c.obj

  bare (c : WordRealization .bare models.annulus) :
    HasStraightRows models c → TensorIso R b c → Representation id (S := SurfaceCategory R .bare models.annulus) c.obj →
    (SurfaceCategory R .bare models.annulus).Generates c.obj

end PageResolution

end

end OAI.Geometry.ExoticSphere
