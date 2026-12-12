import OAI.Geometry.ExoticSphere.Detection.SewnEvaluation
import OAI.Geometry.ExoticSphere.SweepOperators

/-!
The embedded torus windows identify the slot movies with their local representatives.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Manifold.Gluing

variable {K : Skein.BallOperations} {r : HeightSplitting}

structure SlotWindows (M : Models) (P : SeamDecomposition r)
    (l : TraceMovies K (s := r.positiveBoundary) emptyTangle) where
  site : Slot → Manifold.Collars.OrientedEmbedding M.torus.cylinder.inside r.Y
  placement_eq (s z) (w : Band) :
    (site s).f (z, w) =
      r.slotInclusion ((P.slot.component s).point (z, ⟨w.val, w.prop.1.le, w.prop.2.le⟩))
  exists_movie (s) : ∃ p : PhasedFilm K (M.empty .lifted) (M.empty .lifted), OppositeSheets p ∧
    ∀ pad : EmptyBoundaryOps,
      (pad.one .lifted M.torus.cylinder r.Y.withoutBoundary (site s)).MapsTo p (l.slot s).movie

namespace SlotWindows
variable {R : PhasedCategories} {Q : FilmEvaluation K R} {b : CylinderOps} {D : AnnularModel R b}
variable {P : SeamDecomposition r} {l : TraceMovies K (s := r.positiveBoundary) emptyTangle}

def restriction {M : Models} (W : SlotWindows M P l) (R : PhasedCategories) (s : Slot) :
    Morita.AlgebraMorphism (vacuumEnd M R) (R.vacuumEnd .lifted r.Y.withoutBoundary) :=
  R.post .lifted _ _ (W.site s)

theorem evaluate (W : SlotWindows D.models P l) (H : TorusModel Q D) (s : Slot) :
    (W.restriction R s).mapCohomology H.pin.val = ((l.traces Q).slot s).val := by
  obtain ⟨p, t, h⟩ := W.exists_movie s
  exact (congrArg ((W.restriction R s).mapCohomology (i := ()) (i' := ()))
      (H.paired_value p t).symm).trans
    (Q.mapsTo (R.emptyBoundaryOps.one .lifted D.models.torus.cylinder r.Y.withoutBoundary (W.site s)) (R.emptyBoundaryOps.unary_empty ..)
      p (l.slot s).movie (h _))

end SlotWindows
end Detection

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Detection.SlotWindows
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Decomposition Skein.EnhancedSewing AnnularWords Incidence Sweep

variable {K : Skein.BallOperations} {r : HeightSplitting} {P : SeamDecomposition r} {l : TraceMovies K (s := r.positiveBoundary) emptyTangle}
variable {M : Models}

abbrev window (W : SlotWindows M P l) : Slot → TorusCollar M r.positiveBoundary := W.site

end Detection.SlotWindows

end

end OAI.Geometry.ExoticSphere
