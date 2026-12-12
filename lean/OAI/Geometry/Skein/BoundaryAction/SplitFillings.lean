import OAI.Geometry.Skein.BoundaryAction.Generation
import OAI.Geometry.Skein.BoundaryAction.MovieComposition
import OAI.Geometry.Skein.CylinderMovie.MovieWeights
import OAI.Geometry.Skein.SeamPosition

/-!
Split fillings and collar movies supply the generation laws for a cut.
-/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode} {K : BallOperations}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

open SeamAction
variable [HasMovieOperations] [IsotopyAndCompression]

def traceInvertibleMovie (K : BallOperations) (j : ObjectPath (decoratedTangle x)
      (decoratedTangle y)) :
    InvertibleMovie K x y where
  forward := j.trace K
  back := j.reverse.trace K
  degrees := by rw [degree_trace,degree_trace,zero_add]
  leftInverse := (pathTrace_cancel K j).class_eq

variable {c : Gluing}

lemma factorsThroughCut (K : BallOperations) (h : PhaseMode)
    {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b}
    (g : c.PreservesSeam) (s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L
        M) :
    FactorsThroughCut K h c s := by
  intro x
  obtain ⟨p, l, m, ⟨j⟩⟩ := g.exists_path_join s x
  exact ⟨p, l, m, ⟨traceInvertibleMovie K j⟩⟩

variable [BallRealization]

def generate (r : ReparamRefl K) (g : c.PreservesSeam)
    (res : ∀ {Y : Manifold.Collars.OrientedManifold 2} {L M : BoundaryPiece Y} (h : PhaseMode)
        (S : Cutting L M), Resolution K h c S) :
    GenerationLaws K c where
  refl := r
  rigid := g
  movieAction := movieAction K
  factorsThroughCut h _ s := factorsThroughCut K h g s
  resolution := res

end

end OAI.Geometry.Skein.BoundaryAction
