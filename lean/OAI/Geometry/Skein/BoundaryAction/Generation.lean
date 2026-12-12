import OAI.Geometry.Skein.BoundaryAction.Evaluation
import OAI.Geometry.Skein.SeamNormalization.CylinderInsertion
import OAI.Geometry.Skein.SeamNormalization.InsertionProfiles

/-!
Change of cut and generation by split fillings determine the evaluation of boundary classes.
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

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

open CupCap SeamAction
variable {Y : Manifold.Collars.OrientedManifold 2} {L M : BoundaryPiece Y}
variable [HasMovieOperations]

def RespectsPlateMoves (P : GradedEvaluation R) {c : Gluing} (L M : BoundaryPiece Y)
    {s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L.neg M.cell}
    (D : CutEvaluation K c s H) :=
  let spanLM : Cutting L M := ⟨_, s⟩
  ∀ (p q : SurfacePoints h Y) (a : SeamNormalization.CylinderTangle p q) (t : SmoothCutoff),
    Covers t a.flat →
  ∀ l m w,
  ∀ᶠ d in SeamNormalization.nearZero, ∃ b, SeamNormalization.SweepLift t d b ∧
    ∀ l' m' (F : WireMovie K (c.join s p l m) (c.join s q l' m')),
    SeamNormalization.SeamMovie (spanLM.seam h) a d b F →
    SheetEvaluation.PreservesInsertion P (D p l m) (D q l' m') F w

/-- Decomposition test at a separating seam. -/
def Resolution (K : BallOperations) (h : PhaseMode) (c : Gluing) (S : Cutting L M) :=
  ∀ (p q : SurfacePoints h Y) (l m j n) (u : WireMovie K (c.join S.split p l m)
      (c.join S.split q j n)),
  ∃ (a : SeamNormalization.CylinderTangle p q) (t : SmoothCutoff), Covers t a.flat ∧
  ∀ᶠ d in SeamNormalization.nearZero, ∀ b, SeamNormalization.SweepLift t d b →
    ∃ l' m', ∃ (F : WireMovie K (c.join S.split p l m) (c.join S.split q l' m')),
      SeamNormalization.SeamMovie (S.seam h) a d b F ∧
      ∃ (v : WireMovie K l' j) (w : WireMovie K m' n) (z : ℂ),
        classOf u = z • classOf (splice
          (splice (rightWire (c.pair S.split q) j w) (leftWire (c.pair S.split q) m' v)) F)

theorem RespectsPlateMoves.respectsChangeOfCut {P : GradedEvaluation R} {c : Gluing}
    {s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L.neg M.cell}
    {D : CutEvaluation K c s H} (hP : RespectsPlateMoves P L M D) (hW : RespectsSideActions P D)
    (I : MovieAction K h W) (hR : Resolution K h c (⟨_, s⟩ : Cutting L M)) :
    RespectsChangeOfCut P D := by
  intro p l m q j n u w
  obtain ⟨a, t, ht, h⟩ := hR p q l m j n u
  obtain ⟨d, G, b, hb, h⟩ := (h.and (hP p q a t ht l m w)).exists
  obtain ⟨l', m', F, hF, v, v', z, hz⟩ := G b hb
  refine SheetEvaluation.PreservesInsertion.smul I ?_ hz
  exact SheetEvaluation.PreservesInsertion.splice I (h l' m' F hF) fun _ =>
    SheetEvaluation.PreservesInsertion.splice I (hW.left ..) (hW.right _ _ _ _ _)

end

end OAI.Geometry.Skein.BoundaryAction

/-! ## Generation package -/

namespace OAI.Geometry.Skein.BoundaryAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Function Set Filter _root_.Topology

open EnhancedSewing hiding chargeDifference
open FramedFamily hiding derivAt
open BallGerm CylinderMovie PhasedTangle Skein TangleCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {r : PhasedCategories} {K : BallOperations} {R : FilmEvaluation K r}
variable {W : Manifold.Collars.CompactPiece 3} {h : PhaseMode}
  {H : Morita.LeftModule (r.C (boundarySite h W))}
variable {x y z : EnhancedSewing.PhasedTangle (boundarySite h W)}

open SeamAction
variable [HasMovieOperations]

set_option genInjectivity false

structure GenerationLaws (K : BallOperations) (c : Gluing) where
  refl : ReparamRefl K
  rigid : c.PreservesSeam
  movieAction (h : PhaseMode) (W : Manifold.Collars.CompactPiece 3) : MovieAction K h W
  factorsThroughCut {b : OpenManifold 2} {L M : Manifold.Collars.OrientedBody b} (h : PhaseMode) {W : Manifold.Collars.CompactPiece 3}
    (s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L M) :
    FactorsThroughCut K h c s
  resolution {Y : Manifold.Collars.OrientedManifold 2} {L M : BoundaryPiece Y} (h : PhaseMode) (S : Cutting L M) :
    Resolution K h c S

variable [BallRealization] {P : GradedEvaluation R} {c : Gluing}
variable {Y : Manifold.Collars.OrientedManifold 2} {L M : BoundaryPiece Y}
  {s : Manifold.Collars.OrientedCut W.toCollaredPiece.orientedBoundary L.neg M.cell}

theorem GenerationLaws.evaluation (g : GenerationLaws K c) {D : CutEvaluation K c s H}
    (hW : RespectsSideActions P D) (hP : RespectsPlateMoves P L M D) :
    ∃ T : BoundaryEvaluation P W H, Agrees D T ∧ ∃ t : FillingEvaluation R W H,
      LocalEvaluation T t := by
  let I := g.movieAction h W
  obtain ⟨T, hT⟩ :=
    (hP.respectsChangeOfCut hW I (g.resolution h _)).agrees I (g.factorsThroughCut h s)
  exact ⟨T, hT, T.evaluates I g.refl⟩

end

end OAI.Geometry.Skein.BoundaryAction
