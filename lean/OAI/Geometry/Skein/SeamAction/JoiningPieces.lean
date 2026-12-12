import OAI.Geometry.Skein.Collar.BinaryExpressions
import OAI.Geometry.Skein.CuttingWindows
import OAI.Geometry.Skein.OrientedPages
import OAI.Geometry.Skein.SeamRestriction

/-!
The gluing placement pairs the labels of the two boundary pieces.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}

namespace Cutting
variable (S : Cutting P Q) (p : SurfacePoints h Y)

def pair : BinaryExpression (P.west p) (Q.east p) (S.wholeContext h) where
  expression := (S.join p).expression
  uses := (S.join p).used_expression

theorem pair_left : (S.pair p).two.leftEmbedding = S.split.left :=
  (S.pair p).two_l _ ((S.join p).has (i := 0) trivial)

theorem pair_right : (S.pair p).two.rightEmbedding = S.split.right :=
  (S.pair p).two_r _ ((S.join p).has (i := 1) trivial)

theorem pair_vac :
    (S.pair (0 : SurfacePoints h Y)).two.obj emptyTangle emptyTangle = emptyTangle := by
  apply (basedTangleEquiv _).injective
  apply DecoratedTangle.ext
  exact ((S.pair 0).two_act emptyTangle emptyTangle (fun _ => 0) rfl rfl).trans
    ((Expression.expression_actOnField ..).trans S.join_zero)

theorem pair_look (x y z) :
    gaugePull (Y.toOpenManifold.prod openBand) S.split.tube 1
        (decoratedTangle ((S.pair p).two.obj x y)).field (z, 0) =
    gaugePull (Y.toOpenManifold.prod openBand) Prod.fst 1 (labelField p) (z, 0) := by
  rw [(S.pair p).two_act x y (BinaryExpression.includePair (decoratedTangle x).field
        (decoratedTangle y).field) rfl rfl]
  change gaugePull _ _ _ ((S.join p).expression.actOnField _) _ = _
  rw [Expression.expression_actOnField]
  exact S.look_join p z _

end Cutting

def gluingSystem : Gluing where
  pair s _ p := (s.span.pair p).two
  embeddings_eq s _ p := ⟨congrArg Manifold.Collars.OrientedEmbedding.f (s.span.pair_left p),
    congrArg Manifold.Collars.OrientedEmbedding.f (s.span.pair_right p)⟩
  glue_empty s _ := s.span.pair_vac

theorem gluingSystem_rigid : gluingSystem.PreservesSeam :=
  fun s p => s.span.pair_look p

theorem Cutting.pair_two (S : Cutting P Q) (p : SurfacePoints h Y) :
    (S.pair p).two = gluingSystem.pair S.split p := by
  cases S using Cutting.casesFrame; rfl

end

end OAI.Geometry.Skein.SeamAction
