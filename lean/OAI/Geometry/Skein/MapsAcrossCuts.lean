import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.Collar.UnaryPlacement
import OAI.Geometry.Skein.SeamAction.JoiningPieces
import OAI.Geometry.Skein.SeamAction.MarkingTransport

/-!
Embeddings of both sides of a cut that agree along the seam act on paired labels.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily Collar SeamGrammar
open OAI.CategoryTheory.DG

variable {h : PhaseMode}

namespace Collar.UnaryEmbedding

variable {ι : Type}
variable {a b : BoundaryColor h} {u v : ι → BoundaryColor h}

private lemma apart0 (x : ∀ i, ClosedExpression (u i)) : Expression.disjointUses x :=
  fun {_ _ i} => Fin.elim0 i

private lemma send_sub (q : UnaryEmbedding a b) (t : Expression u a)
    (x : ∀ i, ClosedExpression (u i)) :
    q.sendExpression (t.sub x (apart0 x)) = (q.sendExpression t).sub x (apart0 x) :=
  (Expression.sub_sub ..).symm

private lemma representative_sub (x : ∀ i, ClosedExpression (u i)) (i)
    (p : UnaryEmbedding (u i) a) :
    (p.sendExpression (Expression.var u i)).sub x (apart0 x) = p.sendExpression (x i) := by
  rw [← send_sub]
  exact congrArg _ (Expression.one_sub x _ (.v i))

variable [Finite ι]

lemma Match.send_closedExpression
    {p : ∀ i, UnaryEmbedding (u i) (v i)} {q : UnaryEmbedding a b}
    {t : Placement u a} {s : Placement v b}
    (m : Match p q t s)
    (x : ∀ i, ClosedExpression (u i)) (y : ∀ i, ClosedExpression (v i))
    (eqn : ∀ i, (p i).sendExpression (x i) = y i)
    (hx hy) :
    q.sendExpression (t.expression.sub x hx) = s.expression.sub y hy := by
  rw [send_sub, ← expression_sendPlacement, m.placement]
  have h := (Placement.disjointUses_expression_iff _).mpr (representative_disjointUses p)
  unfold enterPlacement
  rw [Placement.expression_sub _ _ _ h, Expression.sub_sub _ _ _ x hx (apart0 _)]
  congr 1
  funext i
  rw [expression_representative, representative_sub, eqn]

end Collar.UnaryEmbedding

namespace SeamAction

variable {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'}
variable {S : Cutting P Q} {T : Cutting P' Q'} {p : SurfacePoints h Y} {p' : SurfacePoints h Y'}

namespace CutEmbeddingAt

variable {k : Manifold.Collars.OrientedEmbedding Y Y'} (w : CutEmbedding k S T)

theorem match_join (hp : PushesMarking k p p') :
    UnaryEmbedding.Match
      (BinaryExpression.includePair (v := fun i => UnaryEmbedding (S.ends p i) (T.ends p' i))
        (w.west.route false hp) (w.east.route true hp))
      (w.route h) (S.join p) (T.join p') where
  used := rfl
  place i _ _ := by
    fin_cases i
    · exact w.left
    · exact w.right

theorem pair_act (hp : PushesMarking k p p') (x y) :
    (w.route h).sendExpression ((S.pair p).act x y) =
    (T.pair p').act ((w.west.route false hp).sendExpression x)
      ((w.east.route true hp).sendExpression y) := by
  unfold BinaryExpression.act
  refine (w.match_join hp).send_closedExpression _ _ ?_ _ _
  intro i
  fin_cases i <;> rfl

end CutEmbeddingAt

lemma Cutting.pair_empty (S : Cutting P Q) (p : SurfacePoints h Y)
    {x : ClosedExpression (P.west p)} {y : ClosedExpression (Q.east p)}
    (hx : x.Vacuum) (hy : y.Vacuum) :
    ((S.pair p).act x y).Vacuum :=
  Expression.Vacuum.placement (S.join p) (BinaryExpression.includePair hx hy) _

end SeamAction

end

end OAI.Geometry.Skein
