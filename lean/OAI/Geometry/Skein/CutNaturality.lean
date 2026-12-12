import OAI.CategoryTheory.DG.ConstantNaturality
import OAI.CategoryTheory.DG.SeamRigidity
import OAI.Geometry.Skein.Collar.EndpointTransport
import OAI.Geometry.Skein.Collar.PartialSubstitution
import OAI.Geometry.Skein.MapsAcrossCuts
import OAI.Geometry.Skein.SeamAction.Attachment
import OAI.Geometry.Skein.SeamAction.IncidenceOperations

/-!
The unary actions at a cut arise by filling one input of the binary action.
Embeddings intertwining the binary gluing maps also commute with the unary actions.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

section
open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.Geometry.Skein.EnhancedSewing

namespace Geometry.Skein.Collar

variable {h : PhaseMode} {a b c : BoundaryColor h}

abbrev UnaryExpression.gluingComparison (t : UnaryExpression a b) : ctx⟦a⟧ ⟶ ctx⟦b⟧ :=
  termArrow t.expression.erase

abbrev BinaryExpression.gluingComparison (t : BinaryExpression a b c) : ctx⟦a, b⟧ ⟶ ctx⟦c⟧ :=
  termArrow t.expression.erase

end Geometry.Skein.Collar

namespace Geometry.Skein.SeamAction.CutAction
open Collar SeamGrammar OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {d : SplitSeam.{0}} {i : d.West}
  {j : d.East} {p q : d.Node}

private abbrev atom (k : d.Key) : SubstitutionSystem.Term ctx⟦⟧ k.slot :=
  d.keyColors.key k ctx⟦⟧

private lemma east_key (p : d.Node) (y : d.EastMark j q) :
    (eastAct p y).underlying = appendConstant (arrow p q) (atom (.east y)) ≫
      (actEast j p q).underlying := by
  apply ext_arrow
  exact Fin.cases rfl (fun i => Fin.elim0 i)

private lemma west_key (x : d.WestMark i p) (q : d.Node) :
    (westAct x q).underlying = appendConstant (arrow p q) (atom (.west x)) ≫
      (actWest i p q).underlying := by
  apply ext_arrow
  exact Fin.cases rfl (fun i => Fin.elim0 i)

private lemma west_join_key (x : d.WestMark i p) (a : d.canJoin i j) :
    (westJoin x a).underlying = prependConstant (atom (.west x)) (.east j p) ≫
      (join p a).underlying := by
  apply ext_arrow
  exact Fin.cases rfl (fun i => Fin.elim0 i)

private lemma east_join_key (y : d.EastMark j q) (a : d.canJoin i j) :
    (eastJoin y a).underlying = appendConstant (west i q) (atom (.east y)) ≫
      (join q a).underlying := by
  apply ext_arrow
  exact Fin.cases rfl (fun i => Fin.elim0 i)

variable (R : CutAction h Y d)

private lemma normalizedTerm_atom (k : d.Key) :
    R.rename.normalizedTerm (atom k) = R.values k :=
  (R.placementSystem.interpret_key R.values k ctx⟦⟧).trans (Inset.weakenClosed_nil _)

theorem map_eastAct (p : d.Node) (y : d.EastMark j q)
    (n : ClosedExpression ((R.east j).east (R.eye q))) (hy : R.values (.east y) = n.erase)
      (v : SideAttachment true) :
    R.rename.functor.map (eastAct p y).underlying =
      (((R.east j).rightAttachment (R.eye p) (R.eye q) v).right n).gluingComparison := by
  rw [east_key, Functor.map_comp, SubstitutionMap.map_appendConstant, R.normalizedTerm_atom,
    hy, UnaryExpression.gluingComparison, BinaryExpression.erased_right]
  exact congrArg (_ ≫ ·) (R.map_enterE p q j v)

theorem map_westAct (x : d.WestMark i p) (q : d.Node)
    (m : ClosedExpression ((R.west i).west (R.eye p))) (hx : R.values (.west x) = m.erase)
      (u : SideAttachment false) :
    R.rename.functor.map (westAct x q).underlying =
      (((R.west i).leftAttachment (R.eye p) (R.eye q) u).right m).gluingComparison := by
  rw [west_key, Functor.map_comp, SubstitutionMap.map_appendConstant, R.normalizedTerm_atom,
    hx, UnaryExpression.gluingComparison, BinaryExpression.erased_right]
  exact congrArg (_ ≫ ·) (R.map_enterD p q i u)

theorem map_eastJoin (y : d.EastMark j q) (a : d.canJoin i j)
    (n : ClosedExpression ((R.east j).east (R.eye q))) (hy : R.values (.east y) = n.erase) :
    R.rename.functor.map (eastJoin y a).underlying =
      (((R.cutting a).pair (R.eye q)).right n).gluingComparison := by
  rw [east_join_key, Functor.map_comp, SubstitutionMap.map_appendConstant, R.normalizedTerm_atom,
    hy, UnaryExpression.gluingComparison, BinaryExpression.erased_right]
  exact congrArg (_ ≫ ·) (R.map_enterZ q a)

theorem map_westJoin (x : d.WestMark i p) (a : d.canJoin i j)
    (m : ClosedExpression ((R.west i).west (R.eye p))) (hx : R.values (.west x) = m.erase) :
    R.rename.functor.map (westJoin x a).underlying =
      (((R.cutting a).pair (R.eye p)).left m).gluingComparison := by
  rw [west_join_key, Functor.map_comp, SubstitutionMap.map_prependConstant, R.normalizedTerm_atom,
    hx, UnaryExpression.gluingComparison, BinaryExpression.erased_left]
  exact congrArg (_ ≫ ·) (R.map_enterZ p a)

private theorem unary
    {G : SplitDiagram (TermContext (BoundaryColor h)) DGCat} {c c' : d.Slot}
    (f : ActiveCat.mk ctx⟦c⟧ ⟶ ActiveCat.mk ctx⟦c'⟧)
    (t : UnaryExpression (R.markedBoundary c) (R.markedBoundary c'))
    (e : R.rename.functor.map f.underlying = t.gluingComparison) :
    (R.rename.preservesSlots.pullObj G).act f = G.map t.erased := by
  change G.map (R.rename.preservesSlots.active f.active) = _
  simp only [e]

theorem corners
    (G : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (x : d.WestMark i p)
      (y : d.EastMark j q)
    (a : d.canJoin i j)
    (m : ClosedExpression ((R.west i).west (R.eye p))) (hx : R.values (.west x) = m.erase)
    (n : ClosedExpression ((R.east j).east (R.eye q))) (hy : R.values (.east y) = n.erase)
    (u : SideAttachment false) (v : SideAttachment true)
    (hbc :
      let F := R.rename.preservesSlots.pullObj G
      TwoSidedBeckChevalley (F.act (eastAct p y)) (F.act (westAct x q))
        (F.act (westJoin x a)) (F.act (eastJoin y a))) :
    TwoSidedBeckChevalley (G.map (((R.east j).rightAttachment (R.eye p) (R.eye q) v).right
          n).erased)
      (G.map (((R.west i).leftAttachment (R.eye p) (R.eye q) u).right m).erased)
      (G.map (((R.cutting a).pair (R.eye p)).left m).erased)
      (G.map (((R.cutting a).pair (R.eye q)).right n).erased) := by
  dsimp only at hbc
  rw [R.unary _ _ (R.map_eastAct p y n hy v),
    R.unary _ _ (R.map_westAct x q m hx u),
    R.unary _ _ (R.map_westJoin x a m hx),
    R.unary _ _ (R.map_eastJoin y a n hy)] at hbc
  exact hbc

end Geometry.Skein.SeamAction.CutAction

namespace Geometry.Skein.Collar
variable {h : PhaseMode} {a a' b b' c c' : BoundaryColor h}

def CommutesWithEmbedding (t : UnaryExpression a b) (s : UnaryExpression a' b')
    (p : UnaryEmbedding a a') (q : UnaryEmbedding b b') :
    Prop :=
  t.gluingComparison ≫ q.classArrow.singletonMap = p.classArrow.singletonMap ≫ s.gluingComparison

theorem CommutesWithEmbedding.map {t : UnaryExpression a b} {s : UnaryExpression a' b'}
    {p : UnaryEmbedding a a'} {q : UnaryEmbedding b b'}
    (e : CommutesWithEmbedding t s p q) (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) :
    E.map t.erased ≫ E.map q.unaryExpression.erased = E.map p.unaryExpression.erased ≫
      E.map s.erased := by
  unfold CommutesWithEmbedding UnaryExpression.gluingComparison at e
  rw [p.pin_line, q.pin_line] at e
  rw [← E.map_comp, ← E.map_comp]
  simp only [e]

abbrev UnaryEmbedding.double (p : UnaryEmbedding a a') (q : UnaryEmbedding b b') :
    ∀ i, UnaryEmbedding (ctx⟦a, b⟧.color i) (ctx⟦a', b'⟧.color i) :=
  BinaryExpression.includePair p q

def IsIntertwiner (t : BinaryExpression a b c) (s : BinaryExpression a' b' c')
    (p : UnaryEmbedding a a') (q : UnaryEmbedding b b') (r : UnaryEmbedding c c') : Prop :=
  t.gluingComparison ≫ r.classArrow.singletonMap =
    UnaryTerm.componentwise (fun i => (p.double q i).classArrow) ≫ s.gluingComparison

namespace IsIntertwiner

variable {t : BinaryExpression a b c} {s : BinaryExpression a' b' c'}
variable {p : UnaryEmbedding a a'} {q : UnaryEmbedding b b'} {r : UnaryEmbedding c c'}

theorem of_match {v : Placement ctx⟦a, b⟧.color c} {w : Placement ctx⟦a', b'⟧.color c'}
    (m : UnaryEmbedding.Match (ι := Fin 2) (u := ctx⟦a, b⟧.color) (v := ctx⟦a', b'⟧.color)
        (p.double q) r v w)
    (et : t.expression = v.expression) (es : s.expression = w.expression) :
      IsIntertwiner t s p q r := by
  unfold IsIntertwiner BinaryExpression.gluingComparison
  rw [UnaryTerm.singletonMap_apply, et, es]
  exact (termArrow_eq ..).mpr m.erase

theorem left (h : IsIntertwiner t s p q r) (m : ClosedExpression a) :
    CommutesWithEmbedding (t.left m) (s.left (p.sendClosedExpression m)) q r := by
  unfold IsIntertwiner BinaryExpression.gluingComparison at h
  unfold CommutesWithEmbedding UnaryExpression.gluingComparison
  rw [BinaryExpression.erased_left, BinaryExpression.erased_left, assoc, h, ← assoc,
    UnaryTerm.prependConstant_componentwise, assoc, p.sendClosedExpression_erase]
  rfl

theorem right (h : IsIntertwiner t s p q r) (n : ClosedExpression b) :
    CommutesWithEmbedding (t.right n) (s.right (q.sendClosedExpression n)) p r := by
  unfold IsIntertwiner BinaryExpression.gluingComparison at h
  unfold CommutesWithEmbedding UnaryExpression.gluingComparison
  rw [BinaryExpression.erased_right, BinaryExpression.erased_right, assoc, h, ← assoc,
    UnaryTerm.appendConstant_componentwise, assoc, q.sendClosedExpression_erase]
  rfl

end IsIntertwiner
end Geometry.Skein.Collar

namespace Geometry.Skein.SeamAction
open Collar SeamGrammar

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}
  {k : Manifold.Collars.OrientedEmbedding Y Y'}
variable {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'}
variable {p q s t : SurfacePoints h Y} {p' q' s' t' : SurfacePoints h Y'}

namespace PieceEmbeddingAt
variable (w : PieceEmbedding k P P')
variable {b : Bool} {u : SideAttachment b}

lemma left_square {l g l' g'} (hl : AttachmentLaws P u l g) (hr : AttachmentLaws P' u l' g') (x) :
    w.place.f (l.f x) = l'.f ((slabPlace k).f x) := by
  obtain ⟨x, t⟩ := x
  rw [hl.left, w.slot, ← hr.left]; rfl

lemma right_square {l g l' g'} (hl : AttachmentLaws P u l g) (hr : AttachmentLaws P' u l' g') (x) :
    w.place.f (g.f x) = g'.f (w.place.f x) := by
  by_cases h : x ∈ Set.range (P.window b).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := h
    rw [hl.slot, w.slot, w.slot, hr.slot]
  · rw [hl.core h, hr.core (w.core b h)]

theorem shearLoad
    {f : Placement ctx⟦intervalColor p q, P.markedBoundary b s⟧.color (P.markedBoundary b t)}
    {g : Placement ctx⟦intervalColor p' q', P'.markedBoundary b s'⟧.color (P'.markedBoundary b t')}
    (hl : Attaches P u f) (hr : Attaches P' u g)
    (hp : PushesMarking k p p') (hq : PushesMarking k q q')
    (hs : PushesMarking k s s') (ht : PushesMarking k t t') :
    IsIntertwiner hl.reversalComponent hr.reversalComponent
      (cylinderRoute hp hq) (w.route b hs) (w.route b ht) := by
  refine IsIntertwiner.of_match (v := f) (w := g) ⟨?_, ?_⟩ rfl rfl
  · exact Set.ext fun i => iff_of_true (hl.mem i) (hr.mem i)
  · intro i _ _
    fin_cases i
    · exact w.left_square hl.legs hr.legs
    · exact w.right_square hl.legs hr.legs

theorem shearWest (hp : PushesMarking k p p') (hq : PushesMarking k q q')
    (u : SideAttachment false) :
    IsIntertwiner (P.leftAttachment p q u) (P'.leftAttachment p' q' u)
      (cylinderRoute hp hq) (w.route false hp) (w.route false hq) :=
  w.shearLoad (P.westAttaches ..) (P'.westAttaches ..) hp hq hp hq

theorem shearEast (hp : PushesMarking k p p') (hq : PushesMarking k q q')
    (u : SideAttachment true) :
    IsIntertwiner (P.rightAttachment p q u) (P'.rightAttachment p' q' u)
      (cylinderRoute hp hq) (w.route true hq) (w.route true hp) :=
  w.shearLoad (P.eastAttaches ..) (P'.eastAttaches ..) hp hq hq hp

end PieceEmbeddingAt

theorem CutEmbeddingAt.shearPair {S : Cutting P Q} {T : Cutting P' Q'}
    (w : CutEmbedding k S T) (hp : PushesMarking k p p') :
    IsIntertwiner (S.pair p) (T.pair p')
      (w.west.route false hp) (w.east.route true hp) (w.route h) :=
  IsIntertwiner.of_match (w.match_join hp) rfl rfl

end Geometry.Skein.SeamAction

end

end

end OAI
