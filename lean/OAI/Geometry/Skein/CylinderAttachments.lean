import OAI.CategoryTheory.DG.KernelCorrespondence.Basic
import OAI.Geometry.Skein.ActionWithDuality
import OAI.Geometry.Skein.AttachmentRescaling
import OAI.Geometry.Skein.PairingDescent
import OAI.Geometry.Skein.SeamAction.ReflectionData

/-!
Attachments on both sides of a seam agree with the corresponding edge operations.
-/

namespace OAI.Geometry.Skein

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open Collar OAI.CategoryTheory.DG EnhancedSewing
open Function

namespace Collar

variable {h k : PhaseMode} {ι : Type} {a : ι → BoundaryColor h} {b : BoundaryColor h}

private theorem sub_empty_heq {c d : Fin 0 → BoundaryColor h}
    (t : Expression a b) {f : ∀ i, Expression c (a i)} {g : ∀ i, Expression d (a i)}
    {hf hg} (e : ∀ i, HEq (f i) (g i)) :
    HEq (t.sub f hf) (t.sub g hg) := by
  cases Subsingleton.elim c d
  cases funext fun i => eq_of_heq (e i)
  rfl

theorem switched_sub (s : PhaseChange h k) (t : Expression a b) (f : ∀ i, ClosedExpression (a i)) :
    ClosedExpression.switched (t.sub f (fun {_ _ i} => Fin.elim0 i) : ClosedExpression b) s =
      (s.expression t).sub (fun i => (f i).switched s) (fun {_ _ i} => Fin.elim0 i) := by
  apply eq_of_heq
  refine (ClosedExpression.heq_switched _ s).trans ?_
  rw [s.expression_sub t f _ (fun {_ _ i} => Fin.elim0 i)]
  exact sub_empty_heq _ (fun i => ((f i).heq_switched s).symm)

variable {Z : Type}

theorem BinaryExpression.steps_minus {a c : BoundaryColor h} (t : BinaryExpression a b c)
    (x : ClosedExpression a) (y : ClosedExpression b)
    (p : Placement ctx⟦a, b⟧.color c) (e : t.expression = p.expression)
    (h₀ : (0 : Fin 2) ∈ p.used) (h₁ : (1 : Fin 2) ∈ p.used)
    (l) (f : _ → Z) :
    Expression.restrictionsAlong ((t.act x y).switched .minus) l f =
    Expression.restrictionsAlong (x.switched .minus) l (f ∘ (p.leg h₀).ambient.f) ∪
      Expression.restrictionsAlong (y.switched .minus) l (f ∘ (p.leg h₁).ambient.f) := by
  rw [act, e, switched_sub, PhaseChange.expression_placement, Expression.steps_sub]
  apply le_antisymm
  · refine Set.iUnion_subset ?_
    rintro ⟨i, hi⟩
    fin_cases i
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  · exact Set.union_subset
      (fun _ h => Set.mem_iUnion.mpr ⟨⟨(0 : Fin 2), h₀⟩, h⟩)
      (fun _ h => Set.mem_iUnion.mpr ⟨⟨(1 : Fin 2), h₁⟩, h⟩)

theorem UnaryEmbedding.sendClosedExpression_steps {a : BoundaryColor h}
    (p : UnaryEmbedding a b) (x : ClosedExpression a) (l) (f : _ → Z) :
    Expression.restrictionsAlong (p.sendClosedExpression x) l f = Expression.restrictionsAlong x l
      (f ∘ p.ambient.f) := by
  rw [UnaryEmbedding.sendClosedExpression, ← p.unaryExpression_act]
  exact UnaryExpression.steps _ _ p.placement.format rfl trivial _ _

end Collar

namespace SeamAction
open SeamGrammar

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {P : BoundaryPiece Y} {b : Bool}

lemma slot_turn (P : BoundaryPiece Y) (b : Bool) (x t) :
    (P.window b).slot (x, t) =
      (P.window (!b)).slot (x, Band.reflect t) := by
  rw [BoundaryPiece.slot, BoundaryPiece.slot, deep_reflect]

lemma AttachmentLaws.reversal {u : SideAttachment b} {l g l' g'}
    (h : AttachmentLaws P u l g) (h' : AttachmentLaws P u.reversal l' g') :
    l.f = l'.f ∘ Prod.map id Band.reflect ∧
      g.f = g'.f := by
  constructor
  · funext ⟨x, t⟩
    change _ = l'.f (x, Band.reflect t)
    rw [h.left, h'.left, slot_turn]
    exact congrArg (fun z => (P.window (!b)).slot (x, z))
      (u.intervalProfile.bandMap_reversal t).symm
  funext z
  by_cases e : z ∈ Set.range (P.window b).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    refine (h.slot x t).trans ?_
    refine (slot_turn ..).trans ?_
    rw [slot_turn P b x t, h'.slot]
    exact congrArg (fun z => (P.window (!b)).slot (x, z)) (u.profile.bandMap_reversal t).symm
  refine (h.core e).trans (h'.core ?_).symm
  rintro ⟨⟨x, t⟩, k⟩
  obtain ⟨t, rfl⟩ := Band.reflect.surjective t
  exact e ⟨(x, t), (slot_turn ..).trans k⟩

variable {p q r s : SurfacePoints h Y}

lemma Attaches.reversal {u : SideAttachment b}
    {t : Placement ctx⟦intervalColor p q, P.markedBoundary b r⟧.color (P.markedBoundary b s)}
    {t' : Placement ctx⟦intervalColor q p, P.markedBoundary (!b) r⟧.color (P.markedBoundary (!b) s)}
    (f : Attaches P u t) (g : Attaches P u.reversal t')
    (a : ClosedExpression (intervalColor p q)) (x : ClosedExpression (P.markedBoundary b r)) :
    boundaryPieceReverse P b s (f.reversalComponent.act a x) =
      g.reversalComponent.act (cylinderReverse p q a) (boundaryPieceReverse P b r x) := by
  apply (ClosedExpression.switched_minus_bijective _).injective
  apply Expression.ext_steps
  intro l
  dsimp only
  rw [boundaryPieceReverse_switched, UnaryEmbedding.sendClosedExpression_steps,
    BinaryExpression.steps f.reversalComponent _ _ t rfl (f.mem _) (f.mem _),
    BinaryExpression.steps_minus g.reversalComponent _ _ t' rfl (g.mem _) (g.mem _),
    cylinderReverse_switched, boundaryPieceReverse_switched, UnaryEmbedding.sendClosedExpression_steps, UnaryEmbedding.sendClosedExpression_steps]
  obtain ⟨le, re⟩ := f.legs.reversal g.legs
  exact congrArg₂ (· ∪ ·) (congrArg (Expression.restrictionsAlong a l) le)
    (congrArg (Expression.restrictionsAlong x l) re)

lemma boundaryPieceReverse_step (P : BoundaryPiece Y) (d : SeamNormalization.Depth)
    (a : ClosedExpression (intervalColor p q)) (x : ClosedExpression (P.east p)) :
    boundaryPieceReverse P true q ((P.rightAttachment q p (d.step true)).act
        (cylinderReverse p q a) x) =
      (P.leftAttachment p q (d.step false)).act a (boundaryPieceReverse P true p x) := by
  have e := (P.eastAttaches q p (d.step true)).reversal
    (P.westAttaches p q (d.step true).reversal) (cylinderReverse p q a) x
  rw [cylinderReverse_sq, d.step_reverse] at e
  exact e

end SeamAction

end

end OAI.Geometry.Skein

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option genSizeOf false

namespace CategoryTheory.DG
open _root_.CategoryTheory

variable {V : Type} {e : V → ℤ} {A B : AlgebraDiagram V DG.DGCat}
  {K : AlgebraRep B} {F : ModuleDiagram B} {Z : DG.DGCat} {X Y : ModuleDiagram A}
  (S : Transposition K F Z e X Y)
  (x : VertexString V)
  {na wa : (A.obj x).Obj}
  {ns : (Y.atVertex x.finalColor).Obj} {ne : (Y.atVertex x.initial).Obj}
  {ws : (X.atVertex x.finalColor).Obj} {we : (X.atVertex x.initial).Obj}
  (t : Y.ActionInput x na ns ne) (r : X.ActionInput x wa ws we)
  (d : GrassmannHomH (A.obj x) wa na)

def Transposition.RealizesAction (u : (F.atVertex x.finalColor).Obj)
    (v : (F.atVertex x.initial).Obj)
    {i j : Z.Obj} (price : GrassmannHomH Z i j) : Prop :=
  ∃ (h : (B.obj x).Obj) (s : F.ActionInput x h u v) (g : K.HElement x h)
    (ν : GrassmannHomH Z ((S.cocone.leg _).obj u) ((S.cocone.leg _).obj v)),
  (S.split.app x).obj s.entry = (t.entry, r.entry) ∧
  HEq (S.diagonalClass g) d ∧
  (∀ E z, S.cocone.RealizesAction E s g z (GrassmannH.act E ν z)) ∧
  HEq ν price

namespace KernelCorrespondence

open GrassmannH

variable {I : Type} {D : BigradedDG.Morita.IndexedCategory I} {a : KernelCorrespondence D e X Y}
  {i j : I} (u : a.FiberMark x.finalColor i (ns, ws)) (v : a.FiberMark x.initial j (ne, we))
  (l : D.grassmannHom i j)

theorem exists_actionComparison
    {i' j' : a.modelCat.Obj} {price : GrassmannHomH a.modelCat i' j'}
    (chimes : a.transposition.RealizesAction x t r d u.diagramObj v.diagramObj price)
    (ν' : GrassmannHomH a.modelCat u.modelObj v.modelObj)
    (same : HEq price ν')
    (glow : v.mark ◁ₕ ν' = l ▷ₕ u.mark) :
    Nonempty (ActionComparison x u v t r d l) := by
  obtain ⟨h, s, g, ν, pair, wired, plays, pay⟩ := chimes
  exact ⟨⟨h, s, g, pair, wired, ν, plays, ν', pay.trans same, glow⟩⟩

end KernelCorrespondence
end CategoryTheory.DG

namespace Geometry.Skein.SeamAction
open EnhancedSewing Collar OAI.CategoryTheory.DG SpatialAlgebra
open _root_.CategoryTheory
open OAI.CategoryTheory.DG.PathColor.SingleEdge
open Skein PhasedTangle CylinderReparam BallGerm CylinderMovie

variable {h : PhaseMode} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    {D : PhasePair} {m : D.Reflection} {l : ReflectionData m E}
    {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {p q : SurfacePoints h Y}

structure Attachments (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) where
  boundaryAction {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) {p q : SurfacePoints h Y}
      (d : SeamNormalization.Depth) (b : MarkedObject E (intervalColor q p)) :
    P.pieceCategory E p ⟶ (P.moduleAction E true).obj (literal q p).vertexString
  projection {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) {p q : SurfacePoints h Y}
      (d : SeamNormalization.Depth) (b : MarkedObject E (intervalColor q p)) :
    boundaryAction P d b ≫ (P.moduleAction E true).split (.finish (literal q p).vertexString) =
      DGCat.leftPt b.label (P.pieceCategory E p)
  apply {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) {p q : SurfacePoints h Y}
      (d : SeamNormalization.Depth) (b : MarkedObject E (intervalColor q p)) :
    boundaryAction P d b ≫ (P.moduleAction E true).map (.toInitial (literal q p).vertexString) =
      E.map (P.attachEast b d).erased
  west {D : PhasePair} {m : D.Reflection} (l : ReflectionData m E)
      {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) {p q : SurfacePoints h Y}
      (d : SeamNormalization.Depth) {a : MarkedObject E (intervalColor p q)} {b : MarkedObject E (intervalColor q p)}
      (e : b.closedExpression = cylinderReverse _ _ a.closedExpression)
      (x : P.pieceLabel E p) :
    l.west (x.one (P.attachEast b d)) = (l.west x).one (P.attachWest a d)

namespace Attachments
variable (f : Attachments E)

def insertion (P : BoundaryPiece Y) (d : SeamNormalization.Depth)
    (b : MarkedObject E (intervalColor q p))
    (x : P.pieceLabel E p) :
    (P.moduleAction E true).ActionInput (literal q p).vertexString b.label x.label
      (x.one (P.attachEast b d)).label where
  entry := (f.boundaryAction P d b).obj x.label
  split := DGCat.obj_congr (f.projection P d b) x.label
  actEdge := DGCat.obj_congr (f.apply P d b) x.label

variable {K : PathRepFunctor} {B : BallOperations} [HasMovieOperations] [IntervalOperations]

def RespectsAttachment (g : ActionAndDuality E K) (l : ReflectionData m E)
    (T : MovieEvaluation B E) :
    Prop :=
  ∀ {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} (S : Cutting P Q)
    {p q : SurfacePoints h Y}
    (x : P.pieceLabel E p) (y : Q.pieceLabel E p) (d : SeamNormalization.Depth)
    {a : MarkedObject E (intervalColor p q)} {b : MarkedObject E (intervalColor q p)}
    (_ : b.closedExpression = cylinderReverse _ _ a.closedExpression) (C : T.DualityData a b),
  (g.dualityTransposition S).RealizesAction (literal q p).vertexString (f.insertion Q d b y) (f.insertion P d b x)
    (GrassmannH.one (CategoryTheory.BigradedDG.Morita.IndexedCategory.ofCategory
          (E.obj ctx⟦intervalColor q p⟧)) b.label)
    (l.inputPair S x y)
    (l.inputPair S (x.one (P.attachEast b d)) (y.one (Q.attachEast b d)))
    (GrassmannH.pure (((BarGluing.BundledDGHom.put C.adj.η).map
      (E.map (S.inclusion_active (l.west x) y d))).val))

end Attachments
end Geometry.Skein.SeamAction

end

end OAI

/-! ## East edge slot -/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.VertexString
  OAI.CategoryTheory.DG.PathColor.SingleEdge _root_.CategoryTheory

open EnhancedSewing Collar
section chairs
variable {d : SplitSeam.{0}} (i : d.East) (q p : d.Node)

private lemma module_slice :
    (d.moduleIndex true i).snd (.finish (literal q p).vertexString) =
      (ContextPartition.first (SplitSeam.Slot.arrow q p) ctx⟦.east i p⟧).snd := by
  apply HasInputs.same
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  exact ⟨_, moduleIndex_snd_top .., HasInputs.select ..⟩

private lemma module_strike :
    (d.moduleIndex true i).map (.toInitial (literal q p).vertexString) =
      (actEast i q p).underlying := by
  apply HasInputs.same
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
  exact ⟨_, moduleIndex_map true i (.toInitial (literal q p).vertexString) 0, rfl⟩

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} (R : CutAction h Y d)

private lemma sideDiagram_slice :
    (R.sideDiagram true i).snd (.finish (literal q p).vertexString) =
      (ContextPartition.first (intervalColor (R.eye q) (R.eye p)) ctx⟦(R.east i).east (R.eye p)⟧).snd :=
  (congrArg R.rename.functor.map (module_slice i q p)).trans
    (R.rename.first_map_snd _ _)

private lemma sideDiagram_strike (t : SeamGrammar.SideAttachment true) :
    (R.sideDiagram true i).map (.toInitial (literal q p).vertexString) =
      termArrow ((R.east i).rightAttachment (R.eye q) (R.eye p) t).expression.erase :=
  (congrArg R.rename.functor.map (module_strike i q p)).trans
    (R.map_enterE q p i t)

end chairs

private lemma split_by_snd {J : Type*} [Category* J] [HasProjections J]
    (X : SplitDiagram J DGCat)
    {x y z : J} {p p' : x ⟶ y} {q q' : x ⟶ z}
    (c : Cuts p q) (c' : Cuts p' q') (e : q = q') :
    X.split c = X.split c' := by
  subst q'
  obtain ⟨_, w⟩ := HasProjections.proj_unique c.fst c'.fst (c.flip.compl.trans c'.flip.compl.symm)
  have : p = p' := (Category.comp_id p).symm.trans w
  cases this
  rfl

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

namespace BoundaryPiece

variable (P : BoundaryPiece Y) (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
  (q p : SurfacePoints h Y)

lemma east_projection :
    (P.moduleAction E true).split (.finish (literal q p).vertexString) =
      E.splitPartition (ContextPartition.first (intervalColor q p) ctx⟦P.east p⟧) :=
  split_by_snd E
    ((P.pieceAction h true).cuts (.finish (literal q p).vertexString))
    (ContextPartition.first (intervalColor q p) ctx⟦P.east p⟧).cuts
    (sideDiagram_slice (d := (P.singletonFamily true).splitDiagram h) () q p
        ((P.singletonFamily true).cutAction h))

private lemma via {x y : TermContext (BoundaryColor h)} {u v : x ⟶ y}
    (a : Active u) (b : Active v) (e : u = v) :
    E.map a = E.map b := by subst v; rfl

lemma east_strike (t : SeamGrammar.SideAttachment true) :
    (P.moduleAction E true).map (.toInitial (literal q p).vertexString) =
      E.map (P.rightAttachment q p t).erased :=
  via E
    ((P.pieceAction h true).active _)
    _
    (sideDiagram_strike (d := (P.singletonFamily true).splitDiagram h) () q p
        ((P.singletonFamily true).cutAction h) t)

variable {q p} {E}
variable (b : MarkedObject E (intervalColor q p))

def edgeAttachment :
    P.pieceCategory E p ⟶ (P.moduleAction E true).obj (literal q p).vertexString :=
  E.map (prependConstant_active (a := intervalColor q p) b.closedExpression.erase (P.east p))

lemma edgeAttachment_projection :
    P.edgeAttachment b ≫ (P.moduleAction E true).split (.finish (literal q p).vertexString) =
      DGCat.leftPt b.label (P.pieceCategory E p) := by
  rw [east_projection, ← b.label_eq]
  exact E.splitAt_prependConstant b.closedExpression.erase _

lemma edgeAttachment_strike (d : SeamNormalization.Depth) :
    P.edgeAttachment b ≫ (P.moduleAction E true).map (.toInitial (literal q p).vertexString) =
      E.map (P.attachEast b d).erased := by
  rw [east_strike _ _ _ _ (d.step true)]
  exact (map_eq_of_active_comp E
    (P.attachEast b d).erased
    (prependConstant_active (a := intervalColor q p) b.closedExpression.erase (P.east p))
    (P.rightAttachment q p (d.step true)).erased
    ((P.rightAttachment q p (d.step true)).erased_left b.closedExpression)).symm

lemma edgeAttachment_entry (x : P.pieceLabel E p) :
    (P.edgeAttachment b).obj x.label = b.both x := by
  rw [← x.label_eq, b.both_stereo, SplitDiagram.closedTermValue, edgeAttachment,
      ← E.nullaryObject_comp, termArrow_prependConstant]
  rfl

end BoundaryPiece

def edgeAttachments (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat) : Attachments E where
  boundaryAction {_} P {_ _} _ b := P.edgeAttachment b
  projection {_} P {_ _} _ b := P.edgeAttachment_projection b
  apply {_} P {_ _} d b := P.edgeAttachment_strike b d
  west {_ _} l {_} P {p q} d {a b} e x := by
    apply MarkedObject.ext
    change boundaryPieceReverse P true q
      (((P.rightAttachment q p (d.step true)).left b.closedExpression).act x.closedExpression) =
      ((P.leftAttachment p q (d.step false)).left a.closedExpression).act (boundaryPieceReverse P true p x.closedExpression)
    rw [BinaryExpression.left_act, BinaryExpression.left_act, e]
    exact boundaryPieceReverse_step P d _ _

lemma edgeAttachments_entry (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)
    (P : BoundaryPiece Y) {p q : SurfacePoints h Y}
    (d : SeamNormalization.Depth) (b : MarkedObject E (intervalColor q p)) (x : P.pieceLabel E p) :
    ((edgeAttachments E).insertion P d b x).entry = b.both x :=
  P.edgeAttachment_entry b x

end

end OAI.Geometry.Skein.SeamAction
