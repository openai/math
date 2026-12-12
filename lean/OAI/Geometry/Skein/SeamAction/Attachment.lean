import OAI.Geometry.Skein.Collar.BinaryExpressions
import OAI.Geometry.Skein.CutFamilies
import OAI.Geometry.Skein.SeamGrammar.Stacking

/-!
A cylinder and a boundary piece determine the placement of the two inputs of an attachment.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG
open Manifold.Gluing Manifold.Cutting
open EnhancedSewing Collar SeamGrammar

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} {d : SplitSeam.{0}} {b : Bool}
variable {P : BoundaryPiece Y} {p q r s : SurfacePoints h Y}

structure AttachmentLaws (P : BoundaryPiece Y) (u : SideAttachment b)
    (l : Manifold.Collars.OrientedEmbedding Y.cylinder.inside (P.sideChamber b).inside)
    (g : Manifold.Collars.OrientedEmbedding (P.sideChamber b).inside (P.sideChamber b).inside) :
      Prop where
  left (x t) : l.f (x, t) = (P.window b).slot (x, u.intervalProfile.bandMap t)
  slot (x t) :
    g.f ((P.window b).slot (x, t)) = (P.window b).slot (x, u.profile.bandMap t)
  core {y} : y ∈ (P.window b).core → g.f y = y

variable {u : SideAttachment b}

lemma AttachmentLaws.left_unique {l g l' g'} (h : AttachmentLaws P u l g)
    (h' : AttachmentLaws P u l' g') :
    l.f = l'.f := by
  funext ⟨x, t⟩; rw [h.left, h'.left]

lemma AttachmentLaws.right_unique {l g l' g'} (h : AttachmentLaws P u l g)
    (h' : AttachmentLaws P u l' g') :
    g.f = g'.f := by
  funext y
  by_cases e : y ∈ Set.range (P.window b).slot
  · obtain ⟨⟨x, t⟩, rfl⟩ := e
    rw [h.slot, h'.slot]
  · rw [h.core e, h'.core e]

structure Attaches (P : BoundaryPiece Y) (u : SideAttachment b)
    (t : Placement ctx⟦intervalColor p q, P.markedBoundary b r⟧.color (P.markedBoundary b s)) :
      Prop where
  mem (i : Fin 2) : i ∈ t.used
  legs : AttachmentLaws P u (t.leg (mem 0)).ambient (t.leg (mem 1)).ambient

variable {t t' : Placement ctx⟦intervalColor p q, P.markedBoundary b r⟧.color
    (P.markedBoundary b s)}

lemma Attaches.unique (h : Attaches P u t) (h' : Attaches P u t') :
    t = t' := by
  apply Placement.ext
  · rw [Set.eq_univ_of_forall h.mem, Set.eq_univ_of_forall h'.mem]
  · intro i hi hi'
    fin_cases i
    · exact Embedding.ext (h.legs.left_unique h'.legs)
    · exact Embedding.ext (h.legs.right_unique h'.legs)

abbrev Attaches.reversalComponent (h : Attaches P u t) :
    BinaryExpression (intervalColor p q) (P.markedBoundary b r) (P.markedBoundary b s) :=
  ⟨t.expression, t.used_expression.trans (Set.eq_univ_of_forall h.mem)⟩

lemma Attaches.two (h : Attaches P u t) :
    AttachmentLaws P u h.reversalComponent.two.leftEmbedding
      h.reversalComponent.two.rightEmbedding := by
  rw [h.reversalComponent.two_l _ (t.has (h.mem 0)), h.reversalComponent.two_r _ (t.has (h.mem 1))]
  exact h.legs

namespace CutAction

open OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

variable (R : CutAction h Y d)
variable {x : TermContext d.Slot} {c : d.Slot}
variable {f : ActiveCat.mk x ⟶ ActiveCat.mk ctx⟦c⟧} (a : ElementaryLayouts.Layout f)

abbrev layout := (R.placementSystem.placement a).format

lemma layout_mem (i : x.Pos) : i ∈ (R.layout a).used := by
  obtain ⟨j, h⟩ := (TermContext.active_iff _).mp f.active i
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  exact h

lemma map_layout :
    R.rename.functor.map f.underlying = termArrow (R.layout a).erase :=
  Eq.symm <| (termArrow_eq ..).mpr <|
    (R.placementSystem.placement a).format_maps R.rename f.underlying (R.erase_eq a)

lemma layout_slot (i : x.Pos) (y t) :
    (((R.placementSystem.placement a).leg (R.layout_mem a i)).ambient.f
        ((R.window (x.color i)).slot (y, t))) =
      (R.window c).slot (y, ((a.edgeLayout i (R.layout_mem a i)).profiles ()).bandMap t) :=
  (R.placementSystem.embedding_matches (a.edgeLayout i (R.layout_mem a i))).slot () y t

lemma layout_corePoint (i : x.Pos) (z : (R.window (x.color i)).core) :
    R.corePoint _ z = R.corePoint c
      ⟨((R.placementSystem.placement a).leg (R.layout_mem a i)).ambient.f z.1,
        ((R.placementSystem.placement a).leg (R.layout_mem a i)).core z.2⟩ :=
  (R.placementSystem.embedding_matches (a.edgeLayout i (R.layout_mem a i))).core z

variable (p q r : d.Node)

lemma attachesD (i : d.West) (u : SideAttachment false) :
    Attaches (p := R.eye p) (q := R.eye q) (r := R.eye p) (s := R.eye q)
      (R.west i) u (R.layout (ElementaryLayouts.attachWest p q i u)) := by
  refine ⟨R.layout_mem (ElementaryLayouts.attachWest p q i u), R.layout_slot
      (ElementaryLayouts.attachWest p q i u) 0,
    R.layout_slot (ElementaryLayouts.attachWest p q i u) 1, ?_⟩
  intro y hy
  exact congrArg Subtype.val (R.corePoint_inj (.west i p)
    (R.layout_corePoint (ElementaryLayouts.attachWest p q i u) 1 ⟨y, hy⟩).symm)

lemma attachesE (i : d.East) (u : SideAttachment true) :
    Attaches (p := R.eye p) (q := R.eye q) (r := R.eye q) (s := R.eye p)
      (R.east i) u (R.layout (ElementaryLayouts.attachEast p q i u)) := by
  refine ⟨R.layout_mem (ElementaryLayouts.attachEast p q i u), R.layout_slot
      (ElementaryLayouts.attachEast p q i u) 0,
    R.layout_slot (ElementaryLayouts.attachEast p q i u) 1, ?_⟩
  intro y hy
  exact congrArg Subtype.val (R.corePoint_inj (.east i q)
    (R.layout_corePoint (ElementaryLayouts.attachEast p q i u) 1 ⟨y, hy⟩).symm)

lemma unit_eq :
    unitPlacement (R.eye p) = R.layout (ElementaryLayouts.through p) :=
  Placement.vac_eq _ rfl (by ext i; exact Fin.elim0 i)

lemma stack_eq (u : VerticalStack.Pair) :
    stackPlacement (R.eye p) (R.eye q) (R.eye r) u =
      R.layout (ElementaryLayouts.stack p q r u.lowerProfile u.upperProfile u.before) := by
  symm
  refine eq_stackPlacement u (hl := R.layout_mem _ 0) (hr := R.layout_mem _ 1) ?_ ?_
  · exact funext fun z => R.layout_slot _ 0 z.1 z.2
  · exact funext fun z => R.layout_slot _ 1 z.1 z.2

lemma map_entry :
    R.rename.functor.map (entry p).underlying = termArrow (unitPlacement (R.eye p)).erase := by
  erw [R.unit_eq]
  exact R.map_layout _

lemma map_enterA (u : VerticalStack.Pair) :
    R.rename.functor.map (composeArrows p q r).underlying =
      termArrow (stackPlacement (R.eye p) (R.eye q) (R.eye r) u).erase := by
  erw [R.stack_eq]
  exact R.map_layout _

end CutAction

namespace BoundaryPiece
variable (P : BoundaryPiece Y) (p q : SurfacePoints h Y)

private def twoSidedFamily : CutFamily Y where
  West := Unit
  East := Unit
  west _ := P
  east _ := P
  compatible _ _ := False
  cutting := False.elim

def rightInsertion (u : SideAttachment true) :
    Placement ctx⟦intervalColor p q, P.east q⟧.color (P.east p) :=
  (P.twoSidedFamily.cutAction h).layout (ElementaryLayouts.attachEast
      (d := P.twoSidedFamily.splitDiagram h) p q () u)

lemma eastAttaches (u : SideAttachment true) :
    Attaches P u (P.rightInsertion p q u) :=
  (P.twoSidedFamily.cutAction h).attachesE p q () u

abbrev rightAttachment (u : SideAttachment true) :=
  (P.eastAttaches p q u).reversalComponent

def leftInsertion (u : SideAttachment false) :
    Placement ctx⟦intervalColor p q, P.west p⟧.color (P.west q) :=
  (P.twoSidedFamily.cutAction h).layout (ElementaryLayouts.attachWest
      (d := P.twoSidedFamily.splitDiagram h) p q () u)

lemma westAttaches (u : SideAttachment false) :
    Attaches P u (P.leftInsertion p q u) :=
  (P.twoSidedFamily.cutAction h).attachesD p q () u

abbrev leftAttachment (u : SideAttachment false) :=
  (P.westAttaches p q u).reversalComponent

end BoundaryPiece

namespace CutAction
variable (R : CutAction h Y d) (p q : d.Node)

lemma rightInsertion_eq (i : d.East) (u : SideAttachment true) :
    (R.east i).rightInsertion (R.eye p) (R.eye q) u =
      R.layout (ElementaryLayouts.attachEast p q i u) :=
  ((R.east i).eastAttaches _ _ _).unique (R.attachesE ..)

lemma map_enterE (i : d.East) (u : SideAttachment true) :
    R.rename.functor.map (SplitSeam.actEast i p q).underlying =
      termArrow ((R.east i).rightInsertion (R.eye p) (R.eye q) u).erase := by
  erw [R.rightInsertion_eq]
  exact R.map_layout _

lemma leftInsertion_eq (i : d.West) (u : SideAttachment false) :
    (R.west i).leftInsertion (R.eye p) (R.eye q) u =
      R.layout (ElementaryLayouts.attachWest p q i u) :=
  ((R.west i).westAttaches _ _ _).unique (R.attachesD ..)

lemma map_enterD (i : d.West) (u : SideAttachment false) :
    R.rename.functor.map (SplitSeam.actWest i p q).underlying =
      termArrow ((R.west i).leftInsertion (R.eye p) (R.eye q) u).erase := by
  erw [R.leftInsertion_eq]
  exact R.map_layout _

end CutAction

end

end OAI.Geometry.Skein.SeamAction
