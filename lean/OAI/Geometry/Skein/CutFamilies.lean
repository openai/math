import OAI.Geometry.Skein.Collar.UnaryPlacement
import OAI.Geometry.Skein.SeamAction.MarkingTransport
import OAI.Geometry.Skein.SeamGrammar.SingleSeam
import OAI.Geometry.Skein.SeamLayouts

/-!
Families of cutting pieces and their incidence relations induce maps on cylinder actions.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot

def CategoryTheory.DG.SplitSeam.keyColors (d : SplitSeam.{0}) : KeyColors d.Slot where
  free := rfl
  color := SplitSeam.Key.slot
  edge _ := ()
  only _ _ := Subsingleton.elim ..
  path _ _ := rfl

namespace Geometry.Skein.SeamAction

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {d : SplitSeam.{0}}

structure CutAction (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2)
    (d : SplitSeam.{0}) extends IncidenceData h Y d where
  values : Values toIncidenceData.markedBoundary d.keyColors

namespace CutAction

variable (R : CutAction h Y d)

def rename : SubstitutionMap R.markedBoundary :=
  R.placementSystem.rename R.values

theorem rename_key (k : d.Key) (x) :
    R.rename.term (d.keyColors.key k x) = Inset.weakenClosed (x.post _) (R.values k) :=
  R.placementSystem.rename_key ..

theorem erase_eq {x : TermContext d.Slot} {c : d.Slot} {t : SubstitutionSystem.Term x c}
    (a : Schedule d.anchorSystem t) :
    (R.placementSystem.placement a).erase = R.rename.term t :=
  R.placementSystem.erase_eq ..

def markingAssignment : Labeling h Y d.toSeam where
  label := R.eye
  markedTerm k := R.values (SplitSeam.Key.act k)

end CutAction

def incidenceDiagram (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) (z : Prop := True) :
    Seam.{0} where
  Node := SurfacePoints h Y
  Mark p q := Expression ctx⟦⟧.color (intervalColor p q)
  Closed := z

def incidenceDiagramMarkingAssignment (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2)
    (z : Prop := True) :
    Labeling h Y (incidenceDiagram h Y z) where
  label := id
  markedTerm := Expression.erase

structure CutFamily (Y : Manifold.Collars.OrientedManifold 2) where
  West : Type
  East : Type
  west : West → BoundaryPiece Y
  east : East → BoundaryPiece Y
  compatible : West → East → Prop
  cutting {i j} : compatible i j → Cutting (west i) (east j)

namespace CutFamily

variable (R : CutFamily Y)

def splitDiagram (h : PhaseMode) : SplitSeam.{0} where
  toSeam := incidenceDiagram h Y
  West := R.West
  East := R.East
  WestMark i p := Expression ctx⟦⟧.color ((R.west i).west p)
  EastMark j p := Expression ctx⟦⟧.color ((R.east j).east p)
  canJoin := R.compatible

def incidenceData (h : PhaseMode) : IncidenceData h Y (R.splitDiagram h) where
  eye := id
  west := R.west
  east := R.east
  cutting := R.cutting

def slotLabel (k : (R.splitDiagram h).Key) :
    Expression ctx⟦⟧.color ((R.incidenceData h).markedBoundary k.slot) :=
  match k with
  | .act k => k
  | .west k => k
  | .east k => k

def cutAction (h : PhaseMode) : CutAction h Y (R.splitDiagram h) where
  toIncidenceData := R.incidenceData h
  values k := (R.slotLabel k).erase

end CutFamily

namespace Cutting

variable {P Q : BoundaryPiece Y} (S : Cutting P Q)

def cutFamily : CutFamily Y where
  West := Unit
  East := Unit
  west _ := P
  east _ := Q
  compatible _ _ := True
  cutting _ := S

abbrev splitDiagram (h : PhaseMode) := S.cutFamily.splitDiagram h

abbrev cutAction (h : PhaseMode) := S.cutFamily.cutAction h

end Cutting
end Geometry.Skein.SeamAction

end

end OAI

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle

variable {Y : Manifold.Collars.OrientedManifold 2}

namespace BoundaryPiece

def singletonFamily (P : BoundaryPiece Y) (b : Bool) : CutFamily Y where
  West := cond b Empty Unit
  East := cond b Unit Empty
  west _ := P
  east _ := P
  compatible _ _ := False
  cutting h := h.elim

end BoundaryPiece

end

end OAI.Geometry.Skein.SeamAction

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot
open _root_.CategoryTheory

namespace CategoryTheory.DG.SplitSeam

theorem track (d : SplitSeam.{0}) :
    PreservesAnchors (intervalColorAnchorSystem d.toSeam) d.anchorSystem d.arrowWordMap :=
  fun _ => rfl

end CategoryTheory.DG.SplitSeam

namespace Geometry.Skein.SeamAction.CutAction
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {d : SplitSeam.{0}}
  (R : CutAction h Y d)
variable {x : TermContext d.toSeam.ArrowColor} {c : d.toSeam.ArrowColor}

theorem tap_cylinder {t : SubstitutionSystem.Term x c}
    (a : Schedule (intervalColorAnchorSystem d.toSeam) t) :
    R.placementSystem.placement (a.map d.track) = R.markingAssignment.realization.placement a := by
  refine Placement.ext rfl ?_
  intro i hi hi'
  apply Embedding.ext
  refine Eq.trans ?_ (R.markingAssignment.leg a i hi').symm
  funext ⟨y, u⟩
  exact (R.placementSystem.embedding_matches ((a.map d.track).edgeLayout i hi)).slot () y u

theorem cylinder_term (t : SubstitutionSystem.Term x c) :
    R.rename.term (d.arrowWordMap.rename.term t) = R.markingAssignment.intervalColorRename.term
      t := by
  refine (intervalColorKeyColors d.toSeam).term_ext (a := d.arrowWordMap.rename.comp R.rename)
    (b := R.markingAssignment.intervalColorRename) ?_ ?_ t
  · intro x c t p
    obtain ⟨a⟩ := p.schedule (intervalColorAnchorSystem _)
    exact (R.erase_eq (a.map d.track)).symm.trans <|
      (congrArg Placement.erase (R.tap_cylinder a)).trans (R.markingAssignment.erase a)
  · intro k
    exact (R.rename_key (.act (Seam.Generator.name k))
      (TermContext.nil.post _)).trans (R.markingAssignment.cutHeight k TermContext.nil).symm

theorem cylinder_raw :
    d.arrowWordMap.rename.raw ⋙ R.rename.raw = R.markingAssignment.intervalColorRename.raw :=
  SubstitutionMap.raw_eq_of_term (r := d.arrowWordMap.rename.comp R.rename) (fun _ => rfl)
    (fun _ _ t => heq_of_eq (R.cylinder_term t))

theorem cylinder_square :
    d.arrowWordMap.rename.functor ⋙ R.rename.functor =
      R.markingAssignment.intervalColorRename.functor := by
  simpa only [SubstitutionMap.functor, TermContext.normalization_eq_id,
      CategoryTheory.Functor.comp_id] using R.cylinder_raw

end Geometry.Skein.SeamAction.CutAction

end

end OAI

/-!
## Crossing from one `SplitSeam` setting to another

Horizontal change, with matching marks.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Function
open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SplitSeam.Slot
open _root_.CategoryTheory

variable {h : PhaseMode} {X Y : Geometry.Manifold.Collars.OrientedManifold 2} {d e : SplitSeam.{0}}

theorem CategoryTheory.DG.SplitSeam.Change.track (f : d.Change e) :
    PreservesAnchors d.anchorSystem e.anchorSystem f.wordMap := by
  rintro (_|_|_) <;> rfl

namespace Geometry.Skein.SeamAction

structure MapOfCutData (R : IncidenceData h X d) (T : IncidenceData h Y e)
    (k : Manifold.Collars.OrientedEmbedding X Y) (f : d.Change e) where
  route (p) : PushesMarking k (R.eye p) (T.eye (f.node p))
  west (i) : PieceEmbedding k (R.west i) (T.west (f.west i))
  east (j) : PieceEmbedding k (R.east j) (T.east (f.east j))
  cutEmbedding {i j} (a : d.canJoin i j) : CutEmbedding k (R.cutting a) (T.cutting (f.map_canJoin a))
  left {i j} (a : d.canJoin i j) : (cutEmbedding a).west = west i
  right {i j} (a : d.canJoin i j) : (cutEmbedding a).east = east j

namespace MapOfCutData
variable {k : Manifold.Collars.OrientedEmbedding X Y} {f : d.Change e}

section
variable {R : IncidenceData h X d} {T : IncidenceData h Y e} (C : MapOfCutData R T k f)

def boundaryMap : (c : d.Slot) → UnaryEmbedding (R.markedBoundary c) (T.markedBoundary (f.slot c))
  | .arrow p q => cylinderRoute (C.route p) (C.route q)
  | .west i p => (C.west i).route false (C.route p)
  | .east j p => (C.east j).route true (C.route p)
  | .join _ _ a => (C.cutEmbedding a).route h

theorem slot (c) (x t) :
    (C.boundaryMap c).ambient.f ((R.window c).slot (x, t)) =
      (T.window (f.slot c)).slot (k.f x, t) := by
  cases c <;> exact (C.boundaryMap _).slot x t

def shift (c) (x : (R.window c).core) : (T.window (f.slot c)).core :=
  ⟨_, (C.boundaryMap c).core x.prop⟩

def move : R.CorePoint → T.CorePoint
  | .inl ⟨i,x⟩ => .inl ⟨f.west i,⟨_,(C.west i).core false x.prop⟩⟩
  | .inr ⟨j,x⟩ => .inr ⟨f.east j,⟨_,(C.east j).core true x.prop⟩⟩

theorem corePoint_shift (c) (x) :
    T.corePoint (f.slot c) (C.shift c x) = C.move (R.corePoint c x) := by
  cases c with
  | arrow => exact (x.prop ⟨_,rfl⟩).elim
  | west => rfl
  | east => rfl
  | join i j a =>
    let b := f.map_canJoin a
    obtain ⟨y, rfl⟩ := (R.cutting a).embedSideCore.surjective x
    rcases y with x | x
    · change _ = C.move (R.corePoint (Slot.join i j a) ((R.cutting a).insertCore false x))
      rw [R.corePointL]
      refine Eq.trans ?_ (T.corePointL b ⟨_, (C.west i).core false x.prop⟩)
      exact congrArg (T.corePoint _) <| Subtype.ext <|
        ((C.cutEmbedding a).left x.val).trans (congrArg (fun u => ((T.cutting b).insert false).f
          (PieceEmbeddingAt.place u |>.f <| x.val)) (C.left a))
    · change _ = C.move (R.corePoint (Slot.join i j a) ((R.cutting a).insertCore true x))
      rw [R.corePointR]
      refine Eq.trans ?_ (T.corePointR b ⟨_, (C.east j).core true x.prop⟩)
      exact congrArg (T.corePoint _) <| Subtype.ext <|
        ((C.cutEmbedding a).right x.val).trans (congrArg (fun u => ((T.cutting b).insert true).f
          (PieceEmbeddingAt.place u |>.f <| x.val)) (C.right a))

theorem slot_pass {c d' : d.Slot} (p : EdgeLayout d.anchorSystem c d') (x t) :
    (R.placementSystem.embedding p).ambient.f ((R.window c).slot (x, t)) =
      (R.window d').slot (x, (p.profiles ()).bandMap t) :=
  (R.placementSystem.embedding_matches p).slot () x t

theorem corePoint_pass {c d' : d.Slot} (p : EdgeLayout d.anchorSystem c d')
    (x : (R.window c).core) :
    R.corePoint d' ⟨_, (R.placementSystem.embedding p).core x.prop⟩ = R.corePoint c x :=
  ((R.placementSystem.embedding_matches p).core x).symm

theorem place_pass {c d' : d.Slot} (p : EdgeLayout d.anchorSystem c d') (x) :
    (C.boundaryMap d').ambient.f ((R.placementSystem.embedding p).ambient.f x) =
      (T.placementSystem.embedding (p.map f.track)).ambient.f ((C.boundaryMap c).ambient.f x) := by
  by_cases hx : x ∈ range (R.window c).slot
  · obtain ⟨⟨y, t⟩, rfl⟩ := hx
    erw [slot_pass (R := R), C.slot d', C.slot c, slot_pass (R := T)]
    rfl
  have e : T.corePoint _ (C.shift d' ⟨_, (R.placementSystem.embedding p).core hx⟩) =
      T.corePoint _ (C.shift c ⟨x, hx⟩) := by
    rw [C.corePoint_shift, C.corePoint_shift, corePoint_pass (R := R) p ⟨x, hx⟩]
  exact congrArg Subtype.val (T.corePoint_inj _ (e.trans (corePoint_pass _ _).symm))

theorem match_attachmentMovie {x : TermContext d.Slot} {c : d.Slot}
    {t : SubstitutionSystem.Term x c}
    (a : Schedule d.anchorSystem t) :
    UnaryEmbedding.Match (fun i => C.boundaryMap (x.color i)) (C.boundaryMap c)
      (R.placementSystem.placement a) (T.placementSystem.placement (a.map f.track)) :=
  ⟨rfl, fun i hi _ => C.place_pass (a.edgeLayout i hi)⟩

def pin (c) : UnaryTerm (R.markedBoundary c) (T.markedBoundary (f.slot c)) :=
  (C.boundaryMap c).classArrow

end

variable {R : CutAction h X d} {T : CutAction h Y e}
variable (C : MapOfCutData R.toIncidenceData T.toIncidenceData k f)

def Aligned (R : CutAction h X d) (T : CutAction h Y e)
    (C : MapOfCutData R.toIncidenceData T.toIncidenceData k f) : Prop :=
  ∀ j : d.Key,
    HEq ((C.pin j.slot).apply (R.values j)) (T.values (f.key j))

private theorem key_aux (p : SplitSeam.Key d)
    (q : SplitSeam.Key e)
    (hslot : f.slot p.slot = q.slot)
    (hexpr : HEq (f.wordMap.rename.term (d.keyColors.key p TermContext.nil))
      (e.keyColors.key q (TermContext.nil.post f.slot)))
    (hvalue : HEq ((C.pin p.slot).apply (R.values p)) (T.values q)) :
    UnaryTerm.Commutes R.rename (f.wordMap.rename.comp T.rename) C.pin
      (d.keyColors.key p TermContext.nil) := by
  rw [UnaryTerm.Commutes, R.rename_key, Inset.weakenClosed, ← UnaryTerm.substitute_apply]
  suffices mapped :
      T.rename.term (f.wordMap.rename.term (d.keyColors.key p TermContext.nil)) =
      Inset.weakenClosed _ ((C.pin p.slot).apply (R.values p)) by
    exact (Eq.trans (congrArg (fun t => Inset.substitute t (UnaryTerm.row C.pin TermContext.nil))
          mapped)
      (Inset.weakenClosed_substitute ..)).symm
  suffices aux :
      ∀ (c : e.Slot) (t : SubstitutionSystem.Term (TermContext.nil.post f.slot) c)
        (v : SubstitutionSystem.Term TermContext.nil (T.markedBoundary c)),
        f.slot p.slot = c → HEq (f.wordMap.rename.term (d.keyColors.key p TermContext.nil)) t →
        HEq ((C.pin p.slot).apply (R.values p)) v →
        T.rename.term t = Inset.weakenClosed _ v →
        T.rename.term (f.wordMap.rename.term (d.keyColors.key p TermContext.nil)) =
          Inset.weakenClosed _ ((C.pin p.slot).apply (R.values p)) by
    exact aux q.slot _ _ hslot hexpr hvalue (T.rename_key q _)
  rintro c t v rfl ht hv he
  rwa [eq_of_heq ht, eq_of_heq hv]

theorem rename_natural_of_aligned (align : Aligned R T C) :
    UnaryTerm.Natural R.rename (f.wordMap.rename.comp T.rename) C.pin := by
  intro x c t
  refine d.keyColors.induction (fun t => UnaryTerm.Commutes R.rename
      (f.wordMap.rename.comp T.rename) C.pin t) ?_ ?_ ?_ t
  · intro x c t p
    obtain ⟨a⟩ := p.schedule d.anchorSystem
    change (C.pin c).apply (R.rename.term t) =
      Inset.substitute (T.rename.term (f.wordMap.expr t)) _
    rw [← R.erase_eq a, ← T.erase_eq (a.map f.track)]
    exact (C.match_attachmentMovie a).erase
  · intro j
    exact C.key_aux j (f.key j) (by cases j <;> rfl) (by cases j <;> rfl) (align j)
  · intro x y c t g hg ht hi
    exact UnaryTerm.Commutes.substitute ht ⟨g, hg⟩ hi

end MapOfCutData

namespace CutFamily

structure Step (k : Manifold.Collars.OrientedEmbedding X Y) (R : CutFamily X)
    (T : CutFamily Y) where
  w : R.West → T.West
  e : R.East → T.East
  ok {i j} : R.compatible i j → T.compatible (w i) (e j)
  west (i) : PieceEmbedding k (R.west i) (T.west (w i))
  east (j) : PieceEmbedding k (R.east j) (T.east (e j))
  cutEmbedding {i j} (a : R.compatible i j) : CutEmbedding k (R.cutting a) (T.cutting (ok a))
  left {i j} (a : R.compatible i j) : (cutEmbedding a).west = west i
  right {i j} (a : R.compatible i j) : (cutEmbedding a).east = east j

namespace Step
variable {k : Manifold.Collars.OrientedEmbedding X Y} {R : CutFamily X} {T : CutFamily Y}
variable (s : Step k R T)
variable {n : SurfacePoints h X → SurfacePoints h Y} (hn : ∀ p, PushesMarking k p (n p))

def change : (R.splitDiagram h).Change (T.splitDiagram h) where
  node := n
  mark := (cylinderRoute (hn _) (hn _)).sendExpression
  closed _ := trivial
  west := s.w
  east := s.e
  westMark := ((s.west _).route false (hn _)).sendExpression
  eastMark := ((s.east _).route true (hn _)).sendExpression
  map_canJoin := s.ok

def mapOfCutData : MapOfCutData (R.incidenceData h) (T.incidenceData h) k (s.change hn) :=
  ⟨hn, s.west, s.east, s.cutEmbedding, s.left, s.right⟩

theorem aligned :
    MapOfCutData.Aligned (R.cutAction h) (T.cutAction h) (s.mapOfCutData hn) := by
  intro j
  have q := ((s.mapOfCutData hn).boundaryMap j.slot).erase_sendExpression (R.slotLabel j)
  cases j <;> exact heq_of_eq q.symm

end Step
end CutFamily

def CutEmbeddingAt.step {P Q : BoundaryPiece X} {P' Q' : BoundaryPiece Y}
    {S : Cutting P Q} {T : Cutting P' Q'}
    {k : Manifold.Collars.OrientedEmbedding X Y} (w : CutEmbedding k S T) :
    CutFamily.Step k S.cutFamily T.cutFamily where
  w := id
  e := id
  ok _ := trivial
  west _ := w.west
  east _ := w.east
  cutEmbedding _ := w
  left _ := rfl
  right _ := rfl

end Geometry.Skein.SeamAction

end

end OAI
