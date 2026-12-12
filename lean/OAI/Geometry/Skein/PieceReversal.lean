import OAI.CategoryTheory.DG.DoubledComparison
import OAI.Geometry.Skein.Collar.NormalizedReflection
import OAI.Geometry.Skein.Collar.ReflectionAndErasure
import OAI.Geometry.Skein.SeamAction.SideActions

/-!
Reversing a boundary piece gives a natural isomorphism of the two side actions.
-/

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

open OAI.CategoryTheory.DG.DGCat

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2} {V W U : Type}
  {p : V → SurfacePoints h Y} {q : W → SurfacePoints h Y'} {r : U → SurfacePoints h Y''}
  {k : Manifold.Collars.OrientedEmbedding Y Y'} {l : Manifold.Collars.OrientedEmbedding Y' Y''}
  {j : V → W} {j' : W → U}

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Reflection E)

variable {x y z w : TermContext (BoundaryColor h)} {f : x ⟶ (minus h).functor.obj y}

def reverseAction (a : Active f) :
    opp.obj (E.obj x) ⟶ E.obj y :=
  opp.map (E.map a) ≫ t.hom.app y

theorem reverseAction_iso (a : Active f) (i : IsIso f) :
    IsIso (reverseAction t a) := by
  have : IsIso (E.map a) :=
    (E.activeCat.mapIso (ActiveCat.ofIso (x := ⟨x⟩) (y := ⟨_⟩) (asIso f))).isIso_hom
  have : IsIso (t.hom.app y) := SplitDiagram.app_iso _
  unfold reverseAction
  infer_instance

theorem reverseAction_natural {g : z ⟶ (minus h).functor.obj w}
    {i : x ⟶ z} {m : y ⟶ w}
    (a : Active f) (b : Active g)
    (c : Active i) (d : Active m)
    (s : f ≫ (minus h).functor.map m = i ≫ g) :
    reverseAction t a ≫ E.map d = opp.map (E.map c) ≫ reverseAction t b := by
  have q : opp.map (E.map ((minus_preservesCuts h).active d)) ≫ t.hom.app w =
      t.hom.app y ≫ E.map d :=
    t.hom.natural d
  unfold reverseAction
  rw [assoc, ← q, ← assoc, ← opp.map_comp, ← assoc, ← opp.map_comp, ← E.map_comp, ← E.map_comp]
  simp only [s]

def actionDiagramNegative (p : V → SurfacePoints h Y) (t : Reflection E) :
    (PathColor.reflected V).obj (actionDiagram p E) ⟶ actionDiagram p E :=
  ((((PathColor.reverse_preservesSlots V).toPreservesCuts.comp
          (markingDiagram_tight p).toPreservesCuts).pullNat DGCat
      ((markingDiagram_tight p).toPreservesCuts.comp (minus_preservesCuts h))
      (reverseMap p) (reverseMap_active p)).app ((SplitDiagram.post _ opp).obj E)) ≫
    ((markingDiagram_tight p).toPreservesCuts.pull DGCat).map t.hom

theorem actionDiagramNegative_natural (u : PushesMarkings k p q j) (x) :
    (actionDiagramNegative p t).app x ≫ (u.move E).app x =
      opp.map ((u.move E).app ((PathColor.reverse V).obj x)) ≫
        (actionDiagramNegative q t).app ((PathColor.change j).obj x) :=
  reverseAction_natural t
    (reverseMap_active p x) (reverseMap_active q ((PathColor.change j).obj x))
    (markingTransformation_active u ((PathColor.reverse V).obj x))
      (markingTransformation_active u x)
    (reverseMap_square u x)

end

end OAI.Geometry.Skein.SeamAction

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SplitSeam OAI.CategoryTheory.DG.SubstitutionSystem
  OAI.CategoryTheory.DG.WordGrammar

namespace CategoryTheory.DG.SplitSeam.Reverse

variable {d e : SplitSeam.{0}} (r : d.Reverse e)
    {c z : d.Slot} {x : TermContext d.Slot}

theorem endAt_slot (c : d.Slot) (b : Bool) :
    endAt (r.slot c).uniqueEdge b = r.vertex (endAt c.uniqueEdge (!b)) := by
  cases c <;> cases b <;> rfl

theorem anchor (c : d.Slot) (b : Bool) :
    (r.slot c).anchor b ↔ c.anchor (!b) := by
  cases c <;> cases b <;>
    constructor <;> intro h <;> cases h <;> rfl

theorem scale (c : d.Slot) :
    e.anchorSystem.scale (r.slot c).uniqueEdge = d.anchorSystem.scale c.uniqueEdge := by
  cases c <;> rfl

def revEdgeLayout (p : EdgeLayout d.anchorSystem c z) :
    EdgeLayout e.anchorSystem (r.slot c) (r.slot z) where
  dest _ := ()
  profiles _ := (p.profiles ()).reversal
  keeps _ b h := by
    change endAt (r.slot c).uniqueEdge b = endAt (r.slot z).uniqueEdge b
    rw [endAt_slot, endAt_slot]
    exact congrArg r.vertex (p.keeps () (!b) ((r.anchor _ _).mp h))
  fixesEnd _ b h := by
    have k := (p.fixesEnd () (!b) ((r.anchor _ _).mp h)).reversal
    rw [Bool.not_not] at k
    change CollarProfile.FixesEnd _ _
      (e.anchorSystem.scale (r.slot c).uniqueEdge / e.anchorSystem.scale (r.slot z).uniqueEdge)
    rw [r.scale, r.scale]
    exact k
  separated ne := (ne (Subsingleton.elim ..)).elim

private theorem unvar {l : Letter x} {i}
    (h : (r.letter l).sym = .var i ()) : l.sym = .var i () := by
  rcases l with ⟨(_|_),_⟩ <;> cases h; rfl

def revSchedule {t : Term x c} (a : Schedule d.anchorSystem t) :
    Schedule e.anchorSystem (r.rename.term t) where
  edgeLayout i hi := r.revEdgeLayout (a.edgeLayout i hi)
  keyFree := by
    rintro ⟨⟩ l h
    rw [word, List.mem_map] at h
    obtain ⟨l, h, rfl⟩ := h
    obtain ⟨i, _, e⟩ := a.keyFree () l (List.mem_reverse.mp h)
    exact ⟨i, (), congrArg r.symbol e⟩
  routed _ _ _ _ _ _ _ := Subsingleton.elim ..
  order := by
    rintro ⟨⟩
    rw [word, List.pairwise_map, List.pairwise_reverse]
    exact (a.order ()).imp fun h i hi _ j hj _ e e' =>
      (h j hj () i hi () (r.unvar e') (r.unvar e)).reversal

end CategoryTheory.DG.SplitSeam.Reverse

namespace Geometry.Skein.SeamAction

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2}

namespace BoundaryPiece

variable (P : BoundaryPiece Y)

def flip (P : BoundaryPiece Y) (h : PhaseMode) :
    ((P.singletonFamily false).splitDiagram h).Reverse ((P.singletonFamily true).splitDiagram
        h) where
  node := id
  west := id
  east := id
  mark := fun {p q} => cylinderReverse p q
  westMark := fun {_ p} => boundaryPieceReverse P false p
  eastMark := fun {_ p} => boundaryPieceReverse P true p
  map_canJoin := id

local notation "W" => CutFamily.cutAction (P.singletonFamily false) h
local notation "Eas" => CutFamily.cutAction (P.singletonFamily true) h
local notation "d" => CutFamily.splitDiagram (P.singletonFamily false) h
local notation "e" => CutFamily.splitDiagram (P.singletonFamily true) h
local notation "r" => flip P h

def reversalRelay (P : BoundaryPiece Y) (h : PhaseMode) :
    (c : ((P.singletonFamily false).splitDiagram h).Slot) →
    UnaryEmbedding (((P.singletonFamily false).cutAction h).markedBoundary c)
      (((P.singletonFamily true).cutAction h).markedBoundary ((flip P h).slot c)).minus
  | .arrow p q => cylinderFlip p q
  | .west _ p => boundaryPieceFlip P false p
  | .east _ p => boundaryPieceFlip P true p
  | .join _ _ a => a.elim

theorem reversalRelay_twoWay (c : (d).Slot) : (P.reversalRelay h c).Invertible := by
  cases c with
  | arrow => exact cylinderFlip_twoWay ..
  | west => exact boundaryPieceFlip_twoWay ..
  | east => exact boundaryPieceFlip_twoWay ..
  | join _ _ a => exact a.elim

theorem reversalRelay_slot (c : (d).Slot) (x t) :
    (P.reversalRelay h c).ambient.f (((W).window c).slot (x, t)) =
      ((Eas).window ((r).slot c)).slot (x, Band.reflect t) := by
  cases c with
  | arrow => rfl
  | west _ p => exact (boundaryPieceFlip P false p).slot ..
  | east _ p => exact (boundaryPieceFlip P true p).slot ..
  | join _ _ a => exact a.elim

private def shift : (W).CorePoint → (Eas).CorePoint
  | .inl ⟨i,x⟩ =>
      .inr ⟨i, ⟨_, (boundaryPieceFlip P false (h := h) 0).core x.prop⟩⟩
  | .inr ⟨j,x⟩ =>
      .inl ⟨j, ⟨_, (boundaryPieceFlip P true (h := h) 0).core x.prop⟩⟩

private theorem reversalRelay_corePoint (c : (d).Slot) (x : ((W).window c).core) :
    (Eas).corePoint ((r).slot c) ⟨_, (P.reversalRelay h c).core x.prop⟩ =
      shift P (h := h) ((W).corePoint c x) := by
  cases c with
  | arrow => exact (x.prop ⟨_,rfl⟩).elim
  | west => rfl
  | east => rfl
  | join _ _ a => exact a.elim

theorem reversalRelay_pass {c z} (p : EdgeLayout (d).anchorSystem c z) (x) :
    (P.reversalRelay h z).ambient.f (((W).placementSystem.embedding p).ambient.f x) =
      ((Eas).placementSystem.embedding ((r).revEdgeLayout p)).ambient.f
        ((P.reversalRelay h c).ambient.f x) := by
  by_cases hx : x ∈ Set.range ((W).window c).slot
  · obtain ⟨⟨y, t⟩, rfl⟩ := hx
    erw [MapOfCutData.slot_pass (R := (W).toIncidenceData) p, P.reversalRelay_slot,
        P.reversalRelay_slot,
      MapOfCutData.slot_pass (R := (Eas).toIncidenceData) ((r).revEdgeLayout p)]
    exact congrArg (fun t => ((Eas).window ((r).slot z)).slot (y, t))
      ((p.profiles ()).bandMap_reversal t).symm
  have u : (Eas).corePoint ((r).slot z)
        ⟨_, (P.reversalRelay h z).core (((W).placementSystem.embedding p).core hx)⟩ =
      (Eas).corePoint ((r).slot c) ⟨_, (P.reversalRelay h c).core hx⟩ := by
    rw [reversalRelay_corePoint _ z ⟨_, ((W).placementSystem.embedding p).core hx⟩,
      reversalRelay_corePoint _ c ⟨x, hx⟩,
      MapOfCutData.corePoint_pass (R := (W).toIncidenceData) p ⟨x, hx⟩]
  exact congrArg Subtype.val ((Eas).corePoint_inj _ <|
    u.trans (MapOfCutData.corePoint_pass ((r).revEdgeLayout p) _).symm)

theorem reversalRelay_match {x : TermContext (d).Slot} {c} {w : Term x c}
    (a : Schedule (d).anchorSystem w) :
    UnaryEmbedding.Match (fun i => P.reversalRelay h (x.color i)) (P.reversalRelay h c)
      ((W).placementSystem.placement a)
      (PhaseChange.minus.placement ((Eas).placementSystem.placement ((r).revSchedule a))) :=
  ⟨rfl, fun i hi _ => P.reversalRelay_pass (a.edgeLayout i hi)⟩

theorem reversalRelay_mark (k : (d).Key) :
    HEq (ClosedExpression.switched (CutFamily.slotLabel _ ((r).key k)) .minus)
      ((P.reversalRelay h k.slot).sendClosedExpression (CutFamily.slotLabel _ k)) := by
  cases k with
  | act v => exact heq_of_eq (cylinderReverse_switched _ _ v)
  | west v => exact heq_of_eq (boundaryPieceReverse_switched P false _ v)
  | east v => exact heq_of_eq (boundaryPieceReverse_switched P true _ v)

private theorem reversalRelay_key (k : (d).Key) (x) :
    (minus h).term
      ((Eas).rename.term ((r).rename.term ((d).keyColors.key k x))) =
      Inset.weakenClosed _ ((P.reversalRelay h k.slot).classArrow.apply ((W).values k)) := by
  have aux :
      ∀ (c : (e).Slot)
        (v : Term (x.post (r).slot) c) (s : ClosedExpression ((Eas).markedBoundary c)),
        ((r).slot k.slot = c) →
        HEq ((r).rename.term ((d).keyColors.key k x)) v →
        (Eas).rename.term v = Inset.weakenClosed _ s.erase →
        HEq (s.switched .minus) ((P.reversalRelay h k.slot).sendClosedExpression (CutFamily.slotLabel _ k)) →
        (minus h).term
          ((Eas).rename.term ((r).rename.term ((d).keyColors.key k x))) =
          Inset.weakenClosed _ ((P.reversalRelay h k.slot).classArrow.apply ((W).values k)) := by
    rintro c v s rfl hv he hs
    rw [eq_of_heq hv, he]
    apply SubstitutionMap.constantTerm_image
    refine (s.heq_erase_switched .minus).symm.trans ?_
    rw [eq_of_heq hs]
    exact heq_of_eq ((P.reversalRelay h k.slot).sendClosedExpression_erase _)
  exact aux _ _ (CutFamily.slotLabel _ ((r).key k)) ((r).slot_key k).symm
    (by cases k <;> rfl) ((Eas).rename_key ((r).key k) _) (P.reversalRelay_mark k)

theorem reversalRelay_natural :
    UnaryTerm.Natural (W).rename ((r).rename.comp ((Eas).rename.comp (minus h)))
      (fun c => (P.reversalRelay h c).classArrow) := by
  intro x c w
  refine (d).keyColors.induction (fun t => UnaryTerm.Commutes (W).rename
    ((r).rename.comp ((Eas).rename.comp (minus h))) (fun c => (P.reversalRelay h c).classArrow) t)
    ?_ ?_ ?_ w
  · intro x c w p
    obtain ⟨a⟩ := p.schedule ((P.singletonFamily false).splitDiagram h).anchorSystem
    change (P.reversalRelay h c).classArrow.apply ((W).rename.term w) =
      Inset.substitute ((minus h).term ((Eas).rename.term ((r).rename.term w))) _
    rw [← (W).erase_eq a, ← (Eas).erase_eq ((r).revSchedule a)]
    have he : (minus h).term (x := (x.post (r).slot).post (Eas).markedBoundary)
        (c := (Eas).markedBoundary ((r).slot c)) (((Eas).placementSystem.placement ((r).revSchedule a)).erase) =
        (PhaseChange.minus.placement ((Eas).placementSystem.placement ((r).revSchedule a))).erase :=
      PhaseChange.minus.placementClass_placement _
    rw [he]
    exact (P.reversalRelay_match a).erase
  · intro k
    change (P.reversalRelay h k.slot).classArrow.apply ((W).rename.term
        ((d).keyColors.key k TermContext.nil)) =
      Inset.substitute ((minus h).term
        ((Eas).rename.term ((r).rename.term ((d).keyColors.key k TermContext.nil)))) _
    rw [reversalRelay_key, Inset.weakenClosed_substitute, (W).rename_key, Inset.weakenClosed,
        ← UnaryTerm.substitute_apply]
    rfl
  · intro x y c t f hf ht hi
    exact UnaryTerm.Commutes.substitute ht ⟨f, hf⟩ hi

open _root_.CategoryTheory

variable (h)

private theorem rename_comp_minus_functor :
    (r).rename.functor ⋙ (Eas).rename.functor ⋙ (minus h).functor =
      ((r).rename.comp ((Eas).rename.comp (minus h))).raw := by
  simp only [SubstitutionMap.functor_eq_raw]; rfl

def flipBoundaryPiece : (W).rename.functor ⟶
    (r).rename.functor ⋙ (Eas).rename.functor ⋙ (minus h).functor :=
  UnaryTerm.Natural.natTrans P.reversalRelay_natural ((W).rename.functor_eq_raw)
    (P.rename_comp_minus_functor h)

theorem flipBoundaryPiece_active (x) : Active ((P.flipBoundaryPiece h).app x) :=
  UnaryTerm.Natural.active_natTrans P.reversalRelay_natural ((W).rename.functor_eq_raw)
    (P.rename_comp_minus_functor h) x

theorem flipBoundaryPiece_iso (x) : IsIso ((P.flipBoundaryPiece h).app x) :=
  UnaryTerm.Natural.iso_natTrans P.reversalRelay_natural (fun c => (P.reversalRelay_twoWay c).pin)
    ((W).rename.functor_eq_raw) (P.rename_comp_minus_functor h) x

end BoundaryPiece
end Geometry.Skein.SeamAction

end

end OAI

namespace OAI.Geometry.Skein.SeamAction

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnhancedSewing PhasedTangle FramedFamily Collar
open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category Functor
open OAI.CategoryTheory.DG.SubstitutionSystem OAI.CategoryTheory.DG.WordGrammar
  OAI.CategoryTheory.DG.VertexString OAI.CategoryTheory.DG.SplitSeam

section
variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {V : Type}
  (p : V → SurfacePoints h Y)

def reversalComparison :
    AlgebraDiagram.Indexing.Map id (actionRestriction p false) ((actionRestriction p true).into
        (minus_preservesCuts h)) :=
  (PathColor.plus V).whisker
    ((PathColor.reverse_preservesSlots V).toPreservesCuts.comp
        (markingDiagram_tight p).toPreservesCuts)
    ((markingDiagram_tight p).toPreservesCuts.comp (minus_preservesCuts h))
    (reverseMap p) (reverseMap_active p)

theorem reversalComparison_pairInputs (v w : V) :
    (reversalComparison p).app tune⟦v, w⟧ = (cylinderFlip (p w) (p v)).classArrow.singletonMap :=
  reverseMap_one p ((PathColor.plus V).obj tune⟦v, w⟧).obj.color

end

section
universe v u
variable {J : Type u} [Category.{v} J] [HasProjections J]
    {V W : Type} {A A' : AlgebraDiagram.Indexing V J} {B B' : AlgebraDiagram.Indexing W J}
      {i : V → W}

private def transportComparisonData (a : AlgebraDiagram.Indexing.ComparisonData i A B)
    (e : A = A') (f : B = B') :
    AlgebraDiagram.Indexing.ComparisonData i A' B' where
  app x := (congrArg (·.obj x) e) ▸ (congrArg (·.obj (x.relabel i)) f) ▸ a.app x
  fst := by subst e; subst f; exact a.fst
  snd := by subst e; subst f; exact a.snd

end

section
variable {J : Type*} [Category* J] [HasProjections J]
    {d e : SplitSeam.{0}} {s : d.Slot → e.Slot} {R : SubstitutionMap s}
    {j : d.Node → e.Node} {b c : Bool}
    (m : PreservesStrings R j b c)
    {F : TermContext d.Slot ⥤ J} {G : TermContext e.Slot ⥤ J}
    (U : PreservesCuts F) (V : PreservesCuts G)
    (α : F ⟶ R.functor ⋙ G)
    (ha : ∀ x, Active (α.app x))

private theorem isIso_moduleMap_app (i : ∀ x, IsIso (α.app x))
    {k : d.SideIndex b} {t : e.SideIndex c}
    (h : ∀ p, s (moduleSlot b k p) = moduleSlot c t (j p)) (x) :
    IsIso ((m.moduleMap U V α ha h).app x) := by
  have := m.moduleComparison_iso h x
  rw [m.moduleMap_app]
  infer_instance

end

namespace BoundaryPiece

variable {Y : Manifold.Collars.OrientedManifold 2} (P : BoundaryPiece Y) (h : PhaseMode)

local notation "W" => CutFamily.cutAction (P.singletonFamily false) h
local notation "Eas" => CutFamily.cutAction (P.singletonFamily true) h

local notation "r" => flip P h
local notation "peelStrand" => reversalComparison (@id (SurfacePoints h Y))

private abbrev actionComponent :=
  (r).preservesStrings.algebraMap
    (W).rename.preservesSlots.toPreservesCuts
    ((Eas).rename.preservesSlots.toPreservesCuts.comp (minus_preservesCuts h))
    (P.flipBoundaryPiece h) (P.flipBoundaryPiece_active h)

private theorem actionComponent_pairInputs (p q : SurfacePoints h Y) :
    (P.actionComponent h).app tune⟦p, q⟧ = (cylinderFlip q p).classArrow.singletonMap := by
  change (cylinderFlip q p).classArrow.singletonMap ≫ ((Eas).rename.functor ⋙ (minus h).functor).map
    ((r).algebraComparison.app tune⟦p, q⟧) = _
  rw [(((r).preservesStrings.algebraComparison_isEqToHom_singleEdge p q).map
        ((Eas).rename.functor ⋙ (minus h).functor)).unique (.id _)]
  exact comp_id (cylinderFlip q p).classArrow.singletonMap

private theorem actionComponent_eq (x) :
    (P.actionComponent h).app x = (peelStrand).app x :=
  (transportComparisonData (P.actionComponent h).comparisonData ((W).change_preserves_side false)
    (congrArg (·.into (minus_preservesCuts h)) ((Eas).change_preserves_side true))).check
    (peelStrand).comparisonData
    (fun p q => (P.actionComponent_pairInputs h p q).trans
        (reversalComparison_pairInputs id p q).symm)
    x

private abbrev reversalOfDiagram :=
  (r).preservesStrings.moduleMap
    (W).rename.preservesSlots.toPreservesCuts
    ((Eas).rename.preservesSlots.toPreservesCuts.comp (minus_preservesCuts h))
    (P.flipBoundaryPiece h) (P.flipBoundaryPiece_active h)
    (k := ()) (t := ()) (fun _ => rfl)

def reversalTransform :
    ModuleDiagram.Indexing.Map (peelStrand)
      (P.pieceAction h false) ((P.pieceAction h true).into (minus_preservesCuts h)) where
  app := (P.reversalOfDiagram h).app
  active := (P.reversalOfDiagram h).active
  nat := (P.reversalOfDiagram h).nat
  snd := (P.reversalOfDiagram h).snd
  fst p := by
    rw [← P.actionComponent_eq h]
    exact (P.reversalOfDiagram h).fst p

theorem reversalTransform_iso (x) : IsIso ((P.reversalTransform h).app x) :=
  isIso_moduleMap_app (r).preservesStrings
    (W).rename.preservesSlots.toPreservesCuts
    ((Eas).rename.preservesSlots.toPreservesCuts.comp (minus_preservesCuts h))
    (P.flipBoundaryPiece h) (P.flipBoundaryPiece_active h) (P.flipBoundaryPiece_iso h)
    (k := ()) (t := ()) (fun _ => rfl) x

theorem reversalTransform_vertex (p : SurfacePoints h Y) :
    (P.reversalTransform h).app (one p) = (boundaryPieceFlip P false p).classArrow.singletonMap :=
  rfl

end BoundaryPiece

namespace PieceEmbeddingAt

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}
    {P : BoundaryPiece Y} {P' : BoundaryPiece Y'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
    {j : SurfacePoints h Y → SurfacePoints h Y'}
    (u : PieceEmbedding k P P') (t : PushesMarkings k id id j)

theorem inducedActionMap_vertex_east (p) :
    (u.inducedActionMap t true).app (one p) = (u.route true (t p)).classArrow.singletonMap :=
  (u.sideMap true).sideTransformation_vertex_east t () p

theorem inducedActionMap_vertex_west (p) :
    (u.inducedActionMap t false).app (one p) = (u.route false (t p)).classArrow.singletonMap :=
  (u.sideMap false).sideTransformation_vertex_west t () p

private theorem reversalTransform_vertex_sq (p) :
    (P.reversalTransform h).app (one p) ≫ (minus h).functor.map ((u.inducedActionMap t true).app
        (one p)) =
      (u.inducedActionMap t false).app (one p) ≫ (P'.reversalTransform h).app (one (j p)) := by
  rw [P.reversalTransform_vertex, P'.reversalTransform_vertex, inducedActionMap_vertex_east,
      inducedActionMap_vertex_west]
  exact boundaryPieceFlip_square u false (t p)

theorem reversalTransform_natural (x) :
    (P.reversalTransform h).app x ≫ (minus h).functor.map ((u.inducedActionMap t true).app x) =
      (u.inducedActionMap t false).app x ≫ (P'.reversalTransform h).app (x.relabel j) :=
  (((P.reversalTransform h).comp ((u.inducedActionMap t true).into
          (minus_preservesCuts h))).comparisonData.check
    ((u.inducedActionMap t false).comp (P'.reversalTransform h)).comparisonData
    (fun y => reverseMap_square t ((PathColor.plus _).obj y))
    (u.reversalTransform_vertex_sq t)) x

end PieceEmbeddingAt

open OAI.CategoryTheory.DG.DGCat

namespace BoundaryPiece

variable {Y : Manifold.Collars.OrientedManifold 2} {h : PhaseMode} (P : BoundaryPiece Y)
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Reflection E)

private def reversalOfAction :
    ModuleDiagram.Map (PathColor.opComparison (actionDiagramNegative id t)) (P.moduleAction E false)
      (P.moduleAction E true).op :=
  ModuleDiagram.Map.rotate
    (X := P.moduleAction E false)
    ((((P.reversalTransform h).realize E).op).comp ((P.pieceAction h true).morphism t.hom))

private theorem byReversalTransform {a b : BoundaryColor h} (p : UnaryEmbedding a b.minus)
    {f : ctx⟦a⟧ ⟶ ctx⟦b.minus⟧}
    (h : Active f) (e : f = p.classArrow.singletonMap) :
    t.reflectionEquiv p = DGCat.rotate (reverseAction t (y := ctx⟦b⟧) h) := by
  subst f
  rfl

private abbrev reverseComponent (x) :=
  DGCat.rotate (reverseAction t ((P.reversalTransform h).active x))

private abbrev reversalMap (x) :=
  (P.moduleAction E false).obj x ⟶ (P.moduleAction E true).op.obj x

private def reversalComponent (x) : P.reversalMap (E := E) x :=
  Nat.casesOn (motive := fun n => ∀ p, P.reversalMap (E := E) ⟨n, p⟩)
    x.n
    (fun p => t.reflectionEquiv (boundaryPieceFlip P false (p 0)))
    (fun n p => P.reverseComponent t ⟨n+1, p⟩)
    x.color

private theorem lit (x) :
    P.reversalComponent t x = P.reverseComponent t x := by
  induction x using snocInduction with
  | one p => exact byReversalTransform t (boundaryPieceFlip P false p) ((P.reversalTransform h).active (one p)) (P.reversalTransform_vertex h p)
  | more => rfl

def reversalIso :
    ModuleDiagram.Map (PathColor.opComparison (actionDiagramNegative id t)) (P.moduleAction E false)
      (P.moduleAction E true).op where
  app := P.reversalComponent t
  maps := by
    erw [funext (P.lit t)]
    exact (P.reversalOfAction t).maps

theorem reversalIso_app (x) :
    (P.reversalIso t).app x =
      DGCat.rotate (reverseAction t ((P.reversalTransform h).active x)) :=
  P.lit t x

theorem reversalIso_vertex (p) :
    (P.reversalIso t).app (one p) = t.reflectionEquiv (boundaryPieceFlip P false p) :=
  rfl

theorem reversalIso_iso (x) : IsIso ((P.reversalIso t).app x) := by
  have := reverseAction_iso t ((P.reversalTransform h).active x) (P.reversalTransform_iso h x)
  rw [reversalIso_app]
  infer_instance

end BoundaryPiece

namespace PieceEmbeddingAt

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2}
    {P : BoundaryPiece Y} {P' : BoundaryPiece Y'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
    {j : SurfacePoints h Y → SurfacePoints h Y'}
    (u : PieceEmbedding k P P') (t : PushesMarkings k id id j)

variable {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (m : Reflection E)

theorem reversalIso_natural (x) :
    (P.reversalIso m).app x ≫ opp.map ((u.moduleAction t E true).app x) =
      (u.moduleAction t E false).app x ≫ (P'.reversalIso m).app (x.relabel j) := by
  rw [BoundaryPiece.reversalIso_app, BoundaryPiece.reversalIso_app]
  exact (DGCat.rotate_sq
    (reverseAction_natural m
      ((P.reversalTransform h).active x) ((P'.reversalTransform h).active (x.relabel j))
      ((u.inducedActionMap t false).active x) ((u.inducedActionMap t true).active x)
      (u.reversalTransform_natural t x)).symm).symm

end PieceEmbeddingAt

end

end OAI.Geometry.Skein.SeamAction
