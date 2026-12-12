import OAI.CategoryTheory.DG.OrientedStrings
import OAI.CategoryTheory.DG.SlotDetection
import OAI.Geometry.Skein.Collar.ReflectedEmbeddings
import OAI.Geometry.Skein.CutFamilies

/-!
Boundary markings determine a diagram of cylinder actions with maps for transport and reversal.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem
open _root_.CategoryTheory Category

namespace Geometry.Skein.SeamAction

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2} {V W U : Type}

def markingOnly (p : V → SurfacePoints h Y) : Labeling h Y (unmarkedSeam V) where
  label := p
  markedTerm := Empty.elim

def markingDiagram (p : V → SurfacePoints h Y) :
    OrderedContext (PathColor V) ⥤ TermContext (BoundaryColor h) :=
  PathColor.forget V ⋙ (markingOnly p).intervalColorRename.functor

theorem markingDiagram_tight (p : V → SurfacePoints h Y) : PreservesSlots (markingDiagram p) :=
  (PathColor.forget_preservesSlots V).comp (markingOnly p).intervalColorRename.preservesSlots

end Geometry.Skein.SeamAction

namespace CategoryTheory.DG.PathColor

variable {V W : Type} {x : TermContext (PathColor V)} {c : PathColor V}

theorem isKeyFree (t : Term x c) : KeyFree t := by
  intro f L _
  induction L using letterCases
  exact ⟨_, _, rfl⟩

abbrev anchorSystem (V : Type) := intervalColorAnchorSystem (unmarkedSeam V)

theorem track (j : V → W) :
    PreservesAnchors (anchorSystem V) (anchorSystem W) (changeWordMap j) := fun _ => rfl

end CategoryTheory.DG.PathColor

theorem CategoryTheory.DG.SplitSeam.pathColor_track (d : SplitSeam.{0}) :
    PreservesAnchors (PathColor.anchorSystem d.Node) d.anchorSystem d.pathColorWordMap :=
      fun _ => rfl

namespace Geometry.Skein.SeamAction

variable {h : PhaseMode} {Y Y' Y'' : Manifold.Collars.OrientedManifold 2} {V W U : Type}

namespace CutAction

variable {d : SplitSeam.{0}} (R : CutAction h Y d)
    {x : TermContext (PathColor d.Node)} {c : PathColor d.Node}

theorem tap_chord {t : Term x c} (a : Schedule (PathColor.anchorSystem _) t) :
    R.placementSystem.placement (a.map d.pathColor_track) =
      (markingOnly R.eye).realization.placement a := by
  refine Placement.ext rfl (fun i hi hi' => Embedding.ext ?_)
  refine Eq.trans ?_ ((markingOnly R.eye).leg a i hi').symm
  funext ⟨y, u⟩
  exact (R.placementSystem.embedding_matches ((a.map d.pathColor_track).edgeLayout i hi)).slot
    () y u

theorem chord_term (t : Term x c) :
    R.rename.term (d.pathColorWordMap.rename.term t) =
      (markingOnly R.eye).intervalColorRename.term t := by
  obtain ⟨a⟩ := (PathColor.isKeyFree t).schedule (PathColor.anchorSystem _)
  exact (R.erase_eq (a.map d.pathColor_track)).symm.trans <|
    (congrArg Placement.erase (R.tap_chord a)).trans ((markingOnly R.eye).erase a)

theorem chord_square :
    d.pathColor ⋙ R.rename.functor = markingDiagram R.eye := by
  rw [markingDiagram, SubstitutionMap.functor_eq_raw, SubstitutionMap.functor_eq_raw,
      SplitSeam.pathColor,
    CategoryTheory.Functor.assoc]
  exact congrArg (PathColor.forget _ ⋙ ·)
    (SubstitutionMap.raw_eq_of_term (r := d.pathColorWordMap.rename.comp R.rename)
      (fun _ => rfl) (fun _ _ t => heq_of_eq (R.chord_term t)))

end CutAction

def PushesMarkings (k : Manifold.Collars.OrientedEmbedding Y Y') (p : V → SurfacePoints h Y)
    (q : W → SurfacePoints h Y') (j : V → W) :
    Prop :=
  ∀ v, PushesMarking k (p v) (q (j v))

variable {p : V → SurfacePoints h Y} {q : W → SurfacePoints h Y'} {r : U → SurfacePoints h Y''}
    {j : V → W} {j' : W → U} {k : Manifold.Collars.OrientedEmbedding Y Y'}
      {l : Manifold.Collars.OrientedEmbedding Y' Y''}

namespace PushesMarkings

theorem refl (p : V → SurfacePoints h Y) : PushesMarkings (.refl Y) p p id :=
  fun _ => .refl _

theorem thenP (t : PushesMarkings k p q j) (s : PushesMarkings l q r j') :
    PushesMarkings (k.comp l) p r (j' ∘ j) :=
  fun v => (t v).thenP (s _)

variable (t : PushesMarkings k p q j)

def boundaryMap (c : PathColor V) :
    UnaryEmbedding ((markingOnly p).color c) ((markingOnly q).color (PathColor.changeColor j c)) :=
  cylinderRoute (t c.src) (t c.dst)

theorem match_attachmentMovie {x : TermContext (PathColor V)} {c} {w : Term x c}
    (a : Schedule (PathColor.anchorSystem _) w) :
    UnaryEmbedding.Match (fun i => t.boundaryMap (x.color i)) (t.boundaryMap c)
      ((markingOnly p).realization.placement a) ((markingOnly q).realization.placement
          (a.map (PathColor.track j))) := by
  refine ⟨rfl, fun i hi hi' x => ?_⟩
  rw [(markingOnly p).leg a i hi, (markingOnly q).leg (a.map (PathColor.track j)) i hi']
  rfl

theorem boundaryMap_natural :
    UnaryTerm.Natural (markingOnly p).intervalColorRename
      ((PathColor.rename j).comp (markingOnly q).intervalColorRename)
      (fun c => (t.boundaryMap c).classArrow) := by
  intro x c w
  obtain ⟨a⟩ := (PathColor.isKeyFree w).schedule (PathColor.anchorSystem _)
  change _ = Inset.substitute ((markingOnly q).intervalColorRename.term
      ((PathColor.changeWordMap j).expr w)) _
  rw [← (markingOnly p).erase a, ← (markingOnly q).erase (a.map (PathColor.track j))]
  exact (t.match_attachmentMovie a).erase

end PushesMarkings

def markingTransformation (t : PushesMarkings k p q j) :
    markingDiagram p ⟶ PathColor.change j ⋙ markingDiagram q :=
  CategoryTheory.Functor.whiskerLeft (PathColor.forget V)
    (UnaryTerm.Natural.normalizedNatTrans t.boundaryMap_natural)

theorem markingTransformation_active (t : PushesMarkings k p q j) (x) :
    Active ((markingTransformation t).app x) :=
  UnaryTerm.Natural.active_normalizedNatTrans t.boundaryMap_natural x.obj

theorem markingTransformation_app (t : PushesMarkings k p q j) (x) :
    (markingTransformation t).app x =
      UnaryTerm.packedMap x.obj.len (fun i => (t.boundaryMap (x.obj.color i)).classArrow) := rfl

theorem markingTransformation_refl (p : V → SurfacePoints h Y) (x : OrderedContext (PathColor V)) :
    (markingTransformation (.refl p)).app x = 𝟙 _ := by
  have e (c) : ((PushesMarkings.refl p).boundaryMap c).classArrow = UnaryTerm.refl _ :=
    (congrArg UnaryEmbedding.classArrow (UnaryEmbedding.ext (q := UnaryEmbedding.refl _) rfl)).trans (UnaryEmbedding.pin_refl)
  simp only [markingTransformation_app, e]
  exact UnaryTerm.packedMap_refl _

theorem markingTransformation_thenP (t : PushesMarkings k p q j) (s : PushesMarkings l q r j') (x) :
    (markingTransformation (t.thenP s)).app x =
      (markingTransformation t).app x ≫ (markingTransformation s).app
        ((PathColor.change j).obj x) := by
  have e (c) :
      ((t.thenP s).boundaryMap c).classArrow =
        (t.boundaryMap c).classArrow.comp (s.boundaryMap (PathColor.changeColor j c)).classArrow :=
    Eq.trans (congrArg UnaryEmbedding.classArrow (UnaryEmbedding.ext (q := (t.boundaryMap c).seq (s.boundaryMap _)) rfl))
      (UnaryEmbedding.pin_seq ..)
  simp only [markingTransformation_app, e]
  exact UnaryTerm.packedMap_comp ..

end Geometry.Skein.SeamAction

end

end OAI

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Geometry.Manifold.Gluing OAI.Geometry.Manifold.Cutting
open OAI.Geometry.Skein.EnhancedSewing OAI.Geometry.Skein.PhasedTangle
  OAI.Geometry.Skein.FramedFamily OAI.Geometry.Skein.Collar OAI.Geometry.Skein.SeamGrammar
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.SubstitutionSystem
  OAI.CategoryTheory.DG.WordGrammar _root_.CategoryTheory Category

namespace CategoryTheory.DG.PathColor

variable {V : Type} {x : TermContext (PathColor V)} {c d : PathColor V} {w : Term x c}

theorem mirror_mem (w : Term x c) (i) :
    i ∈ ((reverseRename V).term w).support ↔ i ∈ w.support :=
  Set.ext_iff.mp ((reverseRename V).support w) i

def mirrorEdgeLayout (p : EdgeLayout (anchorSystem V) c d) :
    EdgeLayout (anchorSystem V) c.rev d.rev where
  dest _ := ()
  profiles _ := (p.profiles ()).reversal
  keeps _ _ h := by contradiction
  fixesEnd _ _ h := by contradiction
  separated ne := (ne (Subsingleton.elim (α := Unit) ..)).elim

def mirrorSchedule (a : Schedule (anchorSystem V) w) :
    Schedule (anchorSystem V) ((reverseRename V).term w) where
  keyFree := isKeyFree _
  edgeLayout i hi := mirrorEdgeLayout (a.edgeLayout i ((mirror_mem _ _).mp hi))
  routed _ _ _ _ _ _ _ := Subsingleton.elim (α := Unit) ..
  order u := by
    cases u
    have h := a.order ()
    rw [word_order, List.pairwise_map] at h
    rw [word_order, reverses w, List.pairwise_map, List.pairwise_reverse]
    refine h.imp (fun {i j} hh => ?_)
    rintro _ hi ⟨⟩ _ hj ⟨⟩ e e'
    cases e; cases e'
    exact (hh _ ((mirror_mem _ _).mp hj) () _ ((mirror_mem _ _).mp hi) () rfl rfl).reversal

end CategoryTheory.DG.PathColor

namespace Geometry.Skein.SeamAction

variable {h : PhaseMode} {Y Y' : Manifold.Collars.OrientedManifold 2} {V W : Type}
  (p : V → SurfacePoints h Y)

def reverseMarking (c : PathColor V) :
    UnaryEmbedding ((markingOnly p).color c.rev) ((markingOnly p).color c).minus :=
  cylinderFlip (p c.dst) (p c.src)

theorem reverseMarking_match {x : TermContext (PathColor V)} {c : PathColor V} {w : Term x c}
    (a : Schedule (PathColor.anchorSystem V) w) :
    UnaryEmbedding.Match (fun i => reverseMarking p (x.color i)) (reverseMarking p c)
      ((markingOnly p).realization.placement (PathColor.mirrorSchedule a))
      (PhaseChange.minus.placement ((markingOnly p).realization.placement a)) := by
  refine ⟨(PathColor.reverseRename V).support w, ?_⟩
  rintro i hi hi' ⟨y, t⟩
  change _ = ((((markingOnly p).realization.placement a).leg hi').ambient.f (y, Band.reflect t))
  rw [(markingOnly p).leg _ i hi', (markingOnly p).leg (PathColor.mirrorSchedule a) i hi]
  exact Prod.ext rfl (Subtype.ext (neg_neg _))

theorem reverseMarking_natural :
    UnaryTerm.Natural
      ((PathColor.reverseRename V).comp (markingOnly p).intervalColorRename)
      ((markingOnly p).intervalColorRename.comp (minus h))
      (fun c => (reverseMarking p c).classArrow) := by
  intro x c w
  obtain ⟨a⟩ := (PathColor.isKeyFree w).schedule (PathColor.anchorSystem V)
  change (reverseMarking p c).classArrow.apply
    ((markingOnly p).intervalColorRename.term ((PathColor.reverseRename V).term w)) =
    Inset.substitute (a := x.post (BoundaryColor.minus ∘ (markingOnly p).color)) (c := BoundaryColor.minus _)
      (PhaseChange.minus.placementClass ((markingOnly p).intervalColorRename.term w)) _
  rw [← (markingOnly p).erase a, PhaseChange.placementClass_placement,
    ← (markingOnly p).erase (PathColor.mirrorSchedule a)]
  exact (reverseMarking_match p a).erase

private def dualDiagram :
    (PathColor.reverseRename V).raw ⋙ (markingOnly p).intervalColorRename.functor ⟶
    (markingOnly p).intervalColorRename.functor ⋙ (minus h).functor :=
  UnaryTerm.Natural.natTrans (reverseMarking_natural p) (by rw [SubstitutionMap.functor_eq_raw];rfl)
    ((markingOnly p).intervalColorRename.comp_eq_raw (minus h))

/-- The reflection square. -/
def reverseMap :
    PathColor.reverse V ⋙ markingDiagram p ⟶ markingDiagram p ⋙ (minus h).functor where
  app x :=
    (markingOnly p).intervalColorRename.functor.map
      (((PathColor.reverseRename V).raw.obj x.obj).revIso.inv) ≫ (dualDiagram p).app x.obj
  naturality x y f := by
    let F := (markingOnly p).intervalColorRename.functor
    let M := (PathColor.reverseRename V).raw
    change F.map ((M.obj x.obj).revIso.inv ≫ M.map f.hom ≫
      (M.obj y.obj).revIso.hom) ≫ F.map (M.obj y.obj).revIso.inv ≫ _ =
      (F.map (M.obj x.obj).revIso.inv ≫ (dualDiagram p).app x.obj) ≫
        (F ⋙ (minus h).functor).map f.hom
    rw [← assoc, ← F.map_comp, assoc, assoc, Iso.hom_inv_id, comp_id, F.map_comp,
      assoc, assoc]
    exact congrArg (_ ≫ ·) ((dualDiagram p).naturality f.hom)

theorem reverseMap_iso (x) : IsIso ((reverseMap p).app x) := by
  have : IsIso ((dualDiagram p).app x.obj) :=
    UnaryTerm.Natural.iso_natTrans (reverseMarking_natural p)
    (fun _ => (cylinderFlip_twoWay _ _).pin)
    (by rw [SubstitutionMap.functor_eq_raw];rfl) ((markingOnly p).intervalColorRename.comp_eq_raw (minus h)) x.obj
  unfold reverseMap
  dsimp only
  infer_instance

theorem reverseMap_active (x) : Active ((reverseMap p).app x) := by
  intro i
  have := reverseMap_iso p x
  have e := slotMap_comp ((reverseMap p).app x) (inv ((reverseMap p).app x)) i
  rw [IsIso.hom_inv_id, slotMap_id] at e
  cases h : slotMap ((reverseMap p).app x) i
  · rw [h] at e; contradiction
  · exact ⟨_, rfl⟩

private theorem perm_one (c : PathColor V) :
    (TermContext.only c).revIso.inv = 𝟙 _ := by
  change (TermContext.only c).select (TermContext.only c) Fin.rev Fin.rev_injective (fun _ => rfl) =
    𝟙 (TermContext.only c)
  rw [← TermContext.select_id (TermContext.only c)]
  exact TermContext.select_congr (fun _ => Subsingleton.elim (α := Fin 1) ..)

theorem reverseMap_one (c : Fin 1 → PathColor V) :
    (reverseMap p).app ⟨⟨1, c⟩, trivial⟩ =
      (cylinderFlip (p (c 0).dst) (p (c 0).src)).classArrow.singletonMap := by
  have he : c = fun _ => c 0 := funext (fun i => congrArg c (Subsingleton.elim ..))
  rw [he]
  change (markingOnly p).intervalColorRename.functor.map (TermContext.only (c 0).rev).revIso.inv ≫
    (dualDiagram p).app (TermContext.only (c 0)) = _
  rw [perm_one, CategoryTheory.Functor.map_id, id_comp]
  rfl

variable {p} {q : W → SurfacePoints h Y'} {j : V → W} {k : Manifold.Collars.OrientedEmbedding Y Y'}

/-- Reflection commutes with horizontal movement. -/
theorem reverseMap_square (t : PushesMarkings k p q j) (x : OrderedContext (PathColor V)) :
    (reverseMap p).app x ≫ (minus h).functor.map ((markingTransformation t).app x) =
      (markingTransformation t).app ((PathColor.reverse V).obj x) ≫
        (reverseMap q).app ((PathColor.change j).obj x) := by
  let b : (PathColor.reverse V ⋙ markingDiagram p) ⟶
      PathColor.change j ⋙ PathColor.reverse W ⋙ markingDiagram q :=
    { app := fun y => (markingTransformation t).app _
      naturality := by
        intro y z f
        simp only [CategoryTheory.Functor.comp_map, ← PathColor.change_reverse]
        exact (markingTransformation t).naturality _ }
  have sq :
      reverseMap p ≫ CategoryTheory.Functor.whiskerRight (markingTransformation t) (minus h).functor =
      b ≫ CategoryTheory.Functor.whiskerLeft (PathColor.change j) (reverseMap q) := by
    refine (((PathColor.change_trim j).preservesSlots.comp (markingDiagram_tight q)).comp
      (minus h).preservesSlots).hom_ext_unary ?_
    rintro ⟨⟨n, c⟩, _⟩ u
    change Unique (Fin n) at u
    have e : n = 1 := by simpa only [Fintype.card_fin] using Fintype.card_unique (α := Fin n)
    subst n
    change (reverseMap p).app _ ≫ _ = _ ≫
      (reverseMap q).app ⟨⟨1, PathColor.changeColor j ∘ c⟩, trivial⟩
    rw [reverseMap_one, reverseMap_one]
    exact cylinderFlip_square (t (c 0).src) (t (c 0).dst)
  exact NatTrans.congr_app sq x

end Geometry.Skein.SeamAction

end

end OAI
