import OAI.CategoryTheory.DG.SeamModules
import OAI.Geometry.Skein.Collar.ReflectionAction

/-!
Compatible pairs of labels on the two sides of a seam lift to labels on the seam.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG
open _root_.CategoryTheory

variable {J : Type*} [Category* J] [HasProjections J]

def SplitDiagram.SplitsBijective (E : SplitDiagram J DG.DGCat) : Prop :=
  ∀ {x y z : J} {p : x ⟶ y} {q : x ⟶ z} (c : Cuts p q),
    Function.Bijective (E.split c).obj

open HasObjectLabels

variable {C : Type*} [SubstitutionSystem.{0} C]

omit [SubstitutionSystem C] in
private lemma blank_eq {x : TermContext C} (e : IsEmpty x.Pos) :
    x = ctx⟦⟧ := by
  rcases x with ⟨n, f⟩
  cases n with
  | zero =>
    exact congrArg (TermContext.mk 0) (funext fun i => Fin.elim0 i)
  | succ n => exact (e.false (0 : Fin (n+1))).elim

private abbrev contextLabels : HasObjectLabels (TermContext C) :=
  HasObjectLabels.byBaseObj ctx⟦⟧ ⟨fun i => Fin.elim0 i⟩ (by
    intro x e
    obtain rfl := blank_eq e
    exact ⟨⟨⟨𝟙 _⟩, fun _ => TermContext.hom_ext (fun i => Fin.elim0 i)⟩⟩)

attribute [local instance] contextLabels

private theorem splitsBijective_labels (E : SplitDiagram (TermContext C) DG.DGCat) :
    (labelledDiagram E).SplitsBijective := by
  intro x y z p q c
  constructor
  · intro _ _ e
    exact TermContext.ext_cut c (congrArg Prod.fst e) (congrArg Prod.snd e)
  · intro t
    have s : Complementary (t.1 : ctx⟦⟧ ⟶ y) (t.2 : ctx⟦⟧ ⟶ z) :=
      Set.ext fun i => Fin.elim0 i
    obtain ⟨f, _, h, k⟩ := TermContext.glue_cut c s
    exact ⟨f, Prod.ext h k⟩

section
open Category
variable {T : Type*} [Category* T]

private lemma exists_twisted_inverse (r : InvolutionData T) {x : T} (e : x ≅ r.R.obj x) :
    ∃ v : x ⟶ r.R.obj x,
      e.hom ≫ r.R.map v = r.step x ∧ v ≫ r.R.map e.hom = r.step x := by
  refine ⟨r.step x ≫ r.R.map e.inv, ?_, ?_⟩
  · rw [Functor.map_comp, r.map_step, r.natural_assoc,
      ← Functor.map_comp, ← Functor.map_comp,
      e.hom_inv_id, r.R.map_id, r.R.map_id, comp_id]
  · rw [assoc, ← Functor.map_comp, e.inv_hom_id, r.R.map_id, comp_id]

private lemma isIso_of_twisted_inverse (r : InvolutionData T) {x : T}
    {u v : x ⟶ r.R.obj x}
    (hu : u ≫ r.R.map v = r.step x)
    (hv : v ≫ r.R.map u = r.step x) :
    IsIso u := by
  refine ⟨r.R.map v ≫ inv (r.step x), ?_, ?_⟩
  · rw [← assoc, hu, IsIso.hom_inv_id]
  · rw [← cancel_mono (r.step _), id_comp,
      assoc, r.natural, assoc, IsIso.inv_hom_id_assoc,
      ← Functor.map_comp, hv, r.map_step]

end

open Category _root_.OAI.CategoryTheory.DG.DGCat

variable [HasObjectLabels J] (i : CutInvolution J) (r : Relabelling i.swap)
  {E : SplitDiagram J DG.DGCat}

private lemma twist_comp_labels {u v : E ⟶ (opInvolution.flip i).obj E}
    (h : u ≫ (opInvolution.flip i).map v = (opInvolution.diagramInvolution i).step E) :
    labelledDiagramFlip r u ≫ (opInvolution.flip i).map (labelledDiagramFlip r v) =
      (opInvolution.diagramInvolution i).step (labelledDiagram E) := by
  apply labelledDiagram_turn_ext
  erw [assoc, ← (opInvolution.flip i).map_comp, labelledDiagramFlip_inclusion,
    (opInvolution.flip i).map_comp, labelledDiagramFlip_inclusion_assoc, h, (opInvolution.diagramInvolution i).natural]
  rfl

include r in
private theorem lift_label_iso (e : (opInvolution.flip i).obj E ≅ E) :
    ∃ t : (opInvolution.flip i).obj (labelledDiagram E) ≅ labelledDiagram E,
      t.hom ≫ labelInclusion E = (opInvolution.flip i).map (labelInclusion E) ≫ e.hom := by
  obtain ⟨v, h, k⟩ := exists_twisted_inverse (opInvolution.diagramInvolution i) e.symm
  have hi : IsIso (labelledDiagramFlip r e.inv) :=
    isIso_of_twisted_inverse (opInvolution.diagramInvolution i) (twist_comp_labels i r h) (twist_comp_labels i r k)
  refine ⟨(asIso (labelledDiagramFlip r e.inv)).symm, ?_⟩
  change inv (labelledDiagramFlip r e.inv) ≫ _ = _
  rw [← cancel_epi (labelledDiagramFlip r e.inv), IsIso.hom_inv_id_assoc,
      labelledDiagramFlip_inclusion_assoc,
    e.inv_hom_id, comp_id]

end CategoryTheory.DG

namespace Geometry.Skein.Collar.Reflection
open OAI.CategoryTheory.DG EnhancedSewing _root_.CategoryTheory

attribute [local instance] contextLabels

private def reversal (h : PhaseMode) : CutInvolution (TermContext (BoundaryColor h)) where
  swap := (minus h).functor
  preservesCuts := minus_preservesCuts h
  sq := by rw [(minus h).functor_eq_raw]; exact (reflection h).sq

private def reindexLabels (h : PhaseMode) : HasObjectLabels.Relabelling (reversal h).swap where
  go n := (minus h).functor.map n
  nat f n := ((minus h).functor.map_comp n f).symm

theorem exists_labeled_reflection {h : PhaseMode}
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat} (t : Reflection E) :
    ∃ (F : SplitDiagram (TermContext (BoundaryColor h)) DGCat) (s : Reflection F) (f : F ⟶ E),
      F.SplitsBijective ∧ s.Keeps t f := by
  obtain ⟨s, w⟩ := lift_label_iso (reversal h) (reindexLabels h) t
  exact ⟨_, s, HasObjectLabels.labelInclusion E, splitsBijective_labels E, w⟩

end Geometry.Skein.Collar.Reflection

end

end OAI

namespace OAI.CategoryTheory.DG.SplitDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

open VertexString PathColor.SingleEdge _root_.CategoryTheory

variable {s : Seam.{0}} (X : SplitDiagram (TermContext s.Color) DG.DGCat)
  (a : PathColor.SingleEdge s.Node)

def HasCompatibleLift
    (u : (X.moduleDiagram.atVertex a.tgt).Obj) (v : (X.moduleDiagram.atVertex a.src).Obj)
    {P Q : DG.DGCat}
    (split : X.moduleDiagram.obj a.vertexString ⟶ P) (pair : P.Obj)
    (mark : (a.pointedTarget X.paths).src ⟶ Q) (both : Q.Obj)
    (socket : (a.pointedTarget X.paths).tgt ⟶ X.barDiagram.obj (loop a.tgt)) : Prop :=
  ∃ (x : (a.pointedTarget X.paths).src.Obj) (d : X.moduleDiagram.ActionInput a.vertexString x u v),
    split.obj d.entry = pair ∧ mark.obj x = both ∧
    socket.obj (a.pointedTarget X.paths).basepoint = (X.insertUnit a.tgt).obj u ∧
    socket.obj ((a.pointedTarget X.paths).arrow.obj x) = (X.mergeAt a).obj d.entry

variable {X a}

section mime

variable
    {A : AlgebraDiagram s.Node DG.DGCat}
    {t : AlgebraDiagram.Hom ((PathColor.double s.Node).realize X.paths) A}
    {F : ModuleDiagram A}
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    {b : (A.obj a.vertexString).Obj}
    {r : (F.atVertex a.tgt).Obj} {w : (F.atVertex a.src).Obj}
    {Q : DG.DGCat} {mark : (a.pointedTarget X.paths).src ⟶ Q} {both : Q.Obj}
    {socket : (a.pointedTarget X.paths).tgt ⟶ X.barDiagram.obj (loop a.tgt)}

theorem hasCompatibleLift_of_splitsBijective (h : X.SplitsBijective)
    (split : ModuleDiagram.Map t X.moduleDiagram F)
    (shot : F.ActionInput a.vertexString b r w)
    (peel : Function.Injective (F.split (.finish a.vertexString)).obj)
    (start : (split.atVertex a.tgt).obj u = r)
    (finish : (split.atVertex a.src).obj v = w)
    (inj : Function.Injective (split.atVertex a.src).obj)
    (find : ∃ x, mark.obj x = both ∧ (t.app a.vertexString).obj x = b)
    (loft : socket ≫ X.loopSplit a.tgt = DGCat.rightPt _ u) :
    X.HasCompatibleLift a u v (split.app a.vertexString) shot.entry mark both socket := by
  obtain ⟨x, both_x, tag⟩ := find
  have z : Function.Bijective (X.moduleDiagram.split (.finish a.vertexString)).obj := h _
  obtain ⟨e, pe⟩ := z.surjective (x, u)
  have pair : (split.app a.vertexString).obj e = shot.entry := by
    refine peel ((DGCat.obj_congr (split.maps.split (.finish a.vertexString)) e).trans ?_)
    refine Eq.trans ?_ shot.split.symm
    exact (congrArg
      (fun z => ((t.app a.vertexString).obj z.1, (split.atVertex a.tgt).obj z.2))
      pe).trans (congrArg₂ Prod.mk tag start)
  let d : X.moduleDiagram.ActionInput a.vertexString x u v :=
    ⟨e, pe, inj
      (((DGCat.obj_congr (split.maps.nat (.toInitial a.vertexString)) e).trans
        (congrArg (F.map (.toInitial a.vertexString)).obj pair)).trans
          (shot.actEdge.trans finish.symm))⟩
  have lo : Function.Bijective (X.loopSplit a.tgt).obj := h _
  exact ⟨x, d, pair, both_x,
    lo.injective ((DGCat.obj_congr loft _).trans (insertUnit_loopSplit a u).symm),
    lo.injective ((DGCat.obj_congr loft _).trans (mergeAt_loopSplit d).symm)⟩

end mime

variable {Y : SplitDiagram (TermContext s.Color) DG.DGCat} (f : X ⟶ Y) (a)

abbrev Hom.moduleMap := s.palindrome.morphism f

abbrev Hom.comparisonMap : PointedTarget.Map (a.pointedTarget X.paths) (a.pointedTarget Y.paths) :=
  (a.pointedCospan.into (PathColor.seam_preservesSlots s).toPreservesCuts).map f

private lemma square_obj {A B C D : DG.DGCat}
    {g : A ⟶ B} {h : C ⟶ D} {i : A ⟶ C} {j : B ⟶ D}
    (w : g ≫ j = i ≫ h) {x : A.Obj} {y : B.Obj} {u : C.Obj} {v : D.Obj}
    (hx : i.obj x = u) (hy : j.obj y = v)
    (hxy : g.obj x = y) :
    h.obj u = v := by
  subst u y v
  exact DGCat.obj_congr w.symm x

variable {a}

theorem HasCompatibleLift.send
    {u : (X.moduleDiagram.atVertex a.tgt).Obj} {v : (X.moduleDiagram.atVertex a.src).Obj}
    {u' : (Y.moduleDiagram.atVertex a.tgt).Obj} {v' : (Y.moduleDiagram.atVertex a.src).Obj}
    {P Q P' Q' : DG.DGCat}
    {split : X.moduleDiagram.obj a.vertexString ⟶ P} {pair : P.Obj}
    {mark : (a.pointedTarget X.paths).src ⟶ Q} {both : Q.Obj}
    {split' : Y.moduleDiagram.obj a.vertexString ⟶ P'} {pair' : P'.Obj}
    {mark' : (a.pointedTarget Y.paths).src ⟶ Q'} {both' : Q'.Obj}
    {socket : (a.pointedTarget X.paths).tgt ⟶ X.barDiagram.obj (loop a.tgt)}
    {socket' : (a.pointedTarget Y.paths).tgt ⟶ Y.barDiagram.obj (loop a.tgt)}
    (hit : X.HasCompatibleLift a u v split pair mark both socket)
    (p : P ⟶ P') (q : Q ⟶ Q')
    (left : (f.moduleMap.atVertex a.tgt).obj u = u')
    (right : (f.moduleMap.atVertex a.src).obj v = v')
    (pp : p.obj pair = pair') (qq : q.obj both = both')
    (ps : split ≫ p = f.moduleMap.app a.vertexString ≫ split')
    (qs : mark ≫ q = (f.comparisonMap a).src ≫ mark')
    (ss : socket ≫ f.app (loop a.tgt).barContext = (f.comparisonMap a).tgt ≫ socket') :
    Y.HasCompatibleLift a u' v' split' pair' mark' both' socket' := by
  obtain ⟨x, d, ep, eq, start, finish⟩ := hit
  subst u' v'
  refine ⟨(f.comparisonMap a).src.obj x, d.map f.moduleMap, square_obj ps rfl pp ep,
      square_obj qs rfl qq eq, ?_, ?_⟩
  · exact square_obj ss (f.comparisonMap a).preservesPoint
      (DGCat.obj_congr (f.natural (barMap (PathColor.SingleEdge.unit a.tgt).hom).active) u) start
  · exact square_obj ss (DGCat.obj_congr (f.comparisonMap a).comm x)
      (DGCat.obj_congr (f.natural (barMap a.pair.hom).active) d.entry) finish

end

end OAI.CategoryTheory.DG.SplitDiagram
