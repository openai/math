import OAI.CategoryTheory.DG.DGCat.MoritaEquivalence
import OAI.CategoryTheory.DG.HasObjectLabels
import OAI.CategoryTheory.DG.MarkedTensor
import OAI.Geometry.Skein.SpatialAlgebra.EnhancedFamilies
import OAI.Geometry.Skein.SpatialAlgebra.Unary

/-!
The single-color fibers of a local spatial diagram are DG enhancements. Prism pullbacks induce
quasi-equivalences.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG MonoidalCategory
open EnhancedSewing
universe u v
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q : Topology.Prism} {x y z : Index T}

variable {a b c d : Color T P}
open OAI.CategoryTheory.DG.DGCat

/-- Spatial oplax dg-category diagram. -/
abbrev Diagram (T : Decorations U) := SplitDiagram (Index T) DGCat

instance (T : Decorations U) : HasObjectLabels (Index T) where
  Labels := ObjectTuple
  baseObj := origin T
  empty_baseObj := empty_origin T
  mapLabel := actOnObjects
  ofLabel := ofObjects
  ofLabel_mapLabel := ofObjects_actOnObjects
  ofLabel_bijective x := (objectsEquiv x).bijective
  unique_labels := unique_objectTuple

export OAI.CategoryTheory.DG.HasObjectLabels (Relabelling labelledDiagram mark map_mark unique_obj split_mark mark_natural
  labelledCat inclusion labelledDiagram_mark labelledDiagram_map_obj labelledDiagram_split_obj labelInclusion labelInclusion_obj labelInclusion_ext labelInclusion_ext₂
  mark_pull labelledDiagramMap labelledDiagramMap_labelInclusion labelledDiagramMap_obj labelledDiagramMap_id labelledDiagramMap_comp qff_labelledDiagramMap
  labelledDiagramFunctor labelInclusionNat LabelsEssSurj weakEq_labelInclusion pop_labelledDiagram homotopical_labelledDiagram)

variable (F : SpatialAlgebra.Diagram T)

/-- Sends every base-change (step) to quasi-equivalence. -/
def PrismLocal : Prop :=
  ∀ (x : Index T) {P : Topology.Prism} (r : P ⟶ x.cell), DKEquivalence (F.map (x.active_step r))

structure IsLocal : Prop where
  segal : F.Segal
  prismLocal : PrismLocal F
  labelsEssSurj : LabelsEssSurj F

lemma singleton_bijective (a : Color T P) :
    Function.Bijective (ObjectFamily.singleton (c := a)) :=
  ⟨fun _ _ e => congrFun e 0,
    fun n => ⟨n 0, funext fun i => by cases (show i = 0 from Subsingleton.elim ..); rfl⟩⟩

def fiber (a : Color T P) : CategoryTheory.BigradedDG.Morita.IndexedCategory (ObjectFamily a) :=
  (labelledCat F (singleton a)).restrict ObjectFamily.singleton

def enterFiber (a : Color T P) :
    (fiber F a).toCategory ⟶ (labelledDiagram F).obj (singleton a) :=
  inducedInclusion (A := (labelledDiagram F).obj _) ObjectFamily.singleton

instance (a : Color T P) : IsIso (enterFiber F a) :=
  iso_inducedInclusion (A := (labelledDiagram F).obj _) _ (singleton_bijective a)

def fiberPull (a : Color T P) (r : Q ⟶ P) :
    (fiber F a).toCategory ⟶ (fiber F (a.pull r)).toCategory :=
  liftToInduced (A := (labelledDiagram F).obj _) ObjectFamily.singleton
    (enterFiber F a ≫ (labelledDiagram F).map ((singleton a).active_step r))
    (ObjectFamily.pull · r) (fun _ => rfl)

def fiberUnary (f : Unary a b) :
    (fiber F a).toCategory ⟶ (fiber F b).toCategory :=
  liftToInduced (A := (labelledDiagram F).obj _) ObjectFamily.singleton
    (enterFiber F a ≫ (labelledDiagram F).map f.active_toArrow)
    f.apply (fun _ => rfl)

/-- Comparisons compute. -/
@[reassoc] lemma fiberPull_enter (a : Color T P) (r : Q ⟶ P) :
    fiberPull F a r ≫ enterFiber F (a.pull r) =
      enterFiber F a ≫ (labelledDiagram F).map ((singleton a).active_step r) := rfl

@[reassoc] lemma fiberUnary_enter (f : Unary a b) :
    fiberUnary F f ≫ enterFiber F b =
      enterFiber F a ≫ (labelledDiagram F).map f.active_toArrow := rfl

@[reassoc] lemma fiberPull_id (a : Color T P) :
    fiberPull F a (𝟙 P) = 𝟙 _ := by
  erw [← cancel_mono (enterFiber F a), id_comp, fiberPull_enter]
  simp only [SplitDiagram.map_id, comp_id]

@[reassoc] lemma fiberPull_comp {R : Topology.Prism} (a : Color T P) (r : Q ⟶ P) (s : R ⟶ Q) :
    fiberPull F a (s ≫ r) = fiberPull F a r ≫ fiberPull F (a.pull r) s := by
  erw [← cancel_mono (enterFiber F ((a.pull r).pull s)), assoc,
    fiberPull_enter F (a.pull r) s, fiberPull_enter_assoc, fiberPull_enter F a (s ≫ r), ← SplitDiagram.map_comp]
  simp only [Index.step_comp]

@[reassoc] lemma fiberUnary_id (a : Color T P) :
    fiberUnary F (.id a) = 𝟙 _ := by
  erw [← cancel_mono (enterFiber F a), id_comp, fiberUnary_enter]
  simp only [Unary.toArrow_id, SplitDiagram.map_id, comp_id]

@[reassoc] lemma fiberUnary_seq (f : Unary a b) (g : Unary b c) :
    fiberUnary F (f.seq g) = fiberUnary F f ≫ fiberUnary F g := by
  erw [← cancel_mono (enterFiber F c), assoc, fiberUnary_enter, fiberUnary_enter,
      fiberUnary_enter_assoc,
    ← SplitDiagram.map_comp]
  simp only [Unary.toArrow_seq]

@[reassoc] lemma fiberUnary_pull (f : Unary a b) (r : Q ⟶ P) :
    fiberUnary F f ≫ fiberPull F b r = fiberPull F a r ≫ fiberUnary F (f.pull r) := by
  erw [← cancel_mono (enterFiber F _), assoc, assoc, fiberUnary_enter, fiberPull_enter,
    fiberPull_enter_assoc, fiberUnary_enter_assoc, ← SplitDiagram.map_comp, ← SplitDiagram.map_comp]
  simp only [Unary.toArrow_step]

variable {F} {G : SpatialAlgebra.Diagram T}

section stable

lemma segal_iff {f : F ⟶ G} (w : WeakEq f) : F.Segal ↔ G.Segal := by
  unfold SplitDiagram.Segal
  apply forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun c => ?_
  rw [← WeakEq.left (WeakEq.tensor (w _) (w _)), ← f.split, WeakEq.right (w _)]

lemma prismLocal_iff {f : F ⟶ G} (w : WeakEq f) : PrismLocal F ↔ PrismLocal G := by
  unfold PrismLocal
  apply forall_congr' fun x => forall_congr' fun P => forall_congr' fun r => ?_
  rw [← weakEq_dk, ← WeakEq.left (w _), f.natural, WeakEq.right (w _), weakEq_dk]

lemma labelsEssSurj_iff {f : F ⟶ G} (w : WeakEq f) : LabelsEssSurj F ↔ LabelsEssSurj G := by
  rw [← weakEq_labelInclusion, ← WeakEq.left w, ← labelledDiagramMap_labelInclusion,
    WeakEq.right (show WeakEq (labelledDiagramMap f) from homotopical_labelledDiagram (Index T) w), weakEq_labelInclusion]

lemma isLocal_iff {f : F ⟶ G} (w : WeakEq f) : IsLocal F ↔ IsLocal G :=
  ⟨fun s => ⟨(segal_iff w).mp s.segal, (prismLocal_iff w).mp s.prismLocal,
        (labelsEssSurj_iff w).mp s.labelsEssSurj⟩,
   fun s => ⟨(segal_iff w).mpr s.segal, (prismLocal_iff w).mpr s.prismLocal, (labelsEssSurj_iff w).mpr s.labelsEssSurj⟩⟩

lemma IsLocal.labelledDiagram (s : IsLocal F) : IsLocal (labelledDiagram F) :=
  (isLocal_iff ((weakEq_labelInclusion F).mpr s.labelsEssSurj)).mpr s

lemma IsLocal.fiberPull (s : IsLocal F) (a : Color T P) (r : Q ⟶ P) :
    DKEquivalence (fiberPull F a r) := by
  rw [← weakEq_dk, ← WeakEq.left (WeakEq.iso (enterFiber F (a.pull r))), fiberPull_enter]
  exact WeakEq.comp (WeakEq.iso (enterFiber F a)) (s.labelledDiagram.prismLocal (singleton a) r)

end stable

def fiberMap (f : F ⟶ G) (a : Color T P) :
    (fiber F a).toCategory ⟶ (fiber G a).toCategory :=
  liftToInduced (A := (labelledDiagram G).obj (singleton a)) ObjectFamily.singleton
    (enterFiber F a ≫ (labelledDiagramMap f).app (singleton a)) id (fun _ => rfl)

@[reassoc] lemma fiberMap_enter (f : F ⟶ G) (a : Color T P) :
    fiberMap f a ≫ enterFiber G a = enterFiber F a ≫ (labelledDiagramMap f).app (singleton a) := rfl

@[reassoc] lemma fiberMap_id (F : SpatialAlgebra.Diagram T) (a : Color T P) :
    fiberMap (𝟙 F) a = 𝟙 _ := by
  rw [← cancel_mono (enterFiber F a), fiberMap_enter, labelledDiagramMap_id, id_comp]
  exact comp_id _

@[reassoc] lemma fiberMap_comp {Z : SpatialAlgebra.Diagram T} (f : F ⟶ G) (g : G ⟶ Z)
    (a : Color T P) :
    fiberMap (f ≫ g) a = fiberMap f a ≫ fiberMap g a := by
  rw [← cancel_mono (enterFiber Z a), assoc, fiberMap_enter, fiberMap_enter, fiberMap_enter_assoc,
    labelledDiagramMap_comp]; rfl

lemma dk_fiberMap {f : F ⟶ G} (w : WeakEq f) (a : Color T P) :
    DKEquivalence (fiberMap f a) := by
  rw [← weakEq_dk, ← WeakEq.left (WeakEq.iso (enterFiber G a)), fiberMap_enter]
  exact WeakEq.comp (WeakEq.iso (enterFiber F a)) (homotopical_labelledDiagram (Index T) w
      (singleton a))

@[reassoc] lemma fiberMap_pull (f : F ⟶ G) (a : Color T P) (r : Q ⟶ P) :
    fiberPull F a r ≫ fiberMap f (a.pull r) = fiberMap f a ≫ fiberPull G a r := by
  rw [← cancel_mono (enterFiber G (a.pull r)), assoc, assoc,
    fiberMap_enter, fiberPull_enter, fiberPull_enter_assoc, fiberMap_enter_assoc, (labelledDiagramMap f).natural]

@[reassoc] lemma fiberMap_unary (f : F ⟶ G) (g : Unary a b) :
    fiberUnary F g ≫ fiberMap f b = fiberMap f a ≫ fiberUnary G g := by
  rw [← cancel_mono (enterFiber G b), assoc, assoc,
    fiberMap_enter, fiberUnary_enter, fiberUnary_enter_assoc, fiberMap_enter_assoc, (labelledDiagramMap f).natural]

def fiberInclusion (F : SpatialAlgebra.Diagram T) (a : Color T P) :
    (fiber F a).toCategory ⟶ F.obj (singleton a) :=
  enterFiber F a ≫ (labelInclusion F).app (singleton a)

lemma fiberInclusion_ext {A : DGCat} {f g : A ⟶ (fiber F a).toCategory}
    (obj : ∀ i, f.obj i = g.obj i)
    (sq : f ≫ fiberInclusion F a = g ≫ fiberInclusion F a) :
    f = g :=
  inducedInclusion_ext (fun n : ObjectFamily a => mark F n.singleton) obj sq

lemma dk_fiberInclusion (p : LabelsEssSurj F) (a : Color T P) :
    DKEquivalence (fiberInclusion F a) :=
  WeakEq.comp (WeakEq.iso (enterFiber F a)) ((weakEq_labelInclusion F).mpr p (singleton a))

@[reassoc] lemma fiberMap_fiberInclusion (f : F ⟶ G) (a : Color T P) :
    fiberMap f a ≫ fiberInclusion G a = fiberInclusion F a ≫ f.app _ := by
  have e :=
    congrArg (fun z => SplitDiagram.Hom.app z (singleton a)) (labelledDiagramMap_labelInclusion f)
  unfold fiberInclusion
  rw [fiberMap_enter_assoc, assoc]
  exact congrArg (_ ≫ ·) e

@[reassoc] lemma fiberPull_fiberInclusion (F : SpatialAlgebra.Diagram T) (a : Color T P)
    (r : Q ⟶ P) :
    fiberPull F a r ≫ fiberInclusion F (a.pull r) = fiberInclusion F a ≫
      F.map ((singleton a).active_step r) := by
  unfold fiberInclusion; rw [fiberPull_enter_assoc, (labelInclusion F).natural, assoc]

@[reassoc] lemma fiberUnary_fiberInclusion (F : SpatialAlgebra.Diagram T) (f : Unary a b) :
    fiberUnary F f ≫ fiberInclusion F b = fiberInclusion F a ≫ F.map f.active_toArrow := by
  unfold fiberInclusion; rw [fiberUnary_enter_assoc, (labelInclusion F).natural, assoc]

variable {h' : PhaseMode} {V : Signatures h'} {S : Decorations V}

section Bridge
variable {Z : SpatialAlgebra.Diagram S} {a' : Color S Q}

def fiberBridge (e : ObjectFamily a → ObjectFamily a') (f : F.obj (singleton a) ⟶
      Z.obj (singleton a'))
    (he : ∀ n, f.obj (mark F n.singleton) = mark Z (e n).singleton) :
    (fiber F a).toCategory ⟶ (fiber Z a').toCategory :=
  liftToInduced (fun n : ObjectFamily a' => mark Z n.singleton) (fiberInclusion F a ≫ f) e he

@[reassoc] lemma fiberBridge_fiberInclusion (e : ObjectFamily a → ObjectFamily a')
    (f : F.obj (singleton a) ⟶ Z.obj (singleton a'))
    (he : ∀ n, f.obj (mark F n.singleton) = mark Z (e n).singleton) :
    fiberBridge e f he ≫ fiberInclusion Z a' = fiberInclusion F a ≫ f := liftToInduced_point ..

lemma iso_fiberBridge (e : ObjectFamily a → ObjectFamily a') (f : F.obj (singleton a) ⟶
      Z.obj (singleton a'))
    (he : ∀ n, f.obj (mark F n.singleton) = mark Z (e n).singleton)
    (be : Function.Bijective e) (hf : IsIso f) :
    IsIso (fiberBridge e f he) := by
  let := hf
  refine iso_of _ be ?_
  rintro x y _ _ rfl rfl
  change IsIso (on (fiberInclusion F a ≫ f) _ _)
  rw [← on_comp (fiberInclusion F a) f rfl rfl (a := x) (b := y) (he x) (he y)]
  exact inferInstanceAs (IsIso (on f (he x) (he y)))

end Bridge

namespace DecorationMap
variable {T' T'' : Decorations U} (r : DecorationMap T T')

def shiftLabels : Relabelling r.change :=
  ⟨fun n => r.objectTuple n, fun f n => r.actOnObjects f n⟩

/-- Restriction of shows along change of decorations. -/
def restrictDiagram : SpatialAlgebra.Diagram T' ⥤ SpatialAlgebra.Diagram T :=
  r.tight.toPreservesCuts.pull DGCat

lemma derives_restrictDiagram : Homotopical r.restrictDiagram :=
  r.tight.toPreservesCuts.homotopical_pull DGCat

variable (Z : SpatialAlgebra.Diagram T')

lemma mark_restrictDiagram (n : ObjectTuple x) :
    mark (r.restrictDiagram.obj Z) n = mark Z (r.objectTuple n) :=
  mark_pull r.tight.toPreservesCuts r.shiftLabels Z n

lemma isLocal_restrictDiagram (s : IsLocal Z) : IsLocal (r.restrictDiagram.obj Z) := by
  refine ⟨s.segal.pull r.tight.toPreservesCuts, fun x P p => ?_, fun x a => ?_⟩
  · change DKEquivalence (Z.map (r.tight.active (x.active_step p)))
    simpa only [step] using s.prismLocal (r.change.obj x) p
  · obtain ⟨n, k⟩ := s.labelsEssSurj (r.change.obj x) a
    obtain ⟨n, rfl⟩ := r.objectTuple.surjective n
    exact ⟨n, (r.mark_restrictDiagram Z n).symm ▸ k⟩

/-- Head comparison on changing decorations. -/
def fiberMap (a : Color T P) :
    (fiber (r.restrictDiagram.obj Z) a).toCategory ⟶ (fiber Z (r.color a)).toCategory :=
  fiberBridge r.objectFamily (𝟙 (Z.obj (singleton (r.color a))))
    (fun n => r.mark_restrictDiagram Z n.singleton)

instance (a : Color T P) : IsIso (r.fiberMap Z a) :=
  iso_fiberBridge (F := r.restrictDiagram.obj Z) (Z := Z)
    r.objectFamily (𝟙 (Z.obj (singleton (r.color a)))) (fun n => r.mark_restrictDiagram Z
        n.singleton)
    r.objectFamily.bijective (IsIso.id _)

@[reassoc] lemma fiberMap_fiberInclusion (a : Color T P) :
    r.fiberMap Z a ≫ fiberInclusion Z (r.color a) = fiberInclusion (r.restrictDiagram.obj Z) a := by
  unfold DecorationMap.fiberMap
  erw [fiberBridge_fiberInclusion, comp_id]

@[reassoc] lemma fiberMap_pull (a : Color T P) (p : Q ⟶ P) :
    fiberPull (r.restrictDiagram.obj Z) a p ≫ r.fiberMap Z (a.pull p) =
      r.fiberMap Z a ≫ fiberPull Z (r.color a) p := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  erw [assoc, assoc, DecorationMap.fiberMap_fiberInclusion r Z (a.pull p), fiberPull_fiberInclusion,
      fiberPull_fiberInclusion,
    fiberMap_fiberInclusion_assoc]
  congr 1
  change Z.map (r.tight.active ((singleton a).active_step p)) = _
  simp only [step]

@[reassoc] lemma fiberMap_unary (f : Unary a b) :
    fiberUnary (r.restrictDiagram.obj Z) f ≫ r.fiberMap Z b =
      r.fiberMap Z a ≫ fiberUnary Z (r.unary f) := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  erw [assoc, assoc, DecorationMap.fiberMap_fiberInclusion r Z b, fiberUnary_fiberInclusion,
      fiberUnary_fiberInclusion, fiberMap_fiberInclusion_assoc]
  congr 1
  change Z.map (r.tight.active f.active_toArrow) = _
  simp only [map_toArrow]

variable {Z}

@[reassoc] lemma fiberMap_map {Z' : SpatialAlgebra.Diagram T'} (f : Z ⟶ Z') (a : Color T P) :
    SpatialAlgebra.fiberMap (r.restrictDiagram.map f) a ≫ r.fiberMap Z' a =
      r.fiberMap Z a ≫ SpatialAlgebra.fiberMap f (r.color a) := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  erw [assoc, assoc, DecorationMap.fiberMap_fiberInclusion r Z' a,
      SpatialAlgebra.fiberMap_fiberInclusion, SpatialAlgebra.fiberMap_fiberInclusion,
      fiberMap_fiberInclusion_assoc]
  rfl

lemma fiberMap_seq (s : DecorationMap T' T'') (Z : SpatialAlgebra.Diagram T'') (a : Color T P) :
    (r.seq s).fiberMap Z a =
      r.fiberMap (s.restrictDiagram.obj Z) a ≫ s.fiberMap Z (r.color a) := by
  refine fiberInclusion_ext (fun _ => rfl) ?_
  refine ((r.seq s).fiberMap_fiberInclusion Z a).trans (Eq.symm ?_)
  exact (assoc ..).trans ((congrArg (r.fiberMap (s.restrictDiagram.obj Z) a ≫ ·)
        (s.fiberMap_fiberInclusion Z _)).trans
    (r.fiberMap_fiberInclusion (s.restrictDiagram.obj Z) a))

end DecorationMap

end

end OAI.Geometry.Skein.SpatialAlgebra

namespace OAI.Geometry.Skein.SpatialAlgebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open EnhancedSewing OAI.CategoryTheory.DG

universe w v u
variable {h : PhaseMode} {U : Signatures h} {T : Decorations U}
variable {P Q R : Topology.Prism} {a b c : Color T P}

attribute [local instance] DGCat.relativeDK

def enhancedFamily (F : SpatialAlgebra.Diagram T) : EnhancedFamily T where
  dg := fiber F
  pull c r := MarkedDG.strict (fiberPull F c r)
  pull_obj _ _ _ := rfl
  pull_id c := by rw [fiberPull_id, MarkedDG.strict_id]
  pull_comp c r s := by rw [fiberPull_comp, MarkedDG.strict_comp]

def fibers (T : Decorations U) : SpatialAlgebra.Diagram T ⥤ EnhancedFamily T where
  obj := enhancedFamily
  map f :=
    { app := fun c => MarkedDG.strict (fiberMap f c)
      obj := fun _ _ => rfl
      natural := fun c r => by
        change MarkedDG.strict _ ≫ _ = _ ≫ MarkedDG.strict _
        rw [← MarkedDG.strict_comp, ← MarkedDG.strict_comp, fiberMap_pull] }
  map_id F := by
    apply EnhancedFamily.Hom.ext
    intro P c
    exact congrArg MarkedDG.strict (fiberMap_id F c)
  map_comp f g := by
    apply EnhancedFamily.Hom.ext
    intro P c
    exact (congrArg MarkedDG.strict (fiberMap_comp f g c)).trans (MarkedDG.strict_comp ..)

lemma IsLocal.enhancedFamily_pull {F : SpatialAlgebra.Diagram T} (s : IsLocal F) (c : Color T P)
    (r : Q ⟶ P) :
    MarkedDG.DKEquivalence ((enhancedFamily F).pull c r) :=
  (MarkedDG.dk_strict _).mpr (s.fiberPull c r)

lemma iso_fibers {F G : SpatialAlgebra.Diagram T} {f : F ⟶ G} (w : WeakEq f) :
    IsIso ((fibers T).map f) :=
  EnhancedFamily.Hom.isIso _ fun c =>
    ((MarkedDG.dk_strict _).mpr (dk_fiberMap w c)).qff.isIso Function.bijective_id

end

end OAI.Geometry.Skein.SpatialAlgebra
