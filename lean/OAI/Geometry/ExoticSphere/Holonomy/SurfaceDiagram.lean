import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels
import OAI.Geometry.Skein.SpatialAlgebra.PhasePair

/-!
The diagram of surface operations evaluates on each singleton surface and carries a distinguished
vacuum.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK

variable {F : ProductChart} {h : PhaseMode} {P : Topology.Prism}
variable {x y z : SurfaceContexts}

namespace SurfaceContexts

def framing (h : PhaseMode) :
    IndexedSubstitution.Map DecomposableCharts (ColorsOverPrism (allSignatures h)) (𝟭 _) where
  send p l := l.1.color h p.unop
  map _ := {
    term s := DisjointFamily.inducedOperation s h
    support _ := rfl
    variable_eq _ _ := DisjointFamily.inducedOperation_var ..
    substitution _ _ _ _ := DisjointFamily.inducedOperation_sub ..
  }
  nat _ := rfl

abbrev cylinderMap (h : PhaseMode) : SurfaceContexts ⥤ Index (allSignatures h) :=
  (framing h).totalMap

lemma cylinder_preservesCuts (h : PhaseMode) : PreservesCuts (cylinderMap h) :=
  (framing h).strictOnSlots.preservesSlots.toPreservesCuts

/-- Change of prism. -/
abbrev changeParameter (x : SurfaceContexts) (P : Topology.Prism) : SurfaceContexts :=
  ⟨Opposite.op P, x.fiber.len, x.fiber.color⟩

abbrev reparametrize (x : SurfaceContexts) (r : P ⟶ x.base.unop) : x ⟶ changeParameter x P :=
  Grothendieck.lift _ r.op _

lemma active_reparametrize (x : SurfaceContexts) (r : P ⟶ x.base.unop) :
    Active (reparametrize x r) := fun i => ⟨i, (TermContext.slotMap_some_iff
          (reparametrize x r).fiber i i).mpr rfl⟩

lemma cylinderMap_reparametrize (h : PhaseMode) (x : SurfaceContexts) (r : P ⟶ x.base.unop) :
    (cylinderMap h).map (reparametrize x r) = ((cylinderMap h).obj x).step r :=
  Index.ext rfl fun j => DisjointFamily.inducedOperation_var x.productChart j

abbrev SectionLabels (x : SurfaceContexts) (h : PhaseMode) :=
  ObjectTuple ((cylinderMap h).obj x)

def emptySection (x : SurfaceContexts) (h : PhaseMode) : SectionLabels x h :=
  fun _ => vacuumLabel ..

abbrev pushLabels (f : x ⟶ y) (n : SectionLabels x h) : SectionLabels y h :=
  actOnObjects ((cylinderMap h).map f) n

lemma pushLabels_emptySection (f : x ⟶ y) :
    pushLabels f (emptySection x h) = emptySection y h :=
  funext fun j => DisjointFamily.inducedOperation_vacuumLabel (disjointFamily f j)

lemma pushLabels_id (n : SectionLabels x h) : pushLabels (𝟙 _) n = n := by
  rw [pushLabels, (cylinderMap h).map_id]; exact actOnObjects_id n

lemma pushLabels_comp (f : x ⟶ y) (g : y ⟶ z) (n : SectionLabels x h) :
    pushLabels (f ≫ g) n = pushLabels g (pushLabels f n) := by
  rw [pushLabels, Functor.map_comp]; exact actOnObjects_comp _ _ _

lemma pushLabels_reparametrize (r : P ⟶ x.base.unop) (n : SectionLabels x h) :
    pushLabels (reparametrize x r) n = fun i => (n i).pull r := by
  rw [pushLabels, cylinderMap_reparametrize]
  rfl

def wireSection (F : ProductChart) (P : Topology.Prism) (a : PhasedTangle (nil h F.cylinder)) :
    ObjectFamily (F.color h P) :=
  constantFamilyObjectFamily P (decoratedTangle a)

def readWire (F : ProductChart) (p : P) (n : ObjectFamily (F.color h P)) :
    PhasedTangle (nil h F.cylinder) :=
  basedTangle _ (n.get p)

def extractWire (s : F.Decomposable) (n : SectionLabels (singleContext s) h) :
    PhasedTangle (nil h F.cylinder) :=
  readWire F Topology.Prism.unit.point (n (0 : Fin 1))

def singletonLabel (s : F.Decomposable) (a : PhasedTangle (nil h F.cylinder)) :
    SectionLabels (singleContext s) h :=
  fun _ => wireSection F Topology.Prism.unit a

lemma extractWire_singletonLabel (s : F.Decomposable) (a : PhasedTangle (nil h F.cylinder)) :
    extractWire s (singletonLabel s a) = a := rfl

lemma singletonLabel_extractWire (s : F.Decomposable) (n : SectionLabels (singleContext s) h) :
    singletonLabel s (extractWire s n) = n := by
  funext i
  cases (show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..)
  apply ObjectFamily.ext
  intro p
  cases Topology.Prism.unit_eq p Topology.Prism.unit.point
  rfl

lemma singletonLabel_bijective (s : F.Decomposable) :
    Function.Bijective (singletonLabel (h := h) s) :=
  (Equiv.mk _ _ (extractWire_singletonLabel s) (singletonLabel_extractWire s)).bijective

lemma dim_cylinderMap (h : PhaseMode) (f : x ⟶ y) :
    (dim h).map ((cylinderMap h).map f) = (cylinderMap .bare).map f :=
  Index.ext rfl fun j => (disjointFamily f j).forget_inducedOperation

abbrev eraseLabels (n : SectionLabels x h) : SectionLabels x .bare :=
  (renameDim h).go n

lemma eraseLabels_pushLabels (f : x ⟶ y) (n : SectionLabels x h) :
    eraseLabels (pushLabels f n) = pushLabels f (eraseLabels n) := by
  rw [pushLabels, pushLabels, ← dim_cylinderMap h]
  exact ((renameDim h).nat _ _).symm

end SurfaceContexts

open SurfaceContexts

abbrev cylinderDiagram (S : PhasePair) (h : PhaseMode) : SplitDiagram SurfaceContexts DGCat :=
  (cylinder_preservesCuts h).pullObj (labelledDiagram (S.globalDiagram h))

namespace cylinderDiagram
variable (S : PhasePair) (h : PhaseMode)

theorem segal : (cylinderDiagram S h).Segal :=
  (S.isLocal h).labelledDiagram.segal.pull (cylinder_preservesCuts h)

theorem steps (x : SurfaceContexts) (r : P ⟶ x.base.unop) :
    WeakEq ((cylinderDiagram S h).map (active_reparametrize x r)) := by
  change DGCat.DKEquivalence ((labelledDiagram (S.globalDiagram h)).map
      ((cylinder_preservesCuts h).active (active_reparametrize x r)))
  simp only [cylinderMap_reparametrize]
  exact (S.isLocal h).labelledDiagram.prismLocal ((cylinderMap h).obj x) r

theorem restrictToAtlas_here {A : Atlas} (a : A.Decomposable) :
    (contextEnvironment A).IsLocal (restrictToAtlas a (cylinderDiagram S h)).activeCat :=
  (here_iff _).mpr (fun {_ _} f u =>
    steps S h ((includeContexts a false).obj ⟨_, u⟩) f.unop)

open OAI.CategoryTheory.DG.DGCat

abbrev emptyBoundaryFiber (M : Manifold.Collars.CollaredPiece 2) :
    CategoryTheory.BigradedDG.Morita.IndexedCategory (PhasedTangle (nil h M)) :=
  phasedFiber (S.globalDiagram h) (nil h M)

def sectionAt (s : F.Decomposable) :
    (emptyBoundaryFiber S h F.cylinder).toCategory ⟶ (cylinderDiagram S h).obj (singleContext s) :=
  inducedInclusion (A := (cylinderDiagram S h).obj (singleContext s)) (singletonLabel s)

instance (s : F.Decomposable) : IsIso (sectionAt S h s) :=
  iso_inducedInclusion (A := (cylinderDiagram S h).obj (singleContext s)) _ (singletonLabel_bijective s)

lemma sectionAt_eq (s : F.Decomposable) :
    sectionAt S h s =
      enterPhasedFiber _ _ ≫ toVertexFiber _ _ ≫ enterFiber _ _ := rfl

def evaluate (s : F.Decomposable) :
    (cylinderDiagram S h).obj (singleContext s) ⟶ (emptyBoundaryFiber S h F.cylinder).toCategory :=
  liftToInduced (A := (cylinderDiagram S h).obj (singleContext s)) (singletonLabel s) (𝟙 _)
    (extractWire s) (fun _ => (singletonLabel_extractWire s _).symm)

@[reassoc] lemma evaluate_sectionAt (s : F.Decomposable) :
    evaluate S h s ≫ sectionAt S h s = 𝟙 _ :=
  liftToInduced_point (A := (cylinderDiagram S h).obj (singleContext s)) _ _ _ _

@[reassoc] lemma sectionAt_evaluate (s : F.Decomposable) :
    sectionAt S h s ≫ evaluate S h s = 𝟙 _ := by
  rw [← cancel_mono (sectionAt S h s), assoc, evaluate_sectionAt, id_comp, comp_id]

instance (s : F.Decomposable) : IsIso (evaluate S h s) :=
  ⟨sectionAt S h s, evaluate_sectionAt S h s, sectionAt_evaluate S h s⟩

def erasePhase : cylinderDiagram S h ⟶ cylinderDiagram S .bare where
  app x := (S.erasing h).diagramArrow ((cylinderMap h).obj x)
  natural hf := by
    refine ((S.erasing h).labelledDiagramArrow_natural ((cylinder_preservesCuts h).active hf)).trans
      ?_
    simp only [dim_cylinderMap]
    rfl
  unit e := (S.erasing h).globalDiagramDim.unit ((cylinder_preservesCuts h).blank _ e)
  split c := by
    refine Eq.trans ?_ ((S.erasing h).globalDiagramDim.split ((cylinder_preservesCuts h).cuts c))
    suffices (cylinderDiagram S _).split c = (labelledDiagram (S.globalDiagram .bare)).split
        ((tight_dim h).cuts ((cylinder_preservesCuts h).cuts c)) from
      congrArg ((S.erasing h).diagramArrow _ ≫ ·) this
    simp only [dim_cylinderMap]
    rfl

@[reassoc] lemma sectionAt_erasePhase (s : F.Decomposable) :
    sectionAt S h s ≫ (erasePhase S h).app (singleContext s) =
      S.down (nil h F.cylinder) ≫ sectionAt S .bare s :=
  rfl

@[reassoc] lemma evaluate_erasePhase (s : F.Decomposable) :
    evaluate S h s ≫ S.down (nil h F.cylinder) =
      (erasePhase S h).app (singleContext s) ≫ evaluate S .bare s := by
  rw [← cancel_epi (sectionAt S h s), sectionAt_evaluate_assoc,
      sectionAt_erasePhase_assoc, sectionAt_evaluate]
  exact (comp_id _).symm

end cylinderDiagram

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy.cylinderDiagram

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SpatialAlgebra
open SurfaceContexts

variable (S : PhasePair) (h : PhaseMode)

section identification

open AtlasContexts in
lemma surfaceDiagram_unaryPlacement {A : Atlas} {g : Bool} (l k : A.Label)
    (f : FiberEmbedding (A.productChart l).surface (A.productChart k).surface) (p : g = false →
        f.flip = false) :
    (AtlasContexts.surfaceDiagram A h g).map (AtlasContexts.placement l k f p) =
      (vertexUnary (Skein.PhasedTangle.phasedUnary (emptyInsertions.one h _ _
              (into (A.productChart l) (A.productChart k) f)))).toArrow := by
  let shot :=
    vertexUnary (Skein.PhasedTangle.phasedUnary (emptyInsertions.one h _ _
          (into (A.productChart l) (A.productChart k) f)))
  symm
  let u (j i : Fin 1) :
      i ∈ (Index.operations shot.toArrow j).used ↔ AtlasContexts.hits
        (AtlasContexts.placement l k f p) i j := by
    cases (show i = j from Subsingleton.elim (α := Fin 1) ..)
    exact iff_of_true (shot.mem_atInput (u := fun _ : Fin 1 =>
      (A.productChart l).color h Topology.Prism.unit) j) rfl

  refine AtlasContexts.eq_map_of_restrictions (h := h) (AtlasContexts.placement l k f p)
    shot.toArrow rfl u ?_ ?_
  · intro j z i hi
    cases (show i = j from Subsingleton.elim (α := Fin 1) ..)
    exact congrArg Leg.embedding (shot.leg_atInput (u := fun _ : Fin 1 =>
      (A.productChart l).color h Topology.Prism.unit) j z)
  · exact funext fun j => ObjectFamily.ext fun z => congrArg decoratedTangle
      (emptyInsertions.unary_empty h _ _ (into (A.productChart l) (A.productChart k) f))

end identification

variable {F G : ProductChart}

lemma cylinderMap_placement (s : F.Decomposable) (t : G.Decomposable) (f : FiberEmbedding F.surface G.surface) :
    (cylinderMap h).map (placement s t f) =
      (vertexUnary (Skein.PhasedTangle.phasedUnary (emptyInsertions.one h _ _
              (into F G f)))).toArrow :=
  surfaceDiagram_unaryPlacement h (g := true) (A := pairAtlas F G) false true f (by simp)

variable (s : F.Decomposable) (t : G.Decomposable) (f : FiberEmbedding F.surface G.surface)

abbrev unaryStage (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (emptyBoundaryFiber S h M).toCategory ⟶ (emptyBoundaryFiber S h N).toCategory :=
  Skein.SpatialAlgebra.phasedUnary _ (emptyInsertions.one h _ _ e)

@[reassoc] lemma unaryStage_toe :
    unaryStage S h _ _ (into F G f) ≫ sectionAt S h t =
      sectionAt S h s ≫ (cylinderDiagram S h).map (active_placement s t f) := by
  change _ = _ ≫ (labelledDiagram (S.globalDiagram h)).map ((cylinder_preservesCuts h).active
      (active_placement s t f))
  simp only [cylinderMap_placement]
  rfl

@[reassoc] lemma toe_evaluate :
    (cylinderDiagram S h).map (active_placement s t f) ≫ evaluate S h t =
      evaluate S h s ≫ unaryStage S h _ _ (into F G f) := by
  rw [← cancel_mono (sectionAt S h t), assoc, evaluate_sectionAt,
    assoc, unaryStage_toe, evaluate_sectionAt_assoc, comp_id]

variable {S}

open OAI.CategoryTheory.DG.MarkedDG (strict strict_comp)

@[reassoc] lemma placement_comp_evaluate (R : S.Reflection) :
    strict ((cylinderDiagram S h).map (active_placement s t f)) ≫ strict (evaluate S h t) =
      strict (evaluate S h s) ≫ (R.diskAction.unaryPlacementAction h _ _ (into F G f)).markedMap := by
  rw [← strict_comp, toe_evaluate, strict_comp]; rfl

lemma unaryStage_vacuum (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (unaryStage S h M N e).obj emptyTangle = emptyTangle :=
  emptyInsertions.unary_empty ..

end Holonomy.cylinderDiagram

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy

open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.PhasedTangle
  Skein.SpatialAlgebra

namespace SurfaceContexts

private abbrev emptyContext : SurfaceContexts := ⟨Opposite.op Topology.Prism.unit, TermContext.nil⟩

private lemma emptyContext_diskLabel : IsEmpty (Slot emptyContext) :=
  inferInstanceAs (IsEmpty (Fin 0))

private def fromEmpty (x : SurfaceContexts) : emptyContext ⟶ x :=
  ⟨(Topology.Prism.const _ Topology.Prism.unit.point).op, fun _ => DisjointFamily.nil ..,
    by intro _ _ i; exact Fin.elim0 i⟩

private lemma eq_fromEmpty (x : SurfaceContexts) (g : emptyContext ⟶ x) : g = fromEmpty x := by
  rcases g with ⟨r, g⟩
  have e : r = (Topology.Prism.const _ Topology.Prism.unit.point).op :=
    Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)
  subst r
  have h : g = (fromEmpty x).fiber := by
    apply TermContext.hom_ext
    intro j
    exact DisjointFamily.ext (fun i => Fin.elim0 i) fun i => Fin.elim0 i
  cases h
  rfl

instance : HasInitialNullary SurfaceContexts :=
  .of_unique_hom emptyContext_diskLabel fromEmpty eq_fromEmpty

end SurfaceContexts

namespace cylinderDiagram

open SurfaceContexts MonoidalCategory

variable (S : PhasePair) (h : PhaseMode)
variable {F G : ProductChart}

def roots : Pointing (cylinderDiagram S h) where
  point x := DGCat.point (show ((cylinderDiagram S h).obj x).Obj from emptySection x h)
  natural _ := DGCat.unit_ext (pushLabels_emptySection _)
  unit _ := DGCat.unit_ext rfl
  split {x y z} {p q} _ := DGCat.unit_ext (by
    change (pushLabels p (emptySection x h), pushLabels q (emptySection x h)) =
      (emptySection y h, emptySection z h)
    rw [pushLabels_emptySection, pushLabels_emptySection])

abbrev pointedEmptyBoundaryFiber (M : Manifold.Collars.CollaredPiece 2) : Under (𝟙_ DGCat) :=
  Under.mk (DGCat.point (show (emptyBoundaryFiber S h M).toCategory.Obj from emptyTangle))

def pointedEvaluation (s : F.Decomposable) :
    (roots S h).pointed.obj (singleContext s) ⟶ pointedEmptyBoundaryFiber S h F.cylinder :=
  Under.homMk (evaluate S h s) (DGCat.unit_ext rfl)

def evaluationOnEnd (s : F.Decomposable) :
    (roots S h).endAlgebra.obj (singleContext s) ⟶ (emptyBoundaryFiber S h F.cylinder).endAlgebra
      emptyTangle :=
  CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map (pointedEvaluation S h s)

lemma evaluationOnEnd_eq (s : F.Decomposable) : cylinderDiagram.evaluationOnEnd S h s = 𝟙 _ := rfl

instance (s : F.Decomposable) : IsIso (cylinderDiagram.evaluationOnEnd S h s) :=
  IsIso.id _

@[reassoc] lemma evaluationOnEnd_spur (s : F.Decomposable) :
    namedMap (ho (cylinderDiagram.evaluationOnEnd S h s)) ≫ endInclusion (emptyBoundaryFiber S h F.cylinder)
      emptyTangle =
      markerInclusion ((roots S h).pointed.obj (singleContext s)) ≫ MarkedDG.strict
        (evaluate S h s) :=
  namedMap_endInclusion (pointedEvaluation S h s)

abbrev includeDiskCar (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    pointedEmptyBoundaryFiber S h M ⟶ pointedEmptyBoundaryFiber S h N :=
  Under.homMk (unaryStage S h M N e) (DGCat.unit_ext (unaryStage_vacuum ..))

def mapEnd (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (emptyBoundaryFiber S h M).endAlgebra emptyTangle ⟶ (emptyBoundaryFiber S h N).endAlgebra emptyTangle :=
  CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map (includeDiskCar S h M N e)

@[reassoc] lemma toe_pointedEvaluation (s : F.Decomposable) (t : G.Decomposable)
    (f : FiberEmbedding F.surface G.surface) :
    (roots S h).pointed.map (active_placement s t f) ≫ pointedEvaluation S h t =
      pointedEvaluation S h s ≫ includeDiskCar S h _ _ (into F G f) :=
  Under.UnderMorphism.ext (toe_evaluate S h s t f)

@[reassoc] lemma toe_evaluationOnEnd (s : F.Decomposable) (t : G.Decomposable)
    (f : FiberEmbedding F.surface G.surface) :
    (roots S h).endAlgebra.map (active_placement s t f) ≫ cylinderDiagram.evaluationOnEnd S h t =
      cylinderDiagram.evaluationOnEnd S h s ≫ mapEnd S h _ _ (into F G f) := by
  have e :=
    congrArg CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map (toe_pointedEvaluation S h s t f)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

variable {S}

lemma denotes_toEnd
    {I K : Type} {X : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
      {Y : CategoryTheory.BigradedDG.Morita.IndexedCategory K} {f : I → K}
    {u : CategoryTheory.BigradedDG.Morita.QuasiFunctor X Y f} {i : I} {j : K} (e : f i = j)
    {d : DerivedHom (X.endAlgebra i) (Y.endAlgebra j)} :
    DerivedBimodule.Represents d (u.toEnd i j e) ↔ namedMap d ≫ endInclusion Y j =
      endInclusion X i ≫ u.markedMap := by
  subst j
  exact denotes_endAt

lemma mapEnd_denotes (R : S.Reflection)
    (M N : Manifold.Collars.CollaredPiece 2) (e : Manifold.Collars.OrientedEmbedding M.inside
        N.inside) :
    DerivedBimodule.Represents (ho (mapEnd S h M N e)) (R.diskAction.post h M N e) :=
  (denotes_toEnd (u := R.diskAction.unaryPlacementAction h M N e)
      (R.diskAction.emptyBoundaryOps.unary_empty ..)).mpr
    (namedMap_endInclusion (includeDiskCar S h M N e))

end cylinderDiagram

end Holonomy

end

end OAI.Geometry.ExoticSphere
