import OAI.Geometry.ExoticSphere.Western.GeneratingRows
import OAI.Geometry.Skein.CylinderFamilies
import OAI.Geometry.Skein.SeamAction.Sewing

/-!
Compression preserves the distinguished vacuum class in the comparison of the two page kernels.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Compression
open OAI.CategoryTheory.DG Skein.SeamAction Skein.EnhancedSewing Decomposition Skein.Collar
  Skein.SpatialAlgebra OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap
  OAI.CategoryTheory.DG.SegalKernel OAI.CategoryTheory.DG.GrassmannH
open Manifold.Cutting Manifold.TangentOrientation
open Manifold.Gluing hiding ClosedSpan
open _root_.CategoryTheory hiding Arrow
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {D : PhasePair} {m : D.Reflection}
    {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'}
    {S : Cutting P Q} {S' : Cutting P' Q'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'}
    (r : SewingAction m E)

abbrev pairedRows (R : PhasedCategories) (S : Cutting P Q) :=
  region R gluingSystem S.split

def rows (S : Cutting P Q) :
    GeneratingRows (P.front E) (Q.front E) 0 (pairedRows m.diskAction S) where
  LeftLabel := P.pieceLabel E 0
  RightLabel := Q.pieceLabel E 0
  left := MarkedObject.label
  right := MarkedObject.label
  pairIndex x y := (r.toReflectionData.joint S x y).wire
  generates_left := generates r.toReflectionData P
  generates_right := generates r.toReflectionData Q
  region _ := ⟨by rintro ⟨x,y,rfl⟩; exact ⟨.ofWire E _ (P.shiftEast x),.ofWire E _ y,rfl⟩,
    by rintro ⟨x,y,rfl⟩; exact ⟨_,_,rfl⟩⟩

lemma hasRowTests (S : Cutting P Q) :
    HasRowTests (r.pairingData S) (rows r S) :=
  fun x y => ⟨r.pairLabel S x y⟩

private lemma graphPoint_heq {I I' : Type} {D : Morita.IndexedCategory I}
    {D' : Morita.IndexedCategory I'}
    {k : I → I'} {i : I} {i' : I'}
    (F : Morita.QuasiFunctor D D' k) (e : k i = i') :
    HEq (F.grassmannMark i) (graphPoint F e) := by subst i'; rfl

lemma mapsTests (w : CutEmbedding k S S') {j : SurfacePoints .lifted Y → SurfacePoints .lifted Y'}
    (t : PushesMarkings k id id j) :
    MapsTests (F := w.inducedGluingMap m.diskAction .lifted) (r.link w t) (rows r S) := by
  intro x y
  let x' := w.west.mapLabel (t 0) x
  let y' := w.east.mapLabel (t 0) y
  refine ⟨_, _, _, r.pairLabel S x y, r.pairLabel S' x' y',
    congrArg MarkedObject.wire (r.toReflectionData.joint_mapLabel w (t 0) x y), ?_⟩
  exact r.adapt w t (x := x) (y := y) (z := r.joint S x y)
    (x' := x') (y' := y') (z' := r.joint S' x' y') rfl rfl rfl rfl (graphPoint_heq ..)

section
variable {P' Q' : BoundaryPiece Y}

private lemma move_id (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat)
    (x) :
    (((PushesMarkings.refl (id : SurfacePoints .lifted Y → _)).move E).oriented true).app x = 𝟙 _ :=
  PushesMarkings.move_refl ..

abbrev pageModuleMap (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat)
    (F : PieceEmbedding (.refl Y) P P') : ModuleDiagram.Hom (P.front E) (P'.front E) :=
  (F.moduleAction (.refl id) E true).adapt (move_id E)

lemma pageModuleMap_preservesVacuum (F : PieceEmbedding (.refl Y) P P') :
    ((pageModuleMap E F).atVertex 0).obj (P.vacuum E).label = (P'.vacuum E).label :=
  pageEmbeddingFunctor_preservesVacuum E F

variable {S' : Cutting P' Q'}

lemma horizontal (w : CutEmbedding (.refl Y) S S') :
    ∃ l : (r.pairingData S).BaseChange (r.pairingData S')
      (w.inducedGluingMap m.diskAction .lifted).bimodule (pageModuleMap E w.west) (pageModuleMap E w.east),
      CompatibleTests (F := w.inducedGluingMap m.diskAction .lifted) l (r.vacuum S) (r.vacuum S')
        (vacuum_fixed E w) := by
  suffices ∀ c (h : _),
      ∃ l : (r.pairingData S).BaseChange (r.pairingData S') (w.inducedGluingMap m.diskAction .lifted).bimodule
        ((w.west.moduleAction (.refl id) E true).adapt (a' := c) h)
        ((w.east.moduleAction (.refl id) E true).adapt h),
        CompatibleTests (F := w.inducedGluingMap m.diskAction .lifted) l (r.vacuum S) (r.vacuum S') (vacuum_fixed E w) from
    this _ (move_id E)
  intro c h
  cases AlgebraDiagram.Map.ext (funext h)
  refine ⟨r.link w (.refl id), ?_⟩
  exact r.adapt w (.refl id) (x := P.vacuum E) (y := Q.vacuum E) (z := S.vacuum E)
    (x' := P'.vacuum E) (y' := Q'.vacuum E) (z' := S'.vacuum E)
    (r.joint_vacuum S) (r.joint_vacuum S')
    (w.west.mapLabel_vacuum E) (w.east.mapLabel_vacuum E) (graphPoint_heq ..)

end

abbrev PairedModule (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat)
    (P Q : BoundaryPiece Y) :=
  SegalKernel (Q.front E) (P.front E)

abbrev VacuumPoint (A : PairedModule E P Q) :=
  VertexClass A 0 (Q.vacuum E).label (P.vacuum E).label

variable {A : PairedModule E P Q} {A' : PairedModule E P' Q'}

def RepresentsVacuum (S : Cutting P Q) {A : PairedModule E P Q} (x : VacuumPoint A)
    (v : KernelClass (spanCategory m.diskAction S) atObjectUnit) :=
  RepresentsPoint (r.vacuum S) x v

private lemma positive_zero : positiveCount (0 : SurfacePoints .lifted Y) = 0 := by
  simp [positiveCount, show (0 : SurfacePoints .lifted Y).points.sites = ∅ from rfl]

lemma exists_vacuum_rep (S : Cutting P Q) {A : PairedModule E P Q} {x : VacuumPoint A}
    (h : IsPure 0 x) :
    ∃ v, RepresentsVacuum r S x v :=
  exists_representative (r.vacuum S) positive_zero h

section

variable {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
  {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
  {S : Cutting (BoundaryPiece.ofEast M e) Q} {A : PairedModule E (BoundaryPiece.ofEast M e) Q}
  {r}

/-- Reading formula at an east-oriented west page. -/
lemma RepresentsVacuum.read
    {x : VacuumPoint A} {v}
    (h : RepresentsVacuum r S x v)
    {c : KernelClass (pageCategory E Q) (pageCategory E (BoundaryPiece.ofEast M e))}
    (p : RepresentsImage x c) :
    pairing m.diskAction gluingSystem S v =
      (EnhancedSewing.Corner.reflect m.diskAction .lifted M).kernel ≫ᶜ
      ((pageEquiv r.toReflectionData Q).kernel ≫ᶜ c ≫ᶜ
        (pageEquiv r.toReflectionData (BoundaryPiece.ofEast M e)).rightAdjoint).transpose := by
  obtain ⟨_, s, h⟩ := h
  exact represents_evaluation (r.jointAction S s 0) positive_zero (representsEquiv ..)
    (representsEquiv ..)
    p (gluingSystem.glue_empty _ _) h
    ((heq_of_eq (r.jointAction_sp S s _ _ x)).trans (r.evaluatePair_vacuum S s x))

end

private lemma reindex_point {I : Type} {A : Morita.IndexedCategory I} {i j : I}
    (M : Morita.PointedLeftModule A i) (e : i = j) :
    HEq (GrassmannH.pure (M.cast e rfl).point) (GrassmannH.pure M.point) := by subst j; rfl

lemma of_insertion (S : Cutting P Q) {A : PairedModule E P Q}
    (x : VacuumPoint A) (M : Morita.PointedLeftModule (spanCategory m.diskAction S).A emptyTangle)
    (s : (r.pairingData S).Corresponds M.bimodule A)
    (k : HEq (r.evaluatePair S s (P.vacuum E) (Q.vacuum E) x) (GrassmannH.pure M.point)) :
    RepresentsVacuum r S x M.kernelClass :=
  ⟨_, s, _, M.point_degree, eq_of_heq (k.symm.trans (r.evaluatePair_vacuum S s x)), rfl⟩

abbrev identityPoint (P : BoundaryPiece Y) : VacuumPoint (r.identityAction P) :=
  unitAtVertex (r.segal P) 0 _

section

variable {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
  {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
  (S : Cutting (BoundaryPiece.ofEast M e) (BoundaryPiece.ofEast M e))

private lemma map_identity (P : BoundaryPiece Y) :
    GrassmannH.map (r.modelComparison.transferHomology (P.vacuum E) (P.vacuum E))
      (GrassmannH.pure ((m.diskAction.C (endAt P.cell 0)).one emptyTangle)) =
        identityPoint r P := by
  rw [map_pure]
  exact congrArg GrassmannH.pure (r.modelComparison.transferHomology_one (P.vacuum E))

private lemma doubleMapSp_identity (R : PhasedCategories) (c : Gluing)
    (d : DoubleModule R c S.split .lifted) :
    d.doubleMapSp (p := 0) emptyTangle emptyTangle (GrassmannH.pure
        ((R.C (endAt M 0)).one emptyTangle)) = GrassmannH.pure d.gluedVacuumModule.point :=
  (d.doubleMapEtch (p := 0) emptyTangle emptyTangle (monomial_pure
        ((R.C (endAt M 0)).one_degree emptyTangle))).2

lemma representsVacuum_cap :
    RepresentsVacuum r S (identityPoint r _) (r.cap S.split).vacuumModule.kernelClass := by
  refine of_insertion r S _ _ (r.identityIntertwiner S) ?_
  refine HEq.trans (heq_of_eq ?_) (reindex_point (r.cap S.split).gluedVacuumModule
      (gluingSystem.glue_empty _ _)).symm
  rw [← map_identity, ← r.doubleMapSp_eq_evaluatePair]
  exact doubleMapSp_identity S _ _ (r.cap S.split)

end

/-- `SurfacePoints` transport strict at vacuum. -/
def transportedLabel (k : Manifold.Collars.OrientedEmbedding Y Y') (p : SurfacePoints .lifted Y) :
    SurfacePoints .lifted Y' :=
  @ite _ (p = 0) p.decidableEqZero 0 (Skein.Cylinder.pushLabel k p)

lemma compatible_reindex (k : Manifold.Collars.OrientedEmbedding Y Y') :
    PushesMarkings k id id (transportedLabel k) := by
  intro p
  dsimp only [transportedLabel, id]
  split
  · subst p
    exact .zero k
  exact .carryEye k p

abbrev reindexedPageMap (E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat)
    (f : PieceEmbedding k P P') :=
  f.moduleAction (compatible_reindex k) E true

variable (E) in
lemma reindexedPageMap_preservesVacuum (f : PieceEmbedding k P P') :
    ((reindexedPageMap E f).atVertex 0).obj (P.vacuum E).label = (P'.vacuum E).label :=
  pageEmbeddingFunctor_preservesVacuum E f

include r in
lemma dk_reindexedPageMap (f : PieceEmbedding k P P')
    (h : (pagePushforward m.diskAction f).IsEquivalence) :
    DGCat.DKEquivalence ((reindexedPageMap E f).atVertex 0) :=
  dk_pageEmbeddingFunctor r.toReflectionData f h

variable (E) in
lemma reindexedPageMap_comp {B : BoundaryPiece Y} (F : PieceEmbedding (.refl Y) B P)
    (f : PieceEmbedding k P P') :
    ((pageModuleMap E F).comp (reindexedPageMap E f)).Agree (reindexedPageMap E (k := k)
        (F.thenP f)) := by
  intro x
  exact (F.moduleAction_thenP f (.refl id) (compatible_reindex k) E true x).symm

lemma RepresentsVacuum.isoOnRows_iff {r : SewingAction m E}
    (w : CutEmbedding k S S')
    {x : VacuumPoint A} {x' : VacuumPoint A'} {v v'}
    (h : RepresentsVacuum r S x v)
    (h' : RepresentsVacuum r S' x' v') :
    IsoOnRows (pairedRows m.diskAction S) v ((spanAction m.diskAction w).kernel ≫ᶜ v') ↔
      PreservesPoint 0 (reindexedPageMap E w.east) (reindexedPageMap E w.west) x x' := by
  rw [spanAction_eq E]
  apply (mapsTests r w (compatible_reindex k)).isoOnRows_iff _ h h'
  exact r.adapt w (compatible_reindex k)
    (x := P.vacuum E) (y := Q.vacuum E) (z := S.vacuum E)
    (x' := P'.vacuum E) (y' := Q'.vacuum E) (z' := S'.vacuum E)
    (r.joint_vacuum S) (r.joint_vacuum S')
    (w.west.mapLabel_vacuum E) (w.east.mapLabel_vacuum E) (graphPoint_heq ..)

variable {R : BoundaryPiece Y}
    (f : PieceEmbedding (.refl Y) R P) (g : PieceEmbedding (.refl Y) R Q)

abbrev graphPointAt :
    VacuumPoint (P := P) (Q := R) (segalGraph (r.segal P) (pageModuleMap E f)) :=
  graphMark _ _ (pageModuleMap_preservesVacuum f)

abbrev cographPointAt :
    VacuumPoint (P := R) (Q := Q) (segalCograph (r.segal Q) (pageModuleMap E g)) :=
  cographMark _ _ (pageModuleMap_preservesVacuum g)

abbrev compositePoint : VacuumPoint (P := P) (Q := Q)
    (compose (r.segal R) (segalCograph (r.segal Q) (pageModuleMap E g))
        (segalGraph (r.segal P) (pageModuleMap E f))) :=
  pairVertexClasses (r.segal R) (cographPointAt r g) (graphPointAt r f)

lemma representsImage_graphPointAt : RepresentsImage (graphPointAt r f) (path E f).kernel :=
  representsImage_graphMark _ _ _

lemma representsImage_cographPointAt :
    RepresentsImage (cographPointAt r g) (path E g).rightAdjoint :=
  representsImage_cographMark _ _ _

lemma representsImage_compositePoint :
    RepresentsImage (compositePoint r f g) ((path E g).rightAdjoint ≫ᶜ (path E f).kernel) :=
  (representsImage_cographPointAt r g).gather _ (representsImage_graphPointAt r f)

private lemma convert_read {A A' B B' C C' : PointedCategory}
    {f : PointedFunctor A B} {g : PointedFunctor A C} {f' : PointedFunctor A' B'}
      {g' : PointedFunctor A' C'}
    {i : PointedFunctor A A'} {j : PointedFunctor B B'} {k : PointedFunctor C C'}
    (a : f ≫ᵥ j = i ≫ᵥ f') (b : g ≫ᵥ k = i ≫ᵥ g')
    (h : i.IsEquivalence) (p : j.IsEquivalence) (q : k.IsEquivalence) :
    k.kernel ≫ᶜ (g'.rightAdjoint ≫ᶜ f'.kernel) ≫ᶜ j.rightAdjoint = g.rightAdjoint ≫ᶜ f.kernel := by
  rw [← KernelClass.unit_compose f'.kernel, ← h.morita.rightAdjoint_kernel,
      KernelClass.assoc i.rightAdjoint,
    ← PointedFunctor.kernel_compose, ← KernelClass.assoc g'.rightAdjoint, ← PointedFunctor.rightAdjoint_compose,
    ← a, ← b, PointedFunctor.kernel_compose, PointedFunctor.rightAdjoint_compose]
  simp only [KernelClass.assoc, p.fullyFaithful.kernel_rightAdjoint, KernelClass.compose_unit]
  rw [←KernelClass.assoc, q.fullyFaithful.kernel_rightAdjoint, KernelClass.unit_compose]

lemma compositePoint_read
    {M : Manifold.Collars.OrientedBody Y.toOpenManifold}
      {e : Orientation.boundary M.toRegionOver M.orientation = Y.orientation.neg}
    (f : PieceEmbedding (.refl Y) R (BoundaryPiece.ofEast M e))
    (g : PieceEmbedding (.refl Y) R Q)
    {S : Cutting (BoundaryPiece.ofEast M e) Q} {v}
    (h : RepresentsVacuum r S (compositePoint r f g) v) :
    pairing m.diskAction gluingSystem S v =
      (EnhancedSewing.Corner.reflect m.diskAction .lifted M).kernel ≫ᶜ
        ((pagePushforward m.diskAction g).rightAdjoint ≫ᶜ
            (pagePushforward m.diskAction f).kernel).transpose := by
  rw [h.read (representsImage_compositePoint r f g),
    convert_read (marked_square r.toReflectionData f) (marked_square _ g)
      (iso_pageEquiv ..) (iso_pageEquiv ..) (iso_pageEquiv ..)]

open PageFibration

variable {rt : HeightSplitting} {p : SeamDecomposition rt} {o : WestComplement p} {a : WestPages o}
    (t : CompressedPages a)

abbrev compressedPoint := compositePoint r (leftPageEmbedding t) (rightPageEmbedding t)

private lemma exists_compressedVacuum :
    ∃ w : CompressedVacuum m.diskAction gluingSystem t,
      RepresentsVacuum r (joinedSpan t) (compressedPoint r t) w.module.kernelClass := by
  obtain ⟨v, h⟩ :=
    exists_vacuum_rep r (joinedSpan t) (representsImage_compositePoint r (leftPageEmbedding t)
        (rightPageEmbedding t)).degree_zero
  induction v using KernelClass.ind with
  | _ M => exact ⟨⟨M,compositePoint_read r (leftPageEmbedding t) (rightPageEmbedding t) h⟩,h⟩

def compressedVacuum : CompressedVacuum m.diskAction gluingSystem t :=
  (exists_compressedVacuum r t).choose

lemma representsVacuum_compressedPoint :
    RepresentsVacuum r (joinedSpan t) (compressedPoint r t)
      (compressedVacuum r t).module.kernelClass :=
  (exists_compressedVacuum r t).choose_spec

end Western.Compression

end

end OAI.Geometry.ExoticSphere
