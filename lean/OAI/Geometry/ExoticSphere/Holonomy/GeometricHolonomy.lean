import OAI.CategoryTheory.DG.BarGluing.GluedHom
import OAI.Geometry.ExoticSphere.Holonomy.ComparingEvaluations
import OAI.Geometry.ExoticSphere.Holonomy.DiskGeneration
import OAI.Geometry.ExoticSphere.Holonomy.DiskReader
import OAI.Geometry.ExoticSphere.Holonomy.DiskRepresentatives
import OAI.Geometry.ExoticSphere.Holonomy.GeometricEvaluation
import OAI.Geometry.ExoticSphere.Holonomy.MovingConfigurations
import OAI.Geometry.ExoticSphere.Holonomy.SeamExcision
import OAI.Geometry.ExoticSphere.Holonomy.TransverseBaseChange
import OAI.Geometry.ExoticSphere.Holonomy.TransverseExtension
import OAI.Geometry.ExoticSphere.Jet.DiskAugmentation

/-!
Disk generation and seam excision extend the geometric comparison and produce compatible ordinary
holonomy readers.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Functor OAI.CategoryTheory.DG.DGCat

open Skein.SpatialAlgebra Skein.EnhancedSewing AnnularWords SurfaceContexts

variable {S : PhasePair} {R : S.Reflection} (P : DiskModels R) (h : PhaseMode)
variable {A : Atlas}

lemma forgetDiskLabels_day (s : A.Decomposable) :
    GeneratedOnDisks (restrictToAtlas s.withDisk (diskGeneratedDiagram P h)) := by
  rintro y ⟨t, f, hf⟩
  obtain ⟨p, q, hp, hq, e⟩ := SurfaceContexts.by_day s.withDisk
    (x := (morningAtlasContexts A A.base).obj (diskWordContext h t)) (y := y)
    (f := f) hf (fun _ => diskReflection)
  refine ⟨diskWordContext h t, q, hq, ⟨t, p, hp⟩, ?_⟩
  cases e
  rfl

lemma realizationMap_coils (w : Word h) :
    ∃ a, (realizationMap P h disk_decomposable).obj a = (P.diskModels h).words.obj w := by
  change ∃ a, extractWire disk_decomposable (labelPlacement (letter P h) a) = _
  by_cases e : w.n = 0
  · rw [WordRealization.obj, ite_eq_left e]
    let f : diskTuple h (.nil h) ⟶ singleContext disk_decomposable :=
      ⟨𝟙 _, fun _ => DisjointFamily.nil .., by intro _ _ i; exact Fin.elim0 i⟩
    refine ⟨⟨_, f, fun i => Fin.elim0 i⟩, ?_⟩
    have l : tupleLabels (letter P h) (.nil h) = emptySection _ h :=
      funext fun i => Fin.elim0 i
    change extractWire _ (pushLabels f (tupleLabels _ _)) = _
    rw [l, pushLabels_emptySection]; rfl
  · refine ⟨.root (.one ⟨w, e⟩), ?_⟩
    rw [labelPlacement_root]
    rfl

lemma realizationMap_disk_morita : MoritaEquivalence (realizationMap P h disk_decomposable) := by
  refine ⟨realizationMap_ff P h disk_decomposable, ?_⟩
  intro M hy
  apply (P.diskModels h).generates M
  intro w
  obtain ⟨a, e⟩ := realizationMap_coils P h w
  rw [← e]
  exact hy _

lemma forgetDiskLabels_disk_morita :
    MoritaEquivalence ((forgetDiskLabels P h).app (singleContext disk_decomposable)) := by
  exact (WeakEq.left (WeakEq.iso (cylinderDiagram.evaluate S h disk_decomposable))).mp
    (realizationMap_disk_morita P h)

lemma forgetDiskLabels_diskAtlas_morita :
    WeakEq ((atlasRestriction diskAtlas_decomposable).map (forgetDiskLabels P h)) := by
  apply AtlasContexts.test_spheres
  · exact fun j p => DKEquivalence.morita (y_here P h diskAtlas_decomposable j p)
  · exact fun j p => DKEquivalence.morita (cylinderDiagram.restrictToAtlas_here S h diskAtlas_decomposable j p)
  · exact fun _ _ _ _ _ c => DKEquivalence.morita (y_segal P h
        ((atlasInclusion diskAtlas_decomposable).cuts c))
  · exact fun _ _ _ _ _ c => DKEquivalence.morita (cylinderDiagram.segal S h
        ((atlasInclusion diskAtlas_decomposable).cuts c))
  · rintro ⟨⟩
    exact forgetDiskLabels_disk_morita P h

attribute [local instance] DGCat.relativeDK

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [AdmitsExtension DGCat]

theorem y_extendedFromDisk (s : A.Decomposable)
    (v : DiskMoritaCriterion A (activeCylinderFunctor A h ⋙ (labelledDiagram
            (S.globalDiagram h)).activeCat)) :
    ExtendedFromDisk A (restrictToAtlas s.withDisk (diskGeneratedDiagram P h)).activeCat := by
  have v' : DiskMoritaCriterion A (restrictToAtlas s.withDisk (cylinderDiagram S h)).activeCat := v
  exact v'.extendedFromDisk ((atlasRestriction s.withDisk).map (forgetDiskLabels P h))
    (fun _ => forgetDiskLabels_ff P h _)
    (y_here P h s.withDisk)
    ((y_segal P h).pull _)
    (cylinderDiagram.restrictToAtlas_here S h s.withDisk)
    (forgetDiskLabels_diskAtlas_morita P h)
    (forgetDiskLabels_day P h s)

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG OAI.CategoryTheory.GroupoidCoefficients Skein.SpatialAlgebra
  PlacementComparison Skein.EnhancedSewing OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.DG.Truncation.ZeroCohomologyDiagram Jet.MarkedComparison
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

lemma impression_square {J : Type} [SmallCategory J] [HasProjections J]
    {X Y T U : SplitDiagram J DGCat}
    (h : Truncation.LowerSupported X) {c : Truncation.zeroCohomologyDiagram.obj X ⟶ T}
      (e : WeakEq c)
    (k : Truncation.LowerSupported Y) {d : Truncation.zeroCohomologyDiagram.obj Y ⟶ U}
      (z : WeakEq d)
    {f : X ⟶ Y} {g : T ⟶ U} (s : c ≫ g = Truncation.zeroCohomologyDiagram.map f ≫ d) :
    comparisonArrow h e ≫ ho f = ho g ≫ comparisonArrow k z := by
  have := e.isIso
  rw [← cancel_epi (ho c), comparisonArrow_spec_assoc, comparison_natural f h k]
  rw [← assoc (ho c), ← ho_comp, s, ho_comp, assoc, comparisonArrow_spec]

namespace DiskModelComparison
variable {h : PhaseMode} {X : Holonomy.MarkedDiagram (diskWordContext h)}
  (S : DiskModelComparison X)

lemma negative : ho S.markedMap ≫ S.liftAlongPaths = markedComparison S.lowerSupported :=
  S.we.isoHo.hom_inv_id_assoc _

lemma we_labeling : WeakEq (S.labeling.zeroComparison S.segal) := S.we

lemma forgetLabels_lift :
    Holonomy.forgetLabels S.liftAlongPaths = comparisonArrow S.lowerSupported S.we_labeling := by
  have e := congrArg Holonomy.forgetLabels S.negative
  rw [forgetLabels_comp] at e
  unfold Holonomy.forgetLabels at e
  rw [Homotopical.map_ho, forget_markedComparison] at e
  have := S.we_labeling.isIso
  rwa [← cancel_epi (ho (S.labeling.zeroComparison S.segal)), comparisonArrow_spec]

end DiskModelComparison

namespace HolonomyComparison
variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [IntegratesModels] [FrameCollapseInvariant]
variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}

def erasureMap (J : DiskModelDisplay P) (h) :
    DerivedHom (frameSlots diskAtlas h) (restrictToAtlas diskAtlas_decomposable
        (diskGeneratedDiagram P h)) :=
  comparisonArrow (diskModelComparison J h).lowerSupported (diskModelComparison J h).we_labeling

lemma erasureMap_square (J : DiskModelDisplay P) :
    erasureMap J .lifted ≫ ho ((atlasRestriction diskAtlas_decomposable).map (eraseLabels P)) =
      ho (forgetPhaseSlots diskAtlas .lifted) ≫ erasureMap J .bare :=
  impression_square _ (diskModelComparison J .lifted).we_labeling _
    (diskModelComparison J .bare).we_labeling (labeling_forgetPhaseSlots J)

lemma forgetLabels_frameMap (J : DiskModelDisplay P) (h) :
    Holonomy.forgetLabels (frameMap J h) = (frameCospan diskAtlas_decomposable h).send ≫
      erasureMap J h := by
  rw [frameMap, DiskModelComparison.comparisonMap, forgetLabels_comp,
      DiskModelComparison.forgetLabels_lift]
  exact congrArg (fun t => t ≫ erasureMap J h) (diskCospan_send h)

lemma frameMap_dim (J : DiskModelDisplay P) :
    Holonomy.forgetLabels (frameMap J .lifted) ≫ ho ((atlasRestriction diskAtlas_decomposable).map
        (eraseLabels P)) =
      ho (forgetPhase diskAtlas_decomposable .lifted) ≫ Holonomy.forgetLabels (frameMap J .bare) := by
  rw [forgetLabels_frameMap, forgetLabels_frameMap, assoc, erasureMap_square, ← assoc,
      ← frameCospan_forgetPhaseSlots, assoc]

set_option genInjectivity false

structure RealizationData (J : DiskModelDisplay P) where
  extends_both : ExtendsBoth P
  realization (h : PhaseMode) : SurfaceRealization (markedCylinderDiagram P h) (P.diskModels h) (Excision.Monodromy.liftFamily R h)
  toSurface_eq (h : PhaseMode) {F : ProductChart} (s : F.Decomposable) :
    (realization h).toCylinder s = MarkedDG.strict (realizationMap P h s)
  comparison (h : PhaseMode) : MarkedComparison (standardDiskLabels h).band (markedCylinderDiagram P h)
  disk_agreement (h : PhaseMode) : (comparison h).diskMap = frameMap J h

namespace RealizationData

variable {J : DiskModelDisplay P} (c : RealizationData J) {A : Atlas} (s : A.Decomposable)
  (k : A.Key)

def unmarkedMap (c : RealizationData J) (s : A.Decomposable) (k : A.Key) (h : PhaseMode) :
    DerivedHom (framePaths s.withDisk h) (restrictToAtlas s.withDisk (diskGeneratedDiagram P h)) :=
  Holonomy.forgetLabels ((c.comparison h).atlasMap s k)

lemma heightDecomposition_join (h : PhaseMode) :
    (restrictToAtlasIncludeDisk s k (SurfaceContexts.framePaths h)).Commutes
      (restrictToAtlasIncludeDisk s k (diskGeneratedDiagram P h))
      (Holonomy.forgetLabels (frameMap J h)) (c.unmarkedMap s k h) := by
  rw [← c.disk_agreement, ← (c.comparison h).includeDisk s k]
  exact join_byIncludeDisk ..

theorem heightDecomposition_dim [AdmitsExtension DGCat] :
    c.unmarkedMap s k .lifted ≫ ho ((atlasRestriction s.withDisk).map (eraseLabels P)) =
      ho (forgetPhase s.withDisk .lifted) ≫ c.unmarkedMap s k .bare := by
  refine ((c.heightDecomposition_join s k .lifted).comp (restrictToAtlasIncludeDisk_join s k
        (eraseLabels P))).same
    ?_ (IntegratesModels.wide_framePaths s _) (c.extends_both s _)
  rw [frameMap_dim]
  exact (restrictToAtlasIncludeDisk_join s k (SurfaceContexts.forgetPhase .lifted)).comp
    (c.heightDecomposition_join s k .bare)

end RealizationData

end HolonomyComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.EnhancedSewing MarkedDiagram Skein.SpatialAlgebra
  PlacementComparison AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

section
variable {J : Type} [SmallCategory J] [HasProjections J] [HasInitialNullary J]

def evaluationAt (x : J) : Evaluation (SplitDiagram J DGCat) where
  evaluate := {
    obj X := (X.obj x).marked
    map f := MarkedDG.strict (f.app x)
    map_id _ := rfl
    map_comp _ _ := MarkedDG.strict_comp ..
  }
  ff w := ((MarkedDG.dk_strict _).mpr (w x)).qff

def vacuumSection (x : J) : (evaluationAt x).Spot where
  atObj X := (X.pointing.point x).obj ()
  witness _ := 1
  relates {X Y} a := ArrowUnit.representsIso_one.mpr
    (congrArg (fun f => f.obj ()) (X.pointing.compat Y.pointing a x))
  witness_id _ := rfl
  witness_comp _ _ := by rw [map_one,one_mul]

abbrev MapsVacuum (x : J) {X Y : SplitDiagram J DGCat} (a : DerivedHom X Y) :=
  (evaluationAt x).RepresentsImage (vacuumSection x) (vacuumSection x) a

lemma mapsVacuum_forgetLabels (x : J) {I : Type} {r : I → J}
    {X Y : MarkedDiagram r} (a : DerivedHom X Y) {m n} :
    MapsVacuum x (Holonomy.forgetLabels a) m n ↔
      (watch r x).RepresentsImage (vacant r x) (vacant r x) a m n :=
  (evaluationAt x).representsImage_pull (vacuumSection x) (vacuumSection x) (derives_forget r) a

variable {X Y X' Y' : SplitDiagram J DGCat}

lemma mapsVacuum_ho (x : J) (f : X ⟶ Y)
    {m : (evaluationAt x).morphismClasses X}
    (e : ArrowMonoid.Represents ((evaluationAt x).label (vacuumSection x) X)
        ((evaluationAt x).label (vacuumSection x) X) m) :
    MapsVacuum x (ho f) m ((MarkedDG.strict (f.app x)).monoidMap m) :=
  (evaluationAt x).representsImage_ho _ _ e ((one_mul _).trans (mul_one _).symm)

lemma mapsVacuum_square (x : J) (a : DerivedHom X Y) (b : DerivedHom X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (s : a ≫ ho g = ho f ≫ b)
    {m n} (e : MapsVacuum x a m n) :
    MapsVacuum x b ((MarkedDG.strict (f.app x)).monoidMap m)
      ((MarkedDG.strict (g.app x)).monoidMap n) := by
  have d := mapsVacuum_ho x f e.left
  have k := e.comp (mapsVacuum_ho x g e.right)
  rw [s] at k
  obtain ⟨_, t⟩ := (evaluationAt x).representsImage_of_read _ _ b d.right
  exact (d.comp t).unique k ▸ t

def mapClass {A B : DGCat} (f : A ⟶ B) (m : ArrowMonoid A.marked.dg) : ArrowMonoid B.marked.dg :=
  (MarkedDG.strict f).monoidMap m

lemma mapsVacuum_square_app (x : J) (a : DerivedHom X Y) (b : DerivedHom X' Y')
    (f : X ⟶ X') (g : Y ⟶ Y') (s : a ≫ ho g = ho f ≫ b)
    {m n} (e : MapsVacuum x a m n) {ff} (ef : f.app x = ff)
    {m'} (em : mapClass ff m = m') :
    MapsVacuum x b m' (mapClass (g.app x) n) := by
  subst ff m'
  exact mapsVacuum_square x a b f g s e

end

lemma arr_tag {A B : DGCat} (f : A ⟶ B)
    {x : A.Obj} (u : A.bundled.cohomology x x) :
    (MarkedDG.strict f).monoidMap (ArrowMonoid.tag u) =
      ArrowMonoid.tag ((DGCat.quasiFunctor f).mapCohomology u) :=
  (MarkedDG.strict f).monoidMap_tag u

lemma erased_tag (h : PhaseMode) {X : PresentedGroupoid} (x : LabelledWord h X.V)
    (y : LabelledWord .bare X.V)
    (e : (MatrixEvaluation.erase h X).obj x = y)
    (l : CategoryTheory.GroupoidCoefficients.Holonomy X.V) (u : Homology h x x) :
    ∃ v : Homology .bare y y,
      mapClass (MatrixEvaluation.erase h X) (ArrowMonoid.tag u) = ArrowMonoid.tag v ∧
      HEq (MatrixEvaluation.evalClass .bare l v) (MatrixEvaluation.evalClass h l u) := by
  subst y
  exact ⟨_, arr_tag (MatrixEvaluation.erase h X) (x := x) u,
      heq_of_eq (evalClass_erase h l (x := x) (y := x) u)⟩

namespace HolonomyComparison.RealizationData
variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [IntegratesModels] [FrameCollapseInvariant]
variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}
  {J : DiskModelDisplay P} (c : RealizationData J)
  {A : Atlas} (s : A.Decomposable) (k : A.Key) (i : A.withDisk.Label)
  {F : ProductChart}

abbrev evaluatesVacuum (h : PhaseMode) (t : F.Decomposable) :=
  EvaluatesClass (c.comparison h) (c.realization h) t (.vac _ _) (.vac _ _)

lemma evaluatesVacuum_iff (h : PhaseMode) (v u) :
    c.evaluatesVacuum h (s.withDisk i) v u ↔
    ∃ n, MapsVacuum (AtlasContexts.singleContext A.withDisk i) (c.unmarkedMap s k h)
      (ArrowMonoid.tag v) n ∧
      (MarkedDG.strict (realizationMap P h (s.withDisk i))).monoidMap n = ArrowMonoid.tag u := by
  refine (evaluatesClass_atlasAgreement (c.comparison h) (c.realization h) s k i (g := .empty ..)
      (t := .empty ..)
    (x := .vac ..) (y := .vac ..) rfl rfl v u).trans ?_
  have z := (c.comparison h).atlasMap_vacuum s k i
  unfold AtlasAgreement unmarkedMap
  simp only [c.toSurface_eq, mapsVacuum_forgetLabels]
  exact ⟨fun ⟨n, a, b⟩ => ⟨n, a.transport_endpoints z z, b⟩, fun ⟨n, a, b⟩ => ⟨n,
        a.transport_endpoints z.symm z.symm, b⟩⟩

variable [AdmitsExtension DGCat]

abbrev eraseVacuumEnd
    (u : (R.diskAction.emptyBoundaryCategory .lifted F.cylinder).cohomHom emptyTangle emptyTangle) :
    (R.diskAction.emptyBoundaryCategory .bare F.cylinder).cohomHom emptyTangle emptyTangle :=
  (R.forgetfulTransport.erase (nil .lifted F.cylinder)).mapCohomology (x := emptyTangle)
    (y := emptyTangle) u

omit [AdmitsExtension DGCat] [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat]
  [Saturated DGCat] [IntegratesModels] [FrameCollapseInvariant] in
lemma forgetPhase_app :
    (forgetPhase s.withDisk .lifted).app (AtlasContexts.singleContext A.withDisk i) =
      MatrixEvaluation.erase .lifted (SurfaceContexts.pathFiber (s.withDisk i)) := rfl

omit [AdmitsExtension DGCat] [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat]
  [Saturated DGCat] [IntegratesModels] [FrameCollapseInvariant] in
lemma monoidMap_eraseVacuumEnd (P : DiskModels R) (t : F.Decomposable)
    (u : (R.diskAction.emptyBoundaryCategory .lifted F.cylinder).cohomHom emptyTangle emptyTangle)
      {n}
    (q : (MarkedDG.strict (realizationMap P .lifted t)).monoidMap n = ArrowMonoid.tag u) :
    (MarkedDG.strict (realizationMap P .bare t)).monoidMap
        (mapClass ((eraseLabels P).app (SurfaceContexts.singleContext t)) n) =
      ArrowMonoid.tag (eraseVacuumEnd (F := F) (R := R) u) := by
  unfold mapClass
  erw [← MarkedDG.comp_monoidMap, ← MarkedDG.strict_comp, eraseLabels_realizationMap,
    MarkedDG.strict_comp, MarkedDG.comp_monoidMap, q, MarkedDG.Hom.monoidMap_tag]
  rfl

omit [AdmitsExtension DGCat] [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat]
  [Saturated DGCat] [IntegratesModels] [FrameCollapseInvariant] in
lemma exists_unphased_script (P : DiskModels R) (t : F.Decomposable)
    (v : StrandClasses t (.vac (P.diskModels .lifted) _) (.vac _ _)) (l) :
    ∃ w : StrandClasses t (.vac (P.diskModels .bare) _) (.vac _ _),
      mapClass (MatrixEvaluation.erase .lifted (SurfaceContexts.pathFiber t)) (ArrowMonoid.tag v) =
        ArrowMonoid.tag w ∧
      MatrixEvaluation.evalClass .bare l w = MatrixEvaluation.evalClass .lifted l v := by
  obtain ⟨w, f, g⟩ := erased_tag .lifted (X := SurfaceContexts.pathFiber t)
    (liftedLabel t (.vac (P.diskModels .lifted) _))
    (liftedLabel t (.vac (P.diskModels .bare) _)) rfl l v
  exact ⟨w, f, eq_of_heq g⟩

include k in
lemma evaluatesVacuum_forget {v u}
    (e : c.evaluatesVacuum .lifted (s.withDisk i) v u) (l) :
    ∃ w, c.evaluatesVacuum .bare (s.withDisk i) w
      (eraseVacuumEnd (F := A.withDisk.productChart i) (R := R) u) ∧
      MatrixEvaluation.evalClass .bare l w = MatrixEvaluation.evalClass .lifted l v := by
  obtain ⟨n, p, q⟩ := (c.evaluatesVacuum_iff s k i .lifted ..).mp e
  obtain ⟨w, f, g⟩ := exists_unphased_script P (s.withDisk i) v l
  refine ⟨w, (c.evaluatesVacuum_iff s k i .bare ..).mpr ?_, g⟩
  have b :=
    mapsVacuum_square_app _ _ _ _ _ (c.heightDecomposition_dim s k) p (forgetPhase_app s i)
      (m' := ArrowMonoid.tag w) f
  exact ⟨_, b, monoidMap_eraseVacuumEnd P (s.withDisk i) u q⟩

theorem dim (r : ∀ h, HolonomyReader (P.diskModels h))
    (hr : ∀ h, ReadsComparison (c.comparison h) (c.realization h) (r h))
    (t : F.Decomposable) (ρ : LocalSystem F.surface.X)
    (u : (R.diskAction.emptyBoundaryCategory .lifted F.cylinder).cohomHom emptyTangle emptyTangle)
      (hu : Morita.Homogeneous 0 u) :
    (r .bare).read ρ (.vac _ F) (.vac _ F) (eraseVacuumEnd (F := F) (R := R) u) =
      (r .lifted).read ρ (.vac _ F) (.vac _ F) u := by
  obtain ⟨v, p⟩ :=
    evaluatesClass_onto (c.comparison .lifted) (c.realization .lifted) t (.vac ..) (.vac ..) u hu
  obtain ⟨w, b, g⟩ :=
    c.evaluatesVacuum_forget (A := singletonAtlas F) (fun _ => t) (singletonAtlas F).base ((singletonAtlas F).send ()) p (pathRepresentation t ρ)
  erw [ReadsComparison.comparisonWitness _ _ (hr _) t ρ _ _ _ _ b,
      ReadsComparison.comparisonWitness _ _ (hr _) t ρ _ _ _ _ p]
  exact g

end HolonomyComparison.RealizationData

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.EnhancedSewing MarkedDiagram Skein.SpatialAlgebra
  PlacementComparison AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.GroupoidCoefficients.MatrixEvaluation
  DiskComparison
attribute [local instance] DGCat.relativeDK
attribute [local irreducible] tensor Cochain.coh
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 40000

variable {h : PhaseMode}

def activeDisk (g : PlacedDisks h disk) : ActivePresentation (diskWordContext h) diskMarking.one :=
  ⟨_, _, g.active_diskPlacement⟩

abbrev diskLabels (g : PlacedDisks h disk) : PlacedLabels h DiskComparison.diskContext :=
  (PlacedLabels.root g.words).push (g.active disk_decomposable)

lemma diskLabels_extensionAdjunction (g : PlacedDisks h disk) (i : g.words.Pos) :
    DiskComparison.diskEmbedding (diskLabels g) i = (g.directEmbedding i).toFiberEmbedding := by
  have e : (diskLabels g).f = g.place disk_decomposable := id_comp _
  unfold DiskComparison.diskEmbedding
  simp only [e]
  rfl

lemma direct_diskLabels (g : PlacedDisks h disk) : Direct (diskLabels g) :=
  funext fun i => (diskEmbedding_flip _ _).symm.trans
    ((congrArg _ (diskLabels_extensionAdjunction g i)).trans (g.directEmbedding i).direct)

variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}

abbrev wordPattern (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk)
    (e : g.nodes = x.nodes) :
    (diskLabels g).s.Full x.word :=
  (fold g x e).toWordPattern

abbrev wordCenters (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk)
    (e : g.nodes = x.nodes) : Fin x.word.n → disk.surface.X :=
  locus (P.readers h).points (diskLabels g) (Holonomy.wordPattern g x e).toOrderedBlocks

lemma wordCenters_pin (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk)
    (e : g.nodes = x.nodes) (i j) :
    wordCenters g x e ((fold g x e).index i j) =
      (g.directEmbedding i).base ((P.readers h).points (g.words.w i) j) := by
  refine (locus_pin (P.readers h).points (diskLabels g) (Holonomy.wordPattern g x e).toOrderedBlocks
      i j).trans ?_
  rw [diskLabels_extensionAdjunction]
  rfl

lemma castCol_heq {u v x y : Word h} (e : u = x) (f : v = y)
    (a : RepHom u v) (b : RepHom x y)
    (p : ∀ j i, b (Word.castCol f j) (Word.castCol e i) = a j i) :
    HEq b a := by
  subst x y
  exact heq_of_eq (Matrix.ext p)

abbrev diskComparisonMap (P : DiskModels R) (h : PhaseMode) := (diskComparison P).realize h

lemma wordCenters_pearl (J : DiskModelDisplay P)
    (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk) (e : g.nodes = x.nodes) :
    RealizesWord disk x.word (wordCenters g x e) ((diskComparisonMap P h).obj (diskLabels g)) :=
  J.realizesWord (direct_diskLabels g) (Holonomy.wordPattern g x e)

lemma read_diskLabels (J : DiskModelDisplay P)
    (g t : PlacedDisks h disk) (x y : Configuration (P.diskModels h) disk)
    (a : g.nodes = x.nodes) (b : t.nodes = y.nodes)
    (u : ((diskComparison P).diskCategory h).cohomology (diskLabels g) (diskLabels t)) :
    HEq
      ((P.readers h).matrix (wordCenters_pearl J g x a) (wordCenters_pearl J t y b)
        ((diskComparisonMap P h).map (i := diskLabels g) (j := diskLabels t) u))
      ((J.labelRule h).read (x := diskMarking.one) (s := diskLabels g) (t := diskLabels t) u) :=
  castCol_heq (J.labelRule_word (direct_diskLabels g) (Holonomy.wordPattern g x a))
    (J.labelRule_word (direct_diskLabels t) (Holonomy.wordPattern t y b)) _ _
    (J.agreesWithReader (direct_diskLabels g) (direct_diskLabels t) (Holonomy.wordPattern g x a)
        (Holonomy.wordPattern t y b) u)

lemma evaluation_heq {X : PresentedGroupoid} (l : CategoryTheory.GroupoidCoefficients.Holonomy X.V)
    {x y x' y' : LabelledWord h X.V}
    (a : x = x') (b : y = y') (u : Homology h x y) (v : Homology h x' y')
    (e : ArrowMonoid.tag u = ArrowMonoid.tag v) :
    HEq (MatrixEvaluation.evalClass h l u) (MatrixEvaluation.evalClass h l v) := by
  subst x' y'
  cases ArrowMonoid.tag_inj e
  rfl

lemma zoom_eq {T : PhasedCategories} (D : StrandRepresentation disk T h)
    {u v : Word h} {p : Fin u.n → disk.surface.X} {q : Fin v.n → disk.surface.X}
    {x y x' y' : PhasedTangle (nil h disk.cylinder)}
    (a : x = x') (b : y = y')
    (A : RealizesWord disk u p x) (B : RealizesWord disk v q y)
    (A' : RealizesWord disk u p x') (B' : RealizesWord disk v q y')
    (f : (T.emptyBoundaryCategory h disk.cylinder).cohomHom x y)
      (g : (T.emptyBoundaryCategory h disk.cylinder).cohomHom x' y')
    (e : ArrowMonoid.tag f = ArrowMonoid.tag g) :
    D.matrix A B f = D.matrix A' B' g := by
  subst x' y'
  rw [ArrowMonoid.tag_inj e]

namespace HolonomyComparison

abbrev diskPaths (g : PlacedDisks h disk) :
    LabelledWord h (SurfaceContexts.pathFiber disk_decomposable).V :=
  DiskModelComparison.pathMark (activeDisk g)

lemma diskPaths_sign (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk)
    (a : g.nodes = x.nodes) :
    diskPaths g = liftedLabel disk_decomposable x :=
  (standardDiskLabels h).imageMark_eq_liftedLabel disk_decomposable a

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [IntegratesModels] [FrameCollapseInvariant]

lemma activeDisk_afterimage (J : DiskModelDisplay P)
    (g t : PlacedDisks h disk)
    (v : Homology (X := SurfaceContexts.pathFiber disk_decomposable) h (diskPaths g)
        (diskPaths t)) :
    HEq (MatrixEvaluation.evalClass h (Holonomy.null _) v)
      ((J.labelRule h).read (x := diskMarking.one) (s := diskLabels g) (t := diskLabels t)
        ((activeDisk g).markedMap (activeDisk t) (frameMap J h) v)) :=
  (diskModelComparison J h).view_labeling (activeDisk g) (activeDisk t) v

namespace RealizationData
variable {J : DiskModelDisplay P} (c : RealizationData J)

include c in
lemma source_eq_marking (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk)
    (a : g.nodes = x.nodes) :
    (diskComparisonMap P h).obj (diskLabels g) = x.boundaryLabel :=
  (congrArg (fun k => k.obj (diskLabels g)) (c.toSurface_eq h disk_decomposable).symm).trans
    ((c.realization h).imageMark_eq_boundaryLabel disk_decomposable a)

include c in
lemma realizes_wordCenters (g : PlacedDisks h disk) (x : Configuration (P.diskModels h) disk)
    (a : g.nodes = x.nodes) :
    RealizesWord disk x.word (wordCenters g x a) x.boundaryLabel :=
  c.source_eq_marking g x a ▸ wordCenters_pearl J g x a

variable (g t : PlacedDisks h disk) (x y : Configuration (P.diskModels h) disk)

lemma waltz_peek {v u} (e : DiskAgreement (c.comparison h) (c.realization h) g t x y v u) :
    ∃ a : Homology (X := SurfaceContexts.pathFiber disk_decomposable) h (diskPaths g) (diskPaths t),
      ArrowMonoid.tag a = ArrowMonoid.tag v ∧
      ArrowMonoid.tag ((diskComparisonMap P h).map (i := diskLabels g) (j := diskLabels t)
        ((activeDisk g).markedMap (activeDisk t) (frameMap J h) a)) =
        ArrowMonoid.tag u := by
  obtain ⟨_, p, q⟩ := e
  rw [c.disk_agreement] at p
  rw [c.toSurface_eq] at q
  obtain ⟨a, k, rfl⟩ := p
  exact ⟨a, k, ((diskComparisonMap P h).monoidMap_tag
    (i := diskLabels g) (j := diskLabels t) ((activeDisk g).markedMap (activeDisk t) (frameMap J h) a)).symm.trans q⟩

lemma waltz_evaluation (a : g.nodes = x.nodes) (b : t.nodes = y.nodes)
    {v u} (e : DiskAgreement (c.comparison h) (c.realization h) g t x y v u) :
    (P.readers h).matrix (c.realizes_wordCenters g x a) (c.realizes_wordCenters t y b) u =
      MatrixEvaluation.evalClass h (Holonomy.null _) v := by
  obtain ⟨w, p, q⟩ := c.waltz_peek g t x y e
  refine (zoom_eq (P.readers h).toStrandRepresentation
    (c.source_eq_marking g x a) (c.source_eq_marking t y b)
    (wordCenters_pearl J g x a) (wordCenters_pearl J t y b)
    _ _ _ u q).symm.trans ?_
  exact eq_of_heq <| (read_diskLabels J g t x y a b _).trans <|
    (activeDisk_afterimage J g t w).symm.trans
      (evaluation_heq (Holonomy.null _) (diskPaths_sign g x a) (diskPaths_sign t y b) w v p)

end RealizationData
end HolonomyComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.SpatialAlgebra PlacementComparison Skein.EnhancedSewing
  OAI.RepresentationTheory.Graded Jet.MarkedComparison
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}

namespace HolonomyComparison

lemma restrictedLabels_includeDirect (J : DiskModelDisplay P) :
    restrictedLabels J = unreflectedDiskComparison J.frame :=
  restrictedLabels_eq _ _ (unreflectedDiskComparison_app _)

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [IntegratesModels] [FrameCollapseInvariant]

lemma erasureMap_reflectionFunctor (J : DiskModelDisplay P) (e : SegalComparison J.frame) :
    restrictedDiskComparison J.frame e ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable
        (diskGeneratedDiagram P .lifted)) =
      erasureMap J .lifted :=
  comparisonArrow_next _ (unreflectedDiskComparison_weakEquivalence J.frame e)
    (diskModelComparison J .lifted).lowerSupported (diskModelComparison J .lifted).we_labeling
    (restrictedLabels_includeDirect J)

lemma agreesOnDisk_reflectionFunctor (J : DiskModelDisplay P) {γ : CompatibleDiskReaders P}
    (σ : ReaderComparison P γ)
    (b : (σ.markedComparison .lifted).diskMap = frameMap J .lifted) (e : SegalComparison J.frame) :
    AgreesOnDisk σ (restrictedDiskComparison J.frame e) := by
  rw [AgreesOnDisk, b, forgetLabels_frameMap, erasureMap_reflectionFunctor]

set_option genInjectivity false

structure ComparisonData (J : DiskModelDisplay P) where
  compatibleReaders : CompatibleDiskReaders P
  readerComparison : ReaderComparison P compatibleReaders
  agreesOnDisk : ∀ e, AgreesOnDisk readerComparison (restrictedDiskComparison J.frame e)

variable [AdmitsExtension DGCat]

def RealizationData.toComparisonData {J : DiskModelDisplay P} (c : RealizationData J)
    (r : ∀ h, HolonomyReader (P.diskModels h))
    (hr : ∀ h, ReadsComparison (c.comparison h) (c.realization h) (r h))
    (ma : ∀ h, (r h).Matched)
    (swap : ∀ h, SymmetricOnDisks (r h))
    (step : ∀ h, MotionCompatible (r h) (Excision.Monodromy.liftFamily R h)) :
    ComparisonData J := by
  let γ : CompatibleDiskReaders P := ⟨r, ma, swap, step, c.dim r hr⟩
  let σ : ReaderComparison P γ := ⟨c.extends_both, c.comparison, c.realization, c.toSurface_eq, hr⟩
  exact ⟨γ, σ, agreesOnDisk_reflectionFunctor J σ (c.disk_agreement _)⟩

end HolonomyComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.SpatialAlgebra PlacementComparison
  AnnularWords
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000

variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R}

namespace HolonomyComparison

lemma pts_wordCenters {h : PhaseMode} (g : PlacedDisks h disk)
    (x : Configuration (P.diskModels h) disk)
    (e : g.nodes = x.nodes) :
    pts (P.readers h) g x e = wordCenters g x e := by
  funext k
  obtain ⟨i, j, rfl⟩ := (fold g x e).covers k
  rw [pts_pin, wordCenters_pin]

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [IntegratesModels] [FrameCollapseInvariant]

lemma RealizationData.diskFormula {J : DiskModelDisplay P} (c : RealizationData J) (h : PhaseMode) :
    DiskFormula (c.comparison h) (c.realization h) (P.readers h) := by
  intro g t x y a b v u e
  refine Eq.trans ?_ (c.waltz_evaluation g t x y a b e)
  exact same_zoom (P.readers h) (pts_wordCenters g x a) (pts_wordCenters t y b) u

variable [AdmitsExtension DGCat]

def RealizationData.comparisonData {J : DiskModelDisplay P} (c : RealizationData J) :
    ComparisonData J :=
  c.toComparisonData (fun h => reader (c.comparison h) (c.realization h)
      (c.diskFormula h).wordFormula)
    (fun _ => reader_readsComparison ..)
    (fun h => (c.diskFormula h).matched _)
    (fun h => (c.diskFormula h).swap _)
    (fun _ => reader_step ..)

def comparisonData (J : DiskModelDisplay P)
    (w : ExtendsBoth P)
    (d : ∀ h, SurfaceRealization (markedCylinderDiagram P h) (P.diskModels h)
        (Excision.Monodromy.liftFamily R h))
    (door : ∀ h {F : ProductChart} (t : F.Decomposable),
      (d h).toCylinder t = MarkedDG.strict (realizationMap P h t)) :
    ComparisonData J :=
  RealizationData.comparisonData ⟨w, d, door, fun h => (exists_comparison_model J w h).choose,
      fun h => (exists_comparison_model J w h).choose_spec⟩

end HolonomyComparison

end Holonomy

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG Skein.SpatialAlgebra OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
attribute [local instance] DGCat.relativeDK
attribute [local instance] extensionHypotheses

local instance : FrameCollapseInvariant where
  invariant h := fun _ _ F _ => (functionSystem_excision (functionSystem_reaches (frameGroupSplitting h))).dk F

variable {S : PhasePair} {R : S.Reflection}

theorem buildExtendsBoth (M : Skein.Collar.EquivariantModel R) (c : S.Covered)
    (r : ∀ h, Skein.SeamGrammar.SatisfiesExcision (M.classDiagram h)) (P : DiskModels R) :
    ExtendsBoth P := by
  intro A s h
  exact y_extendedFromDisk P h s (DiskMoritaCriterion.atlas_comparison s.withDisk M c (r h))

def comparisonData (M : Skein.Collar.EquivariantModel R) (c : S.Covered)
    (r : ∀ h, Skein.SeamGrammar.SatisfiesExcision (M.classDiagram h)) (P : DiskModels R) :
    HolonomyComparison.ComparisonData (comparisonDisplay P) :=
  HolonomyComparison.comparisonData (comparisonDisplay P)
    (buildExtendsBoth M c r P)
    (frontSingletonAtlas P)
    (fun h {_} t => frontSingletonAtlas_toCylinder P h t)

end Holonomy

end

end OAI.Geometry.ExoticSphere
