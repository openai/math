import OAI.Geometry.ExoticSphere.Holonomy.MatrixEvaluation
import OAI.Geometry.ExoticSphere.Holonomy.SignedComparison
import OAI.Geometry.ExoticSphere.Holonomy.StrandComparison

/-!
The disk-generated and Chevalley–Eilenberg diagrams both extend from the disk, allowing comparison
on larger atlases.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Holonomy

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.SpatialAlgebra PlacementComparison
attribute [local instance] DGCat.relativeDK
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
set_option maxHeartbeats 40000

variable {S : PhasePair} {R : S.Reflection} {A : Atlas} {h : PhaseMode}

abbrev standardDiskLabels (h : PhaseMode) : StandardLabels h :=
  ⟨DiskWords.centeredLabels, fun _ => DiskWords.placedWordPattern ..⟩

abbrev ExtendsBoth (P : DiskModels R) :=
  ∀ {A : Atlas} (s : A.Decomposable) (h : PhaseMode), ExtendedFromDisk A
    (restrictToAtlas s.withDisk (diskGeneratedDiagram P h)).activeCat

abbrev CompatibleDiskReaders (P : DiskModels R) :=
  CompatibleReaders P.diskModels (Excision.Monodromy.liftFamily R) R.forgetfulTransport

structure ReaderComparison (P : DiskModels R) (γ : CompatibleDiskReaders P) where
  extends_both : ExtendsBoth P
  markedComparison (h : PhaseMode) : MarkedComparison (standardDiskLabels h).band (markedCylinderDiagram P h)
  surfaceRealization (h : PhaseMode) : SurfaceRealization (markedCylinderDiagram P h) (P.diskModels h) (Excision.Monodromy.liftFamily R h)
  surfaceRealization_toCylinder (h : PhaseMode) {F : ProductChart} (s : F.Decomposable) :
    (surfaceRealization h).toCylinder s = MarkedDG.strict (realizationMap P h s)
  readsComparison (h : PhaseMode) : ReadsComparison (markedComparison h) (surfaceRealization h) (γ.holonomyReader h)

abbrev FrameSlotComparison (P : DiskModels R) :=
  DerivedHom (frameSlots diskAtlas .lifted) ((includeDirect_preservesCuts diskReflections).pullObj
      (reflectedDiagram diskReflections diskAtlas_decomposable (diskGeneratedDiagram P .lifted)))

variable {P : DiskModels R} {γ : CompatibleDiskReaders P}

def AgreesOnDisk (σ : ReaderComparison P γ) (a : FrameSlotComparison P) : Prop :=
  forgetLabels (σ.markedComparison .lifted).diskMap =
    (frameCospan diskAtlas_decomposable .lifted).send ≫ a ≫
      ho (includeDirectLine diskReflections diskAtlas_decomposable (diskGeneratedDiagram P .lifted))

variable {J K : Type} [SmallCategory J] [SmallCategory K] [HasProjections J] [HasProjections K]
  {u : K ⥤ J} {I : Type}

lemma forgetLabels_pull (r : I → K) (s : PreservesCuts u)
    {X Y : MarkedDiagram (u.obj ∘ r)} (d : DerivedHom X Y) :
    forgetLabels ((MarkedDiagram.derives_pull r s).map d) = s.derivedPull (forgetLabels d) :=
  HoAction.same
    ((MarkedDiagram.derives_pull r s).hoAction.trans (MarkedDiagram.derives_forget r).hoAction)
    ((MarkedDiagram.derives_forget _).hoAction.trans s.derivedPull) (by
      intros
      simp only [HoAction.trans_apply, Homotopical.hoAction_apply, Homotopical.map_ho,
          PreservesCuts.derivedPull_ho]
      rfl) d

lemma join_byIncludeDisk (s : A.Decomposable) (k : A.Key) {X Y : Marked h}
    (d : DerivedHom (localWide s k X) (localWide s k Y)) :
    (restrictToAtlasIncludeDisk s k X.base).Commutes (restrictToAtlasIncludeDisk s k Y.base)
      (forgetLabels (byIncludeDisk s k d)) (forgetLabels d) := by
  rw [RestrictionIso.Commutes, restrictToAtlasIncludeDisk_shaft, restrictToAtlasIncludeDisk_shaft]
  change (includeDisk A k).derivedPull (forgetLabels d) ≫ ho (𝟙 _) = ho (𝟙 _) ≫
    forgetLabels (byIncludeDisk s k d)
  rw [ho_id, ho_id, id_comp, comp_id]
  exact (forgetLabels_pull _ (includeDisk A k) d).symm

theorem ReaderComparison.restrictToAtlasIncludeDisk_join (σ : ReaderComparison P γ) (h : PhaseMode)
    (s : A.Decomposable) (k : A.Key) :
    (restrictToAtlasIncludeDisk s k (SurfaceContexts.framePaths h)).Commutes
      (restrictToAtlasIncludeDisk s k (diskGeneratedDiagram P h))
      (forgetLabels (σ.markedComparison h).diskMap) (forgetLabels
          ((σ.markedComparison h).atlasMap s k)) := by
  rw [← (σ.markedComparison h).includeDisk s k]
  exact join_byIncludeDisk s k _

end Holonomy

end

end OAI.Geometry.ExoticSphere

/-! ## Extending the classical comparison -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 40000
open _root_.CategoryTheory Category OAI.CategoryTheory.DG Skein.EnhancedSewing Skein.SpatialAlgebra
  PlacementComparison
attribute [local instance] DGCat.relativeDK

variable {A : Atlas} (s : A.Decomposable) (k : A.Key)

section Ebb
variable {X : SplitDiagram SurfaceContexts DGCat} (n : Reflections A)

lemma equivariant_of_restriction
    (x : DerivedReflection n.withDisk (restrictToAtlas s.withDisk X))
      (y : DerivedReflection diskReflections (restrictToAtlas diskAtlas_decomposable X))
    (e : restrictAction k x = y) :
    ReflectionEquivariant (restrictAction k x) y (restrictToAtlasIncludeDisk s k X).arrow := by
  subst y
  let X' := (includeDisk A k).pullObj (restrictToAtlas s.withDisk X)
  change ReflectionEquivariant (restrictAction k x) (restrictAction k x) (ho (𝟙 X'))
  rw [ReflectionEquivariant, ho_id, HoAction.id, id_comp, comp_id]

lemma restrictedReflection_equivariant (X : SplitDiagram SurfaceContexts DGCat) :
    ReflectionEquivariant (restrictAction k (restrictedAction n.withDisk s.withDisk X))
      (restrictedAction diskReflections diskAtlas_decomposable X)
      (restrictToAtlasIncludeDisk s k X).arrow :=
  equivariant_of_restriction s k n _ _ (restrictedAction_restrictAction n s k X)

lemma restrictedPost_equivariant (p : X ⟶ X) :
    ReflectionEquivariant (restrictAction k (ho (reflectionMapPost n.withDisk s.withDisk p)))
      (ho (reflectionMapPost diskReflections diskAtlas_decomposable p))
      (restrictToAtlasIncludeDisk s k X).arrow :=
  equivariant_of_restriction s k n _ _ (reflectionMapPost_restrictAction n s k p)

lemma restrictedJetReflection_equivariant (key : ReflectionSign) :
    ReflectionEquivariant (restrictAction k (jetReflection n.withDisk s.withDisk key))
      (jetReflection diskReflections diskAtlas_decomposable key)
      (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).arrow :=
  restrictedPost_equivariant s k n (SurfaceContexts.reflectedJets key)

end Ebb

abbrev JetSlotComparison (Z : SplitDiagram SurfaceContexts DGCat) :=
  DerivedHom (jetSlots diskAtlas) ((includeDirect_preservesCuts diskReflections).pullObj
      (reflectedDiagram diskReflections diskAtlas_decomposable Z))

section
variable {Z : SplitDiagram SurfaceContexts DGCat}

def JetSlotComparison.comparisonComposite (w : JetSlotComparison Z) :
    DerivedHom (jetPaths diskAtlas_decomposable) (restrictToAtlas diskAtlas_decomposable Z) :=
  (jetCospan diskAtlas_decomposable).send ≫ w ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable Z)

lemma JetSlotComparison.follows_reflection {key : ReflectionSign} (w : JetSlotComparison Z)
    (h : ReflectionEquivariant (jetSlotsReflectionAction diskReflections key)
        (signedAction (reflectedDiagram diskReflections diskAtlas_decomposable Z)) w) :
    ReflectionEquivariant (jetReflection diskReflections diskAtlas_decomposable key)
      (restrictedAction diskReflections diskAtlas_decomposable Z) w.comparisonComposite :=
  ReflectionEquivariant.comp _ _ _ (jetCospan_equivariant diskReflections diskAtlas_decomposable key)
    (ReflectionEquivariant.comp _ _ _ h (includeDirectLine_reflectionEquivariant diskReflections
          diskAtlas_decomposable Z))

end

variable {S : PhasePair} {R : S.Reflection} {P : DiskModels R} {γ : CompatibleDiskReaders P}

lemma JetSlotComparison.like (w : JetSlotComparison (diskGeneratedDiagram P .lifted))
    {σ : ReaderComparison P γ}
    {a : FrameSlotComparison P} (h : AgreesOnDisk σ a)
    (e : ho (jetSlotMap diskAtlas) ≫ w = a) :
    ho (jetPathMap diskAtlas_decomposable) ≫ w.comparisonComposite = forgetLabels
      (σ.markedComparison .lifted).diskMap := by
  rw [h, JetSlotComparison.comparisonComposite, ← assoc, jetCospan_jetSlotMap, assoc,
      ← assoc (ho (jetSlotMap diskAtlas)), e]

variable [PointwiseConservative DGCat] [ExtendsLeft DGCat] [Finality DGCat] [Saturated DGCat]
  [AdmitsExtension DGCat]

namespace AtlasComparison
variable {X Y : SplitDiagram SurfaceContexts DGCat}
    (u : ∀ {A : Atlas} (s : A.Decomposable), ExtendedFromDisk A
        (restrictToAtlas s.withDisk X).activeCat)
    (v : ∀ {A : Atlas} (s : A.Decomposable), ExtendedFromDisk A
        (restrictToAtlas s.withDisk Y).activeCat)
    (f : DerivedHom (restrictToAtlas diskAtlas_decomposable X) (restrictToAtlas diskAtlas_decomposable Y))

def byDisk : AtlasComparison X Y where
  map {A} s := (restrictToAtlasIncludeDisk s A.base X).liftMap (restrictToAtlasIncludeDisk s A.base Y) (u s) (v s) f
  side {_} s {_} r :=
    restrictToAtlas_side (RestrictionIso.commutes_liftMap ..) (RestrictionIso.commutes_liftMap ..)
      (u (decomposable_pull s r)) (v (decomposable_pull s r)).prism_local

lemma byDisk_join :
    (restrictToAtlasIncludeDisk s k X).Commutes (restrictToAtlasIncludeDisk s k Y) f
      ((byDisk u v f).map s) := by
  cases A.key_eq A.base k
  exact (restrictToAtlasIncludeDisk s A.base X).commutes_liftMap
    (restrictToAtlasIncludeDisk s A.base Y) (u s) (v s) f

end AtlasComparison

variable [IntegratesModels]

def extendJetComparison (σ : ReaderComparison P γ)
    (w : JetSlotComparison (diskGeneratedDiagram P .lifted)) :
    AtlasComparison SurfaceContexts.jetPaths (diskGeneratedDiagram P .lifted) :=
  AtlasComparison.byDisk IntegratesModels.wide_jetPaths (fun s => σ.extends_both s .lifted)
    w.comparisonComposite

lemma forecast_join (σ : ReaderComparison P γ) (w : JetSlotComparison
      (diskGeneratedDiagram P .lifted)) :
    (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes
      (restrictToAtlasIncludeDisk s k (diskGeneratedDiagram P .lifted))
      w.comparisonComposite ((extendJetComparison σ w).map s) :=
  AtlasComparison.byDisk_join s k IntegratesModels.wide_jetPaths (fun u => σ.extends_both u .lifted)
    w.comparisonComposite

lemma forecast_reflectionEquivariant (n : Reflections A) (σ : ReaderComparison P γ)
    (key : ReflectionSign) (w : JetSlotComparison (diskGeneratedDiagram P .lifted))
    (h : ReflectionEquivariant (jetSlotsReflectionAction diskReflections key)
        (signedAction (reflectedDiagram diskReflections diskAtlas_decomposable
            (diskGeneratedDiagram P .lifted))) w) :
    ReflectionEquivariant (jetReflection n.withDisk s.withDisk key)
      (restrictedAction n.withDisk s.withDisk (diskGeneratedDiagram P .lifted))
      ((extendJetComparison σ w).map s) :=
  (forecast_join s A.base σ w).reflectionEquivariant (IntegratesModels.wide_jetPaths s)
    (σ.extends_both s .lifted).prism_local
    (restrictedJetReflection_equivariant s A.base n key)
    (restrictedReflection_equivariant s A.base n _)
    (w.follows_reflection h)

lemma forecast_agree (σ : ReaderComparison P γ) {a : FrameSlotComparison P} (h : AgreesOnDisk σ a)
    (w : JetSlotComparison (diskGeneratedDiagram P .lifted)) (e : ho (jetSlotMap diskAtlas) ≫ w =
        a) :
    ho (jetPathMap s.withDisk) ≫ (extendJetComparison σ w).map s = forgetLabels
      ((σ.markedComparison .lifted).atlasMap s k) := by
  have t := σ.restrictToAtlasIncludeDisk_join .lifted s k
  rw [← w.like h e] at t
  exact ((restrictToAtlasIncludeDisk_join s k SurfaceContexts.jetPathMap).comp
      (forecast_join s k σ w)).same t
    (IntegratesModels.wide_framePaths s .lifted) (σ.extends_both s .lifted)

theorem comparison_on_lifts (σ : ReaderComparison P γ) (key : ReflectionSign)
    (a : FrameSlotComparison P) (h : AgreesOnDisk σ a) :
    ∀ w : JetSlotComparison (diskGeneratedDiagram P .lifted),
      ho (jetSlotMap diskAtlas) ≫ w = a →
      ReflectionEquivariant (jetSlotsReflectionAction diskReflections key)
        (signedAction (reflectedDiagram diskReflections diskAtlas_decomposable
            (diskGeneratedDiagram P .lifted))) w →
      ∃ b : AtlasComparison SurfaceContexts.jetPaths (diskGeneratedDiagram P .lifted),
        (∀ {A : Atlas} (n : Reflections A) (s : A.Decomposable), ReflectionEquivariant
            (jetReflection n.withDisk s.withDisk key)
          (restrictedAction n.withDisk s.withDisk (diskGeneratedDiagram P .lifted)) (b.map s)) ∧
        (∀ {A : Atlas} (s : A.Decomposable) (k : A.Key),
          (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes
            (restrictToAtlasIncludeDisk s k (diskGeneratedDiagram P .lifted))
            ((jetCospan diskAtlas_decomposable).send ≫ w ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable (diskGeneratedDiagram P .lifted))) (b.map s)) ∧
        (∀ {A : Atlas} (s : A.Decomposable) (k : A.Key),
          ho (jetPathMap s.withDisk) ≫ b.map s = forgetLabels ((σ.markedComparison .lifted).atlasMap s k)) :=
  fun w e f =>
    ⟨extendJetComparison σ w, fun n s => forecast_reflectionEquivariant s n σ key w f,
     fun s k => forecast_join s k σ w,
     fun s k => forecast_agree s k σ h w e⟩

end Holonomy

end

end OAI.Geometry.ExoticSphere
