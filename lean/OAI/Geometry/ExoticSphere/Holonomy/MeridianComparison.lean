import OAI.Geometry.ExoticSphere.Holonomy.ExtendingJetMaps
import OAI.Geometry.ExoticSphere.Holonomy.JetRealization
import OAI.Geometry.ExoticSphere.Holonomy.TransverseBaseChange
import OAI.Geometry.ExoticSphere.Holonomy.TransverseExtension

/-!
An equivariant jet comparison on disks supplies the meridian identification used in surface
realization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy.MeridianComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG Skein.EnhancedSewing
  AnnularWords Skein.SpatialAlgebra
attribute [local instance] DGCat.relativeDK
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 40000

open AtlasComparison Jet.MarkedComparison OAI.CategoryTheory.GroupoidCoefficients
  OAI.RepresentationTheory.Graded

variable {S : PhasePair} {R : S.Reflection} {L : JetBounds.CurrentCharacterization}
    {P : DiskModels R}

lemma meets_slot (P : DiskModels R) {F : ProductChart} (s : F.Decomposable) :
    MarkedDG.strict (realizationMap P .lifted s) = ClassicalComparison.restrictedInclusion
      (forgetDiskLabels P .lifted) s :=
  MarkedDG.strict_comp ..

abbrev reflectionData (h : DiskModelDisplay P) :
    reflectedDisk.DiskDiagram (DiskComparison.core P) (reflectedDiagram diskReflections
        diskAtlas_decomposable (diskGeneratedDiagram P .lifted)) :=
  h.frame

lemma meets_leg (h : DiskModelDisplay P) :
    (reflectionData h).K = ClassicalComparison.restrictedInclusion (forgetDiskLabels P .lifted)
      disk_decomposable :=
  h.realization_agrees.trans (meets_slot P disk_decomposable)

variable (h : DiskModelDisplay P) (a : DerivedHom (frameSlots diskAtlas .lifted)
    (underlyingDiagram (diskGeneratedDiagram P .lifted)))
    (tree : JetBounds.JetRealization L (DiskComparison.core P)) (key : ReflectionSign)

abbrev JetComparison :=
  EquivariantJetComparison (diskGeneratedDiagram P .lifted) (reflectionData h) a tree key

variable {h a tree key} (l : JetComparison h a tree key)

def ComparisonHypothesis {P : DiskModels R} {γ : CompatibleDiskReaders P} (σ : ReaderComparison P γ)
    (a : FrameSlotComparison P) (key : ReflectionSign) : Prop :=
  ∀ w : DerivedHom (jetSlots diskAtlas) (underlyingDiagram (diskGeneratedDiagram P .lifted)),
    ho (jetSlotMap diskAtlas) ≫ w = a →
    ReflectionEquivariant (jetSlotsReflectionAction diskReflections key)
      (signedAction (reflectedDiagram diskReflections diskAtlas_decomposable
          (diskGeneratedDiagram P .lifted))) w →
    ∃ b : AtlasComparison SurfaceContexts.jetPaths (diskGeneratedDiagram P .lifted),
      (∀ s : annulusAtlas.Decomposable, ReflectionEquivariant
          (jetReflection annularReflections.withDisk s.withDisk key)
        (restrictedAction annularReflections.withDisk s.withDisk (diskGeneratedDiagram P .lifted)) (b.map s)) ∧
      (∀ {A : Atlas} (s : A.Decomposable) (k : A.Key),
        (restrictToAtlasIncludeDisk s k SurfaceContexts.jetPaths).Commutes
          (restrictToAtlasIncludeDisk s k (diskGeneratedDiagram P .lifted))
          ((jetCospan diskAtlas_decomposable).send ≫ w ≫ ho (includeDirectLine diskReflections diskAtlas_decomposable (diskGeneratedDiagram P .lifted))) (b.map s)) ∧
      (∀ {A : Atlas} (s : A.Decomposable) (k : A.Key),
        ho (jetPathMap s.withDisk) ≫ b.map s = Holonomy.forgetLabels ((σ.markedComparison .lifted).atlasMap s k))

lemma lifts {γ : CompatibleDiskReaders P} (σ : ReaderComparison P γ)
    (ff : ComparisonHypothesis σ a key) (e : l.filtrationModel.SystemWithExcision) :
    ∃ c : JetExtension e (forgetDiskLabels P .lifted),
      (c.activePresentation.realization R).ReadsVacuum (γ.holonomyReader .lifted) := by
  obtain ⟨b, f, j, u⟩ := ff (jetMap e) (markedJetMap e).frame (markedJetMap e).reflectionEquivariant
  refine ⟨⟨b, f, j, (fun s => σ.extends_both s _), forgetDiskLabels_ff P .lifted, meets_leg h⟩, ?_⟩
  exact JetRealization.reads_comparison R (Y := markedCylinderDiagram P .lifted)
    (forgetDiskLabels P .lifted) b key f (σ.markedComparison _) u
    (σ.surfaceRealization _) (fun s => (σ.surfaceRealization_toCylinder _ _).trans (meets_slot P s)) (σ.readsComparison _)

end Holonomy.MeridianComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Holonomy
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

open Skein.EnhancedSewing AnnularWords Skein.SpatialAlgebra FilteredCharts
  OAI.CategoryTheory.GroupoidCoefficients OAI.RepresentationTheory.Graded
set_option genInjectivity false
set_option maxRecDepth 4000
set_option maxHeartbeats 90000

namespace MeridianComparison

open OAI.CategoryTheory.DG.SplitDiagram OAI.CategoryTheory.FilteredDG AtlasComparison
  Jet.MarkedComparison
attribute [local instance] DGCat.relativeDK

attribute [local instance] extensionHypotheses

lemma jetSlots_ok : InvariantUnderEquivalence jetGroupSplitting :=
  fun _ _ F _ => (functionSystem_excision (functionSystem_reaches jetGroupSplitting)).dk F

variable {S : PhasePair} {L : JetBounds.CurrentCharacterization}
  (R : S.Reflection) (P : DiskModels R) (h : DiskModelDisplay P)
  (tree : JetBounds.JetRealization L (DiskComparison.core P))
  {γ : CompatibleDiskReaders P}
  (σ : ReaderComparison P γ)

def meridianRealization {a : FrameSlotComparison P}
    (key : ReflectionSign) (ff : ComparisonHypothesis σ a key)
      (l : MeridianComparison.JetComparison h a tree key)
    (e : l.filtrationModel.SystemWithExcision) (zip : JetComparisonLift e)
      (s : torus.Decomposable) :
    Holonomy.JetComparison R tree (γ.holonomyReader .lifted) s e := by
  have c := lifts l σ ff e
  exact JetExtension.filteredLift jetSlots_ok (fun s => extendedFromDisk_aurora_total e s) zip
    c.choose c.choose_spec s

theorem comparison_of_equivariant_lift {a : FrameSlotComparison P} (like : AgreesOnDisk σ a)
    (key : ReflectionSign) :
    ComparisonHypothesis σ a key := by
  intro w fw rev
  obtain ⟨b, f, j, u⟩ := comparison_on_lifts σ key a like w fw rev
  exact ⟨b, f annularReflections, j, u⟩

def meridian {a : DerivedHom (frameSlots diskAtlas .lifted)
      (unreflectedY (DiskComparison.diskComparison P).reflectedDiagram)}
    (like : AgreesOnDisk σ a)
    (key : ReflectionSign) (l : Jet.TransverseComparison.Realization h.frame a tree.map.markedMap
        (jetSlotsReflectionAction diskReflections key))
    (e : l.filtrationModel.SystemWithExcision)
    (zip : ComparisonLift (l.arrow (e.weightedDiagramData _)).markedExtension
        (compareWords h.frame) tree.map.markedMap)
    (s : torus.Decomposable) :
    Holonomy.JetComparison R tree (γ.holonomyReader .lifted) s e :=
  (meridianRealization R P h tree σ key (comparison_of_equivariant_lift R P σ like key) l e zip s :)

end MeridianComparison
end Holonomy

end

end OAI.Geometry.ExoticSphere
