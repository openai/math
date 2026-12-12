import OAI.CategoryTheory.GroupoidCoefficients.CoefficientDiagrams
import OAI.CategoryTheory.GroupoidCoefficients.InvariantFunctions
import OAI.Geometry.ExoticSphere.Holonomy.EquivariantFactorization
import OAI.Geometry.ExoticSphere.Holonomy.SurfacePathModels
import OAI.Geometry.ExoticSphere.Jet.HomogeneousBounds
import OAI.Geometry.ExoticSphere.Jet.MarkedWords
import OAI.Geometry.ExoticSphere.JetRealization.ShortComparison

/-!
We normalize a marked realization on the jet slots and compare its restriction to tensor words.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.FilteredDG.FilteredExtension

abbrev jetSlotsVac : UnaryPoints (jetSlots diskAtlas) := fun _ _ => LabelledWord.empty

set_option genInjectivity false

structure MarkedRealization {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
    {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
      {P : Morita.IndexedCategory JetRealization.PhasedWord}
    (F : reflectedDisk.DiskDiagram D Y)
    (a : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y))
    (goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed)
    (windC : DerivedReflection diskReflections (jetSlots diskAtlas)) where
  labelLifts : (i : nonemptyWord .lifted) → ((jetSlots diskAtlas).obj (phasedWordLabel i)).Obj
  d : DerivedHom (MarkedDiagram.mk (jetSlots diskAtlas) labelLifts) (markedDiagramOfFrame F)
  factorsThrough : ∃ f : P.indexed ⟶ (markedWords (MarkedDiagram.mk (jetSlots diskAtlas) labelLifts)).indexed,
    f.obj = id ∧ MarkedDG.QuasiFullyFaithful f ∧ f ≫ mapMarkedWords d ≫ compareWords F = goal
  frame : ho (jetSlotMap diskAtlas) ≫ Holonomy.forgetLabels d = a
  follows : ReflectionEquivariant windC (signedAction Y) (Holonomy.forgetLabels d)
  gapCondition : FilteredExtension.UnaryGap jetSlotsVac (Holonomy.forgetLabels d)

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

/-! Anchor with a particular marking. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

open OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.FilteredDG.FilteredExtension

set_option genInjectivity false

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
  {P : Morita.IndexedCategory JetRealization.PhasedWord}
variable {F : reflectedDisk.DiskDiagram D Y} {a : DerivedHom (frameSlots diskAtlas .lifted)
    (unreflectedY Y)}
variable {goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed}
  {windC : DerivedReflection diskReflections (jetSlots diskAtlas)}

structure NormalizedRealization (F : reflectedDisk.DiskDiagram D Y)
    (a : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y))
    (goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed)
    (windC : DerivedReflection diskReflections (jetSlots diskAtlas)) where
  markedRealization : MarkedRealization F a goal windC
  marking : ComparisonLift markedRealization.d (compareWords F) goal

def factorOnWords
    (seeds : (i : nonemptyWord .lifted) → ((jetSlots diskAtlas).obj (phasedWordLabel i)).Obj)
    (d : DerivedHom (MarkedDiagram.mk (jetSlots diskAtlas) seeds) (markedDiagramOfFrame F))
    (buck : ComparisonLift d (compareWords F) goal)
    (frame : ho (jetSlotMap diskAtlas) ≫ Holonomy.forgetLabels d = a)
    (follows : ReflectionEquivariant windC (signedAction Y) (Holonomy.forgetLabels d))
    (good : FilteredExtension.UnaryGap jetSlotsVac (Holonomy.forgetLabels d)) :
    NormalizedRealization F a goal windC where
  markedRealization := ⟨seeds, d, ⟨_, buck.objects_fixed, buck.ff, buck.commutes⟩, frame, follows, good⟩
  marking := buck

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Jet.TransverseComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

set_option genInjectivity false

open Holonomy AnnularWords Skein.EnhancedSewing OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.GroupoidCoefficients MarkedComparison

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
  {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}

variable {P : CategoryTheory.BigradedDG.Morita.IndexedCategory JetRealization.PhasedWord}

abbrev comparisonFamily (dye : CoefficientModule GL2Jet.dilationGroup) :=
  WeightedDiagramData dye (slotIndices (AtlasContexts diskAtlas))

structure Realization (F : reflectedDisk.DiskDiagram D Y)
    (a : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y))
    (goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed)
    (windC : DerivedReflection diskReflections (jetSlots diskAtlas)) where
  filtrationModel : CoefficientModule GL2Jet.dilationGroup
  clear : filtrationModel.NoDiagonalTwoInvariants
  arrow (g : comparisonFamily filtrationModel) :
    EquivariantFactorization a (ho (jetSlotMap diskAtlas)) windC (signedAction Y)
      (compareWords F) goal (ho (g.includeBase jetGroupSplitting))
  factorization (g : comparisonFamily filtrationModel) :
    ∃ f : P.indexed ⟶ (markedWords (MarkedDiagram.mk (jetSlots diskAtlas) (arrow g).marks)).indexed,
      f.obj = id ∧ MarkedDG.QuasiFullyFaithful f ∧
        f ≫ mapMarkedWords (arrow g).markedExtension ≫ compareWords F = goal

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Jet.TransverseComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

set_option genInjectivity false

open Holonomy AnnularWords Skein.EnhancedSewing OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.GroupoidCoefficients MarkedComparison

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
  {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}

variable {P : CategoryTheory.BigradedDG.Morita.IndexedCategory JetRealization.PhasedWord}
  {F : reflectedDisk.DiskDiagram D Y}
  {a : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y)}
  {windC : DerivedReflection diskReflections (jetSlots diskAtlas)}

open OAI.CategoryTheory.FilteredDG.FilteredExtension

abbrev JetRealization := JetRealization.DiskFiltration.HasJetComparison jetGroupSplitting

lemma comparisonModel_lowerBounded {dye : CoefficientModule GL2Jet.dilationGroup}
    (g : comparisonFamily dye) :
    UnaryWidthOne (g.filteredDiagram jetGroupSplitting) :=
  fun x hx => (comparisonModel_filtrationBounds jetGroupSplitting g x hx).lowerBounded

def markedComparisonOfRealization {goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed}
    (k : TransverseComparison.JetRealization) (s : JetRealization.DiskFiltration.InvertsUnary
        (unreflectedY Y)) (e : MarkedRealization F a goal windC) :
    Realization F a goal windC := by
  let day := k (unreflectedY Y) (Holonomy.forgetLabels e.d)
    e.gapCondition (F.segal.pull (includeDirect_preservesCuts diskReflections)) s
  have m : LiftsComparison e.d (compareWords F) goal := by
    obtain ⟨f, h, _, eq⟩ := e.factorsThrough
    exact ⟨f, h, eq⟩
  exact ⟨day.choose, day.choose_spec.1, fun g =>
    ⟨Holonomy.forgetLabels e.d, e.labelLifts, e.d, rfl, m, e.frame, e.follows,
      (day.choose_spec.2 g (g.filteredDiagram_segal jetGroupSplitting) (comparisonModel_lowerBounded g)).some⟩,
    fun _ => e.factorsThrough⟩

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Jet.TransverseComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

set_option genInjectivity false

open Holonomy AnnularWords Skein.EnhancedSewing OAI.RepresentationTheory.Graded
  OAI.CategoryTheory.FilteredDG OAI.CategoryTheory.GroupoidCoefficients MarkedComparison

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
  {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}

variable {P : CategoryTheory.BigradedDG.Morita.IndexedCategory JetRealization.PhasedWord}
  {F : reflectedDisk.DiskDiagram D Y}
  {a : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y)}
  {windC : DerivedReflection diskReflections (jetSlots diskAtlas)}

structure MarkedComparison (F : reflectedDisk.DiskDiagram D Y)
    (a : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y))
    (goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed)
    (windC : DerivedReflection diskReflections (jetSlots diskAtlas)) where
  realization : Realization F a goal windC
  marking (g : comparisonFamily realization.filtrationModel) :
    ComparisonLift (realization.arrow g).markedExtension (compareWords F) goal

def markedComparison {goal : P.indexed ⟶ (JetBounds.DiskWords D).indexed}
    (k : TransverseComparison.JetRealization) (s : JetRealization.DiskFiltration.InvertsUnary
        (unreflectedY Y)) (e : NormalizedRealization F a goal windC) :
    TransverseComparison.MarkedComparison F a goal windC :=
  ⟨markedComparisonOfRealization k s e.markedRealization, fun _ => e.marking⟩

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere
