import OAI.Geometry.ExoticSphere.Holonomy.SignedComparison
import OAI.Geometry.ExoticSphere.Jet.MarkedGap
import OAI.Geometry.ExoticSphere.Jet.MarkedWords

/-!
We construct the augmentation comparison for the unreflected disk and verify the required weak
equivalences.
-/

/-! The disk augmentation map used as the parameter of the anchor. -/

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

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
variable (F : reflectedDisk.DiskDiagram D Y) (e : SegalComparison F)

def unreflectedDiskComparison :
    Truncation.zeroCohomologyDiagram.obj (unreflectedY Y) ⟶ frameSlots diskAtlas .lifted :=
  ((includeDirect_preservesCuts diskReflections).pull DGCat).map
    (F.scalarRealization.zeroComparison F.segal) ≫ frameSlotsStreak diskReflections .lifted

lemma unreflectedDiskComparison_app (x) :
    (unreflectedDiskComparison F).app x = (F.scalarRealization.zeroComparison F.segal).app
      ((includeDirect diskReflections).obj x) :=
  comp_id ((F.scalarRealization.zeroComparison F.segal).app ((includeDirect diskReflections).obj x))

include e

private lemma streak_weakEquivalence :
    WeakEq (((includeDirect_preservesCuts diskReflections).pull DGCat).map
        (F.scalarRealization.zeroComparison F.segal) ≫
        frameSlotsStreak diskReflections .lifted) := by
  have := frameSlotsStreak_iso diskReflections .lifted
  exact WeakEq.comp ((includeDirect_preservesCuts diskReflections).homotopical_pull DGCat e.weakEquivalence)
    (WeakEq.iso (frameSlotsStreak diskReflections .lifted))

lemma unreflectedDiskComparison_weakEquivalence : WeakEq (unreflectedDiskComparison F) := by
  intro x
  change WeakEq ((unreflectedDiskComparison F).app x)
  rw [unreflectedDiskComparison_app]
  exact e.weakEquivalence ((includeDirect diskReflections).obj x)

def restrictedDiskComparison : DerivedHom (frameSlots diskAtlas .lifted) (unreflectedY Y) :=
  comparisonArrow (e.weakSegal.pull (includeDirect_preservesCuts diskReflections))
    (unreflectedDiskComparison_weakEquivalence F e)

lemma restrictedDiskComparison_pull :
    ho (frameSlotsStreak diskReflections .lifted) ≫ restrictedDiskComparison F e =
      (includeDirect_preservesCuts diskReflections).derivedPull e.actual.realizationMap :=
  comparisonArrow_pull (includeDirect_preservesCuts diskReflections) e.weakSegal e.weakEquivalence
    (frameSlotsStreak diskReflections .lifted) (streak_weakEquivalence F e)

end Jet.MarkedComparison

end

end OAI.Geometry.ExoticSphere
