import OAI.CategoryTheory.DG.ActiveInclusions
import OAI.CategoryTheory.DG.DGCat.TrivialFibration
import OAI.Geometry.Skein.Collar.SmallColors
import OAI.Geometry.Skein.SpatialAlgebra.Reflection

/-!
The collar model compares geometric, completed and class diagrams compatibly with phase forgetting
and reflection.
-/

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
attribute [local instance] DGCat.relativeDK

def StablyCofibrant {J : Type*} [Category* J] [HasProjections J] (X : SplitDiagram J DGCat) :=
  ∀ {I : Type} [SmallCategory I] [HasProjections I] {u : I ⥤ J} [u.IsEquivalence]
    (t : PreservesSlots u),
    (t.pullObj X).UnderlyingCofibrant

abbrev reflection (h : PhaseMode) : CutInvolution (TermContext (BoundaryColor h)) :=
  ⟨(minus h).raw, (minus h).strictOnSlots.preservesSlots.toPreservesCuts, minus_sq h⟩

abbrev reflectionFamilyColor (h : PhaseMode) : CutInvolution (TotalContext (FamilyColor h)) :=
  ⟨(minusFamilyColor h).totalMap, (minusFamilyColor h).strictOnSlots.preservesSlots.toPreservesCuts,
      minusFamilyColor_sq h⟩

abbrev forget_preservesCuts (h : PhaseMode) : PreservesCuts (forget h).raw :=
  (forget h).strictOnSlots.preservesSlots.toPreservesCuts

abbrev bareFamilyColor (h : PhaseMode) : PreservesCuts (forgetFamilyColor h).totalMap :=
  (forgetFamilyColor h).strictOnSlots.preservesSlots.toPreservesCuts

/-- **`EquivariantModel`** for a given spatial show with reflection. -/
structure EquivariantModel {S : SpatialAlgebra.PhasePair} (R : S.Reflection) where
  classDiagram (h : PhaseMode) : SplitDiagram (TermContext (BoundaryColor h)) DGCat
  completedDiagram (h : PhaseMode) : SplitDiagram (TermContext (BoundaryColor h)) DGCat
  familyDiagram (h : PhaseMode) : SplitDiagram (TotalContext (FamilyColor h)) DGCat

  forgetClassPhase (h : PhaseMode) : classDiagram h ⟶ (forget_preservesCuts h).pullObj (classDiagram .bare)
  forgetCompletedPhase (h : PhaseMode) : completedDiagram h ⟶ (forget_preservesCuts h).pullObj (completedDiagram .bare)
  forgetFamilyPhase (h : PhaseMode) : familyDiagram h ⟶ (bareFamilyColor h).pullObj (familyDiagram .bare)

  reflectClasses (h : PhaseMode) : (opInvolution.diagramInvolution (Collar.reflection h)).Equivariant (classDiagram h)
  reflectCompleted (h : PhaseMode) : (opInvolution.diagramInvolution (Collar.reflection h)).Equivariant (completedDiagram h)
  reflectFamily (h : PhaseMode) : (opInvolution.diagramInvolution (reflectionFamilyColor h)).Equivariant (familyDiagram h)

  completion (h : PhaseMode) : classDiagram h ⟶ completedDiagram h
  toSpatial (h : PhaseMode) : familyDiagram h ⟶ (tight_project h).pullObj (HasObjectLabels.labelledDiagram (S.globalDiagram h))
  toClasses (h : PhaseMode) : familyDiagram h ⟶ (tight_forgetGeometry h).pullObj (classDiagram h)

  classesCofibrant (h : PhaseMode) : StablyCofibrant (classDiagram h)
  completedCofibrant (h : PhaseMode) : StablyCofibrant (completedDiagram h)
  familyCofibrant (h : PhaseMode) : StablyCofibrant (familyDiagram h)

  classesAcyclicMatching (h : PhaseMode) : (classDiagram h).AcyclicMatching
  completedAcyclicMatching (h : PhaseMode) : (completedDiagram h).AcyclicMatching
  segalClasses (h : PhaseMode) : (classDiagram h).Segal
  segalCompleted (h : PhaseMode) : (completedDiagram h).Segal
  segalFamily (h : PhaseMode) : (familyDiagram h).Segal

  complete_singleton (h : PhaseMode) (x) (hx : arity x = 1) : ((completedDiagram h).obj x).bundled.IsComplete

  morita_completion (h : PhaseMode) (x) : MoritaEquivalence ((completion h).app x)
  we_toSpatial (h : PhaseMode) : WeakEq (toSpatial h)
  we_toClasses (h : PhaseMode) : WeakEq (toClasses h)

  forgetClassPhase_bare (x) : HEq ((forgetClassPhase .bare).app x) (𝟙 ((classDiagram .bare).obj x))
  forgetCompletedPhase_bare (x) : HEq ((forgetCompletedPhase .bare).app x) (𝟙 ((completedDiagram .bare).obj x))
  forgetFamilyPhase_bare (x) : HEq ((forgetFamilyPhase .bare).app x) (𝟙 ((familyDiagram .bare).obj x))

  forgetClassPhase_mirror (h : PhaseMode) (x) :
    (forgetClassPhase h).app x ≫ (reflectClasses .bare).component ((forget h).raw.obj x) =
      (reflectClasses h).component x ≫ opp.map ((forgetClassPhase h).app ((minus h).raw.obj x))
  forgetCompletedPhase_mirror (h : PhaseMode) (x) :
    (forgetCompletedPhase h).app x ≫ (reflectCompleted .bare).component ((forget h).raw.obj x) =
      (reflectCompleted h).component x ≫ opp.map ((forgetCompletedPhase h).app ((minus h).raw.obj x))

  forgetFamilyPhase_mirror (h : PhaseMode) (x) :
    (forgetFamilyPhase h).app x ≫ (reflectFamily .bare).component ((forgetFamilyColor h).totalMap.obj x) =
      (reflectFamily h).component x ≫ opp.map ((forgetFamilyPhase h).app ((minusFamilyColor h).totalMap.obj x))

  completion_mirror (h : PhaseMode) (x) :
    (completion h).app x ≫ (reflectCompleted h).component x =
      (reflectClasses h).component x ≫ opp.map ((completion h).app ((minus h).raw.obj x))

  toSpatial_mirror (h : PhaseMode) (x) :
    (toSpatial h).app x ≫ (R.mirror h).image.component ((project h).obj x) =
      (reflectFamily h).component x ≫ opp.map ((toSpatial h).app ((minusFamilyColor h).totalMap.obj x))

  toClasses_mirror (h : PhaseMode) (x) :
    (toClasses h).app x ≫ (reflectClasses h).component ((forgetGeometry h).obj x) =
      (reflectFamily h).component x ≫ opp.map ((toClasses h).app ((minusFamilyColor h).totalMap.obj x))

  completion_erase (h : PhaseMode) (x) :
    (completion h).app x ≫ (forgetCompletedPhase h).app x =
      (forgetClassPhase h).app x ≫ (completion .bare).app ((forget h).raw.obj x)

  toSpatial_erase (h : PhaseMode) (x) :
    (toSpatial h).app x ≫ (S.erasing h).diagramArrow ((project h).obj x) =
      (forgetFamilyPhase h).app x ≫ (toSpatial .bare).app ((forgetFamilyColor h).totalMap.obj x)

  toClasses_erase (h : PhaseMode) (x) :
    (toClasses h).app x ≫ (forgetClassPhase h).app ((forgetGeometry h).obj x) =
      (forgetFamilyPhase h).app x ≫ (toClasses .bare).app ((forgetFamilyColor h).totalMap.obj x)

namespace EquivariantModel

attribute [reassoc] forgetClassPhase_mirror forgetCompletedPhase_mirror forgetFamilyPhase_mirror

end EquivariantModel

end

end OAI.Geometry.Skein.Collar

namespace OAI.Geometry.Skein.Collar

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open EnhancedSewing PhasedTangle FramedFamily

variable {m n : ℕ} {h : PhaseMode}

open OAI.CategoryTheory.DG _root_.CategoryTheory

lemma StablyCofibrant.insertion {X : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (hX : StablyCofibrant X)
    {a b} {f : a ⟶ b} (hf : Active f) (r : b ⟶ a) (e : f ≫ r = 𝟙 _) :
    cof DGCat (X.map hf) := by
  have := smallColor_isEquivalence h
  let t := (inSmallColor h).preservesSlots_raw
  exact t.insertion (hX t) hf r e

end

end OAI.Geometry.Skein.Collar
