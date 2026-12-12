import OAI.CategoryTheory.DG.MarkedFamily
import OAI.Geometry.Skein.Cylinder.LabeledStacks

/-!
Agreement on single disk inputs gives a test for comparing diagrams of marked surfaces.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG.RoofComparison.RoofPair
open MarkedDG _root_.CategoryTheory

variable {J : Type} [SmallCategory J] [HasProjections J] {W : SplitDiagram J DG.DGCat}

def VerticalCompatible (e : RoofPair W) (x : J) : Prop :=
  ∀ ⦃b b' : (e.leftDiagram.obj x).Obj⦄ ⦃c p c' p'⦄, e.relation (x := x) b c p →
    e.relation (x := x) b' c' p' →
    ∀ ⦃k l⦄, ArrowMonoid.Represents b b' k → ArrowMonoid.Represents c c' l →
      (strict (e.upperLeft.app x)).monoidMap k = 1 → (strict (e.upperRight.app x)).monoidMap l = 1 →
      (strict (e.lowerLeft.app x)).monoidMap k * p'.val = p.val *
        (strict (e.lowerRight.app x)).monoidMap l

end CategoryTheory.DG.RoofComparison.RoofPair

namespace Geometry.Skein.DiskDescent
open _root_.CategoryTheory OAI.CategoryTheory.DG EnhancedSewing PhasedTangle Cylinder
  OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK
universe u

variable {I : Type}

abbrev LaunchedContexts (h : PhaseMode) (Y : I → Manifold.Collars.OrientedManifold 2) :=
  OrderedTotalContext (LabeledBoundary.SpacedBoundary h Y)

variable {h : PhaseMode} {Y : I → Manifold.Collars.OrientedManifold 2}

def inclusion : LaunchedContexts h Y ⥤ SurfaceContexts h Y :=
  (LabeledBoundary.realizeHeightsParameterHeight h Y).orderedTotalMap
    (fun _ => LabeledBoundary.keeps_realizeHeights _)

theorem inclusionMap : PreservesCuts (@inclusion I h Y) :=
  ((LabeledBoundary.realizeHeightsParameterHeight h Y).orderedStrictOnSlots
      _).preservesSlots.toPreservesCuts

def singleton {p : Topology.Prismᵒᵖ} (x : IndexedBoundary h .spaced Y p) : SurfaceContexts h Y :=
  ⟨p, ⟨⟨1, fun _ => x⟩, trivial⟩⟩

structure AgreesOnDisks {W : SplitDiagram (SurfaceContexts h Y) DGCat} (e : RoofPair W) : Prop where
  concord (x : IndexedBoundary h .spaced Y (.op Topology.Prism.unit)) : e.VerticalCompatible (singleton x)
  current (x : IndexedBoundary h .spaced Y (.op Topology.Prism.unit)) :
    Y x.i = Manifold.Collars.planeDisk → e.HomCompatible (singleton x)

def SingletonAgreement (W : SplitDiagram (SurfaceContexts h Y) DGCat) : Prop :=
  ∀ (e : RoofPair W), AgreesOnDisks e →
    ∀ ⦃ι : Type u⦄ (x : ι → LaunchedContexts h Y), (∀ i, (x i).base = .op Topology.Prism.unit) →
      (∀ i, (x i).fiber.obj.len = 1) →
      ∀ d : ∀ i, (e.pull inclusionMap).RelatedPair (x i),
        ((e.pull inclusionMap).upperFraction d).toHomotopy =
          ((e.pull inclusionMap).lowerFraction d).toHomotopy

end Geometry.Skein.DiskDescent

end

end OAI
