import OAI.Geometry.Skein.Cylinder.OperationFamilies
import OAI.Geometry.Skein.DiskAgreement
import OAI.Geometry.Skein.SpatialAlgebra.Restriction

/-!
Agreement after restriction to disk inputs is formulated for singleton and vertex diagrams.
-/

namespace OAI.Geometry.Skein.DiskDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle Cylinder

universe u

abbrev InducedDiagram {I : Type} {h : PhaseMode} (Y : I → Manifold.Collars.OrientedManifold 2)
    (F : GlobalDiagram h) :
    SplitDiagram (SurfaceContexts h Y) DGCat :=
  (IndexedBoundary.directOperationFunctor_tight h Y).toPreservesCuts.pullObj (labelledDiagram F)

def ContainsDisks {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2) : Prop :=
  ∃ d : ℕ → I, Y ∘ d = DiskDensity.Disks

def SingletonDescent {h : PhaseMode} (F : GlobalDiagram h) : Prop :=
  ∀ {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2), ContainsDisks Y →
    SingletonAgreement.{u} (InducedDiagram Y F)

end

end OAI.Geometry.Skein.DiskDescent

namespace OAI.Geometry.Skein.DiskDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category OAI.CategoryTheory.DG SpatialAlgebra EnhancedSewing PhasedTangle
  Cylinder OAI.CategoryTheory.DG.RoofComparison
attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode}

def VertexDescent (F : GlobalDiagram h) : Prop :=
  ∀ {I : Type} (Y : I → Manifold.Collars.OrientedManifold 2), ContainsDisks Y →
    ∀ (e : RoofPair (InducedDiagram Y F)), AgreesOnDisks e →
      ∀ {K : Type} [SmallCategory K] [HasProjections K] {U : K ⥤ SurfaceContexts h Y}
        (s : PreservesCuts U), (∀ y, (U.obj y).base = .op Topology.Prism.unit) →
          (e.pull s).EqualEverywhere

end

end OAI.Geometry.Skein.DiskDescent
