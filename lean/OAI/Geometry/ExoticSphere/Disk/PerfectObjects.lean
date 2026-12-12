import OAI.Geometry.ExoticSphere.Disk.DiskComparison
import OAI.Geometry.ExoticSphere.Disk.PerfectComparison
import OAI.Geometry.Skein.SpatialAlgebra.ReflectedHulls

/-!
The disk comparison extends to perfect objects and respects the layout squares.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Disk.Matching

open _root_.CategoryTheory Category MonoidalCategory OAI.CategoryTheory.DG
open Skein.EnhancedSewing Skein.PhasedTangle Skein.SignedDisk Skein.TangleCategory Skein
  Skein.SpatialAlgebra

attribute [local irreducible] CategoryTheory.BigradedDG.Morita.QuasiFunctor.mapCohomology
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.compose
  CategoryTheory.BigradedDG.Morita.QuasiFunctor.tensor
  CategoryTheory.BigradedDG.Morita.Bimodule.comp

open OAI.CategoryTheory.DG.MarkedDG

namespace Perfection

variable {S : PhasePair} (D : S.Hulls)

section
variable {A B C : Site}

abbrev fiberToHull (A : Site) :
    (S.places.C A).indexed ⟶ (D.tangleOperad.category (TangleOperad.Color.ofBackground
          (unphased A))).marked :=
  strict (enterBareFiber _ A) ≫ D.includeInHull (TangleOperad.Color.ofBackground (unphased A))

lemma fiberToHull_obj (A : Site) (a : A.obj) :
    (fiberToHull D A).obj a = D.tangleOperad.objectOfTangle _ (unphasedDecoratedTangle _ a) := by
  change (D.includeInHull (TangleOperad.Color.ofBackground (unphased A))).obj
    (unphasedDecoratedTangle _ a) = _
  rw [D.includeInHull_obj]
  rfl

lemma morita_fiberToHull (A : Site) : Morita (fiberToHull D A) :=
  (morita_of_iso _).comp (D.morita _)

lemma fiberToHull_binary (d : BinaryPlacement A B C) :
    EquivalentArrows ((fiberToHull D A ⊗ₘ fiberToHull D B) ≫ (binaryMap D.pack d).marked)
      ((S.places.binaryOp d).markedMap ≫ fiberToHull D C) := by
  rw [IsLocal.places_two]
  unfold fiberToHull
  rw [← tensorHom_comp_tensorHom, assoc, IsLocal.bareBinary_enter_assoc]
  exact (D.extend_two (fun b => TangleOperad.Color.ofBackground (unphasedPair A B b))
      (TangleOperad.Color.ofBackground (unphased C)) (ordinaryBinary d)).pre
    (strict (enterBareFiber (S.globalDiagram .bare) A) ⊗ₘ strict (enterBareFiber (S.globalDiagram .bare) B))

end

variable {K : BallOperations} {T : TangleOperations} {Z : Sector}
variable {V : TangleAction K T Z} (g : DiskComparison V S.places)
variable {p q r s i j : OrderedConfig}

abbrev comparisonMap (p q : OrderedConfig) := (g.embed p q).markedMap

lemma comparisonMap_morita (p q : OrderedConfig) : Morita (comparisonMap g p q) :=
  ⟨g.fullyFaithful _ _, V.gen _ _⟩

lemma comparisonMap_square (m : Composition V.juxtaposition p q r s i j) :
    EquivalentArrows ((comparisonMap g p q ⊗ₘ comparisonMap g r s) ≫
        (CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.toQuasiFunctor
          (m.functor Z)).marked)
      ((S.places.binaryOp m.actual).markedMap ≫ comparisonMap g i j) := by
  unfold comparisonMap
  change EquivalentArrows (_ ≫ (CategoryTheory.BigradedDG.Morita.toQuasiFunctor
        (m.functor Z)).markedMap) _
  rw [← marked_box, ← marked_comp, ← marked_comp]
  exact equivalentArrows_marked.mpr ⟨(g.respectsLayout m).eqv⟩

def perfectMap (p q : OrderedConfig) :
    (Z.field p q).marked ⟶ (D.tangleOperad.category (boundaryIndex p q)).marked :=
  ((comparisonMap_morita g p q).extend (D.tangleOperad.closedUnderConesAndRetracts _)
      (fiberToHull D _)).choose

lemma perfectMap_akin (p q : OrderedConfig) :
    EquivalentArrows (comparisonMap g p q ≫ perfectMap D g p q) (fiberToHull D _) :=
  ((comparisonMap_morita g p q).extend (D.tangleOperad.closedUnderConesAndRetracts _)
      (fiberToHull D _)).choose_spec

lemma perfectMap_ff (p q : OrderedConfig) : QuasiFullyFaithful (perfectMap D g p q) :=
  (comparisonMap_morita g p q).qff_right ((perfectMap_akin D g p q).symm.qff (morita_fiberToHull D _).qff)

lemma perfectMap_square (m : Composition V.juxtaposition p q r s i j) :
    EquivalentArrows ((perfectMap D g p q ⊗ₘ perfectMap D g r s) ≫
        (binaryMap D.pack m.actual).marked)
      ((CategoryTheory.BigradedDG.Morita.BundledCategory.StrictFunctor.toQuasiFunctor
            (m.functor Z)).marked ≫ perfectMap D g i j) := by
  apply ((comparisonMap_morita g p q).tensor (comparisonMap_morita g r s)).cancel
  rw [← assoc, tensorHom_comp_tensorHom]
  apply (((perfectMap_akin D g p q).tensor (perfectMap_akin D g r s)).post _).trans
  apply (fiberToHull_binary D m.actual).trans
  apply ((perfectMap_akin D g i j).symm.pre _).trans
  rw [← assoc, ← assoc]
  exact (comparisonMap_square g m).symm.post _

/-- The disk comparison on a `PhasePair`. -/
def comparison : PerfectedComparison V D.tangleOperad D.pack where
  put p q := (perfectMap D g p q).modelOp
  ff p q := (perfectMap_ff D g p q).modelOp
  actual {p q} a := by
    rw [← fiberToHull_obj D (BoundarySite p q) a]
    exact (perfectMap_akin D g p q).obj_iso a
  layout {p q r s i j} m := by
    apply CategoryTheory.BigradedDG.Morita.BundledCategory.CohomologyNatIso.ofDerivedIso
    apply Classical.choice
    apply equivalentArrows_marked.mp
    unfold CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.after
      CategoryTheory.BigradedDG.Morita.BundledCategory.QuasiFunctor.tensor
    rw [marked_comp, marked_comp, marked_box]
    unfold Hom.modelOp
    rw [rep_marked, rep_marked, rep_marked]
    exact perfectMap_square D g m

end Perfection

abbrev DiskComparison.perfectedComparison {K : BallOperations} {T : TangleOperations} {Z : Sector}
    {V : TangleAction K T Z}
    {S : PhasePair} (g : DiskComparison V S.places) (R : S.Reflection)
      (H : CategoryTheory.BigradedDG.Morita.PerfectHulls) :
    PerfectedComparison V (R.hullComparison H).action (R.hullData H) :=
  Perfection.comparison (R.hulls H) g

end Disk.Matching

end

end OAI.Geometry.ExoticSphere
