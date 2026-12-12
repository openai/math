import OAI.CategoryTheory.BigradedDG.JointLocalization
import OAI.CategoryTheory.GroupoidCoefficients.CanonicalSystem
import OAI.CategoryTheory.GroupoidCoefficients.MarkedHolonomy
import OAI.Geometry.ExoticSphere.BigradedTrace.SecondLocalization
import OAI.Geometry.ExoticSphere.Charge.CollarComparison
import OAI.Geometry.ExoticSphere.Charge.Localization
import OAI.Geometry.ExoticSphere.Holonomy.MeridianComparison
import OAI.Geometry.ExoticSphere.Jet.ArcCover
import OAI.Geometry.ExoticSphere.Jet.BinaryLifts
import OAI.Geometry.ExoticSphere.Jet.Diagonals
import OAI.Geometry.ExoticSphere.Jet.QuadraticCorner
import OAI.Geometry.ExoticSphere.Jet.ThroughPair
import OAI.Geometry.ExoticSphere.JetCharts.InvariantBases
import OAI.Geometry.ExoticSphere.JetCharts.LocalizedBases
import OAI.Geometry.ExoticSphere.JetRealization.AdjointComparison
import OAI.Geometry.ExoticSphere.JetRealization.DiskFiltration
import OAI.Geometry.ExoticSphere.JetRealization.MaximalResolution
import OAI.Geometry.ExoticSphere.JetRealization.ScalarPushout

/-!
The filtered disk model yields the holonomy, first jet and vertex comparisons through transverse
integration and localization.
-/

namespace OAI.Geometry.ExoticSphere.Jet

theorem massey_product_lifts : JetBounds.MasseyPullback :=
  fun F h sp => CategoryTheory.DG.Massey.nonzero_class_of_triple
    (CategoryTheory.DG.Massey.pullback_nonzeroTriple F h ⟨sp⟩)

end OAI.Geometry.ExoticSphere.Jet

/-! `JetRealization.DiskFiltration.InvertsUnary` blue restriction by singleton transport. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
namespace Jet.TransverseComparison
open OAI.CategoryTheory.DG _root_.CategoryTheory Category

set_option backward.isDefEq.respectTransparency false

attribute [local instance] DGCat.relativeDK

open OAI.RepresentationTheory.Graded Holonomy _root_.OAI.Geometry.ExoticSphere.Jet.TransverseComparison.MarkedComparison

theorem admitsRestriction_unreflected {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
    (h : JetRealization.InvertsReparametrizations Y) :
    JetRealization.DiskFiltration.InvertsUnary (Jet.MarkedComparison.unreflectedY Y) := by
  have u (x : AtlasContexts diskAtlas) (hx : arity x = 1) :
      Nonempty (Unique (Slot x)) := by
    obtain ⟨_, ⟨i⟩⟩ := Nat.card_eq_one_iff_unique.mp hx
    exact ⟨⟨⟨i⟩, fun _ => Subsingleton.elim ..⟩⟩
  intro x y f a ex ey
  exact h.singleton (u x ex).some (u y ey).some
    ((includeDirect_preservesCuts diskReflections).active a)

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere.Jet.Realization

open OAI.RepresentationTheory.Graded MarkedComparison

theorem extends_to_diagram : ScalarModel.AdmitsScalarComparison :=
  JetRealization.Resolution.disk_realization JetRealization.Resolution.evaluation_gap
    JetRealization.PositiveModel.hasLinearComparison

end OAI.Geometry.ExoticSphere.Jet.Realization

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.Realization
open MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

open JetBounds OAI.RepresentationTheory.Algebraic

local notation "P" => reflectedDisk
variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
variable (F : reflectedDisk.DiskDiagram D Y)

variable {F}

variable (S : JetRealization.PositiveModelSpan F) (w : ReflectionSign)

lemma exists_comparison
    {O : CoordinateRing RepresentationTheory.CurrentAlgebra.FreeGroupOnNonzeroMatrices}
    (g : RepresentationTheory.CurrentAlgebra.EquivariantCoordinates O)
    (f : ScalarModel.ScalarComparisonSpan S.positiveModel g w) :
    Nonempty (Zigzag (CanonicalDiagram.unary P g.joint (reflectionTwist diskReflections w))
        (comparisonSpan_segalComparison S).actual) := by
  obtain ⟨q⟩ := comparisonSpan_span S
  obtain ⟨φ, seed, price⟩ := f
  have a := (cobar (JetRealization.phasedAction g.joint) (reflectionTwist diskReflections w)).aligns («P»:=P)
    (ofSpan S.positiveModel) (f := φ) seed
  exact ⟨(comparisonZigzag ..).comp ((Zigzag.fwd φ a price).comp q)⟩

end Jet.Realization

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.Realization
open MarkedComparison
open Function (Injective Surjective Bijective)
open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.MarkedDG

attribute [local instance] DGCat.relativeDK
attribute [local irreducible] Cochain.coh

open OAI.RepresentationTheory.Graded Holonomy
open OAI.CategoryTheory.GroupoidCoefficients AnnularWords Skein.EnhancedSewing

open JetBounds

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {Y : SplitDiagram (ReflectionContexts diskReflections) DGCat}
variable (F : reflectedDisk.DiskDiagram D Y)

set_option genInjectivity false

abbrev classicalDiagram (w : ReflectionSign) (r : RelationFamily) :=
  CanonicalDiagram.unary reflectedDisk
    (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model r).joint
    (reflectionTwist diskReflections w)

/-- Realization through `CanonicalDiagram.bind`. -/
structure RealizesModel (w : ReflectionSign) (e : SegalComparison F) (r : RelationFamily)
    (a : JetBounds.DiskComparison (classicalModels.model r) D) where
  comparison : Zigzag (classicalDiagram w r) e.actual
  inclusion : (classicalModels.model r).dg.indexed ⟶ (classicalDiagram w r).wordCategory
  identity_objects : inclusion.obj = id
  fullyFaithful : QuasiFullyFaithful inclusion
  classical_compat : inclusion ≫ (classicalDiagram w r).includeMarked =
    CanonicalDiagram.bind reflectedDisk (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model r).joint (reflectionTwist diskReflections w)
  disk_compat : inclusion ≫ mapMarkedWords comparison.lift ≫ compareWords F = a.map.markedMap

structure DiskModel where
  realization : RealizedRelations classicalModels D
  grading : ReflectionSign
  ready : SegalComparison F
  compatible : RealizesModel F grading ready realization.relations realization.diskComparison

variable {F}

lemma exists_model_of_comparison (S : JetRealization.PositiveModelSpan F) (w : ReflectionSign)
    (r : RelationFamily)
    (hr : RepresentationTheory.CurrentAlgebra.SaturatedRelations r)
      (f : ScalarModel.ScalarComparisonSpan S.positiveModel
        (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model r) w) :
    Nonempty (DiskModel F) := by
  obtain ⟨t⟩ := exists_comparison S w _ f
  have h :=
    CanonicalDiagram.realization reflectedDisk
      (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model r).joint
      (reflectionTwist diskReflections w) rfl
  obtain ⟨i, o, p⟩ := (classicalDiagram w r).includeMarked_ff.lift_exists
    (CanonicalDiagram.bind reflectedDisk (RepresentationTheory.CurrentAlgebra.equivariantCoordinates_model r).joint (reflectionTwist diskReflections w)) id
    (fun x => (h.single x).trans ((classicalDiagram w r).includeMarked_obj x).symm)
  have ff : QuasiFullyFaithful i :=
    (classicalDiagram w r).includeMarked_ff.of_comp (p.symm ▸ CanonicalDiagram.ff _ _ _)
  obtain ⟨a, ha⟩ := t.realize (f := i) ⟨o, p.symm ▸ h⟩
  exact ⟨⟨⟨r, hr, a⟩, w, comparisonSpan_segalComparison S, t, i, o, ff, p, ha⟩⟩

lemma exists_disk_model (a : JetRealization.PositiveReplacement)
    (u : ScalarModel.AdmitsScalarComparison)
    (F : reflectedDisk.DiskDiagram D Y) (h : JetRealization.InvertsReparametrizations Y)
      (d : LowDiagonals D) :
    Nonempty (DiskModel F) := by
  obtain ⟨s⟩ := a F h d
  obtain ⟨O, g, w, f⟩ := u s.positiveModel
  have k :
      ∀ g' : RepresentationTheory.CurrentAlgebra.EquivariantCoordinates
        (RepresentationTheory.CurrentAlgebra.model g.relations),
        ScalarModel.ScalarComparisonSpan s.positiveModel g' w := by
    rw [g.model_relations]; exact fun _ => f
  exact exists_model_of_comparison s w g.relations g.saturatedRelations (k _)

def DiskModel.loop_realization (p : DiskModel F) (d : LowDiagonals D) (l : HasMasseyWitness D)
    (r : MasseyPullback) :
    RealizesModel F p.grading p.ready currentRelations (jetRealizationOfWitness d l p.realization
        r).toDiskComparison :=
  (show ∀ r₁ r₂ (h : r₁ = r₂) a,
      RealizesModel F p.grading p.ready r₁ a → RealizesModel F p.grading p.ready r₂ (h ▸ a)
    from fun _ _ h => by cases h; exact fun _ => id)
      _ _ (RealizedRelations.current r d l p.realization) p.realization.diskComparison p.compatible

namespace RealizesModel

abbrev loopComparison (w : ReflectionSign) := (LoopCompatibility.compatible_loop w).choose

abbrev comparison_iso (w : ReflectionSign) := (LoopCompatibility.compatible_loop w).choose_spec.1

def along (w : ReflectionSign) : Zigzag (initialDiagram w) (classicalDiagram w currentRelations) :=
  Zigzag.fwdWeakEquivalence (loopComparison w) (comparison_iso w)
    (LoopCompatibility.compatible_loop w).choose_spec.2

def changeMap (w : ReflectionSign) :
    DerivedHom markedJets (classicalDiagram w currentRelations).markedWords :=
  ho (initialComparison w) ≫ (along w).lift

lemma iso (w : ReflectionSign) : IsIso (changeMap w) := by
  have := (initialComparison_weakEquivalence w).isIso
  suffices IsIso (along w).lift by unfold changeMap; infer_instance
  exact ((comparison_iso w).lift_weakEquivalence (LoopCompatibility.compatible_loop
        w).choose_spec.2).isIso

attribute [local instance] iso

variable {e : SegalComparison F} {w : ReflectionSign}
  {T : JetBounds.JetRealization classicalModels D}
variable (bark : RealizesModel F w e currentRelations T.toDiskComparison)

abbrev realize (bark : RealizesModel F w e currentRelations T.toDiskComparison) :
    DerivedHom markedJets (markedDiagramOfFrame F) :=
  MarkedComparison.markedComparison w ((along w).comp bark.comparison)

lemma realize_eq : bark.realize = changeMap w ≫ bark.comparison.lift :=
  (assoc (ho (initialComparison w)) (along w).lift bark.comparison.lift).symm

def marks (bark : RealizesModel F w e currentRelations T.toDiskComparison) :
    ComparisonLift bark.realize (compareWords F) T.map.markedMap :=
  ComparisonLift.pre ⟨_, bark.identity_objects, bark.fullyFaithful, bark.disk_compat⟩
    (changeMap w) bark.realize_eq

def markedComparison (bark : RealizesModel F w e currentRelations T.toDiskComparison)
    (h : JetRealization.InvertsReparametrizations Y) :
    NormalizedRealization F (restrictedDiskComparison F e) T.map.markedMap
      (jetSlotsReflectionAction diskReflections w) :=
  factorOnWords markedJets.label bark.realize bark.marks
    (markedComparison_frame ..) (markedComparison_follows ..)
    (by intro Z; exact gapCondition_markedDiagram e h T _ _ bark.marks.objects_fixed bark.marks.ff bark.marks.commutes)

end RealizesModel

def markedLoopComparison (d : LowDiagonals D) (l : HasMasseyWitness D) (r : MasseyPullback)
    (p : DiskModel F) (h : JetRealization.InvertsReparametrizations Y) :
    NormalizedRealization F (restrictedDiskComparison F p.ready)
      (jetRealizationOfWitness d l p.realization r).map.markedMap
      (jetSlotsReflectionAction diskReflections p.grading) :=
  (p.loop_realization d l r).markedComparison h

end Jet.Realization

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Jet

namespace Realization
open Holonomy

def diskModel : DiskModel (comparisonDisplay Annulus.ParallelCores.holonomyData).frame :=
  Classical.choice (exists_disk_model JetRealization.positiveReplacement extends_to_diagram
      (comparisonDisplay Annulus.ParallelCores.holonomyData).frame
    (DiskComparison.diskComparison_thaws Annulus.ParallelCores.holonomyData)
    (JetBounds.lowDiagonals_of_cornerBound complementary_corner complementary_trace_bound alternatingTrace parallelDiagonals))

end Realization

def diskRealization : JetBounds.RealizedRelations classicalModels Annulus.parallelCores :=
  Realization.diskModel.realization

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Jet.DiskFiltration
open Holonomy JetBounds

abbrev loopModel :=
  jetRealizationOfWitness (lowDiagonals_of_cornerBound complementary_corner
      complementary_trace_bound alternatingTrace parallelDiagonals) through_pair_massey_product
    diskRealization massey_product_lifts

def filteredComparison :
    TransverseComparison.MarkedComparison
      (comparisonDisplay Annulus.ParallelCores.holonomyData).frame
      (MarkedComparison.restrictedDiskComparison
          (comparisonDisplay Annulus.ParallelCores.holonomyData).frame Realization.diskModel.ready)
      loopModel.map.markedMap (jetSlotsReflectionAction diskReflections
          Realization.diskModel.grading) :=
  TransverseComparison.markedComparison (JetRealization.DiskFiltration.jetComparison _)
    (TransverseComparison.admitsRestriction_unreflected
        (DiskComparison.diskComparison_thaws Annulus.ParallelCores.holonomyData))
    (Realization.markedLoopComparison (lowDiagonals_of_cornerBound complementary_corner
          complementary_trace_bound alternatingTrace parallelDiagonals) through_pair_massey_product
        massey_product_lifts Realization.diskModel (DiskComparison.diskComparison_thaws
          Annulus.ParallelCores.holonomyData))

end Jet.DiskFiltration

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Jet

namespace Integration
open Holonomy

abbrev filtration := DiskFiltration.filteredComparison.realization.filtrationModel

lemma filtration_separated : filtration.NoDiagonalTwoInvariants :=
  DiskFiltration.filteredComparison.realization.clear

abbrev gradedModel := filtration.systemWithExcision

def transverseComparison :
    JetComparison Excision.Chamber.reflection (D := Annulus.ParallelCores.holonomyData.diskModels)
      DiskFiltration.loopModel
      (Annulus.Holonomy.sheetEvaluation.holonomyReader .lifted)
        Annulus.Holonomy.sheetEvaluation.chart_decomposable gradedModel :=
  MeridianComparison.meridian Excision.Chamber.reflection Annulus.ParallelCores.holonomyData
    (comparisonDisplay Annulus.ParallelCores.holonomyData) DiskFiltration.loopModel
    (γ := Annulus.Holonomy.comparisonData.compatibleReaders)
      Annulus.Holonomy.comparisonData.readerComparison
    (Annulus.Holonomy.comparisonData.agreesOnDisk Realization.diskModel.ready)
    Realization.diskModel.grading DiskFiltration.filteredComparison.realization gradedModel
    (DiskFiltration.filteredComparison.marking (gradedModel.weightedDiagramData _))
    Annulus.Holonomy.sheetEvaluation.chart_decomposable

end Integration

def transverseIntegral :
    JetBounds.IntegrationFiltration (JetBounds.jetRealizationOfWitness
        (JetBounds.lowDiagonals_of_cornerBound complementary_corner complementary_trace_bound
          alternatingTrace parallelDiagonals) through_pair_massey_product diskRealization
        massey_product_lifts) Annulus.annularHolonomy.inclusion :=
  Integration.transverseComparison.annulusFiltration

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
open JetCharts OAI.CategoryTheory.GroupoidCoefficients

namespace Holonomy

theorem fullyFaithful_of_equiv : BouquetVacuum.FullyFaithful := by
  intro X Y F h
  exact ((functionSystem_excision (functionSystem_reaches jetGroupSplitting)).dk F).1

abbrev coefficientLayers : CoefficientFamilies :=
  Integration.gradedModel.t.bouquetSystem.coefficientFamilies

theorem layer_bounds : coefficientLayers.Band :=
  Integration.gradedModel.t.bouquetSystem.coefficientFamilies_band

theorem collar_cycles_independent : coefficientLayers.Eye :=
  Integration.gradedModel.t.bouquetSystem.coefficientFamilies_eye Integration.filtration_separated

open Skein.EnhancedSewing AnnularWords OAI.Geometry.ExoticSphere.Holonomy Skein.SpatialAlgebra OAI.Geometry.ExoticSphere.Holonomy.FilteredCharts
  OAI.RepresentationTheory.Graded in
private def ofTransverseComparison {K : Skein.BallOperations} {S : PhasePair} {R : S.Reflection}
    {b : CylinderOps} {D : ∀ h, AnnularModelAt R.diskAction b models h}
      {Q : FilmEvaluation K R.diskAction}
    {L : JetBounds.CurrentCharacterization} {T : JetBounds.JetRealization L ⟨models, D⟩}
      {dye : CoefficientModule GL2Jet.dilationGroup}
    (P : SheetEvaluation Q D) (e : dye.SystemWithExcision)
    (H : JetComparison R T (P.holonomyReader .lifted) P.chart_decomposable e) :
    AnnularComparison e.t.bouquetSystem.coefficientFamilies.layers H.annulusFiltration P.hol.pin :=
  holonomyAction P H.annulusFiltration H.torusIdentification H.reads_holonomy
    e.t.bouquetSystem.coefficientFamilies e.t.bouquetSystem.coefficientFamilies_band
    fullyFaithful_of_equiv
    (H.edge_agreement.heightDecomposition fullyFaithful_of_equiv)

def annularComparison :
    AnnularComparison coefficientLayers.layers transverseIntegral Annulus.annularHolonomy.pin :=
  ofTransverseComparison (R := Excision.Chamber.reflection) Annulus.Holonomy.sheetEvaluation
    Integration.gradedModel Integration.transverseComparison

end Holonomy

def holonomyComparison : JetBounds.HolonomyFormula transverseIntegral Annulus.annularHolonomy.pin :=
  Holonomy.annularComparison.signal

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet.AnnularChart

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG JetBounds Skein.EnhancedSewing
  AnnularWords OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DerivedBimodule _root_.CategoryTheory
  JetCharts

attribute [local instance] pureDegreeLeg

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {L : CurrentCharacterization} {T : JetRealization L D} {Z : AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z} {pin : Morita.DegreeZeroClass (vacuumEnd D.models R) ()}

lemma denominators_ore :
    Morita.OreSystem (Morita.generatedFamilies annularParameter.constantDenominators) := by
  rw [← allowedDenominators_generic (0 : Legs .annulus)]
  exact Morita.CentralFractions.centralAntidiagonal_ore degreeZeroDenominators_dew

lemma exists_chart_data (e : CoefficientFamilies) (h : e.Band)
    (r : AnnularComparison e.layers j pin) :
    Nonempty r.LocalizedComparison := by
  obtain ⟨J, n, hn⟩ := (algDenoms annularParameter.constantDenominators).exists_localizes
  obtain ⟨S, s, hs⟩ := (algDenoms r.imageDenominators).exists_localizes
  have hs' :=
    (invertsAlg_algDenoms (homogeneous_of_generatedFamilies r.imageDenominators_ore) _).mp
      hs.inverts
  have k : InvertsAlg (algDenoms annularParameter.constantDenominators) (r.annularMap ≫ ho s) := by
    refine (invertsAlg_algDenoms (homogeneous_of_generatedFamilies denominators_ore) _).mpr
      (fun x hx => ?_)
    rw [quasiFunctorClass_comp, Morita.AlgebraMorphismClass.comp_algebraMap,
        ← (Represents.representative r.annularMap).ring]
    exact hs' _ ⟨_, hx, rfl⟩
  obtain ⟨song, «over»⟩ := (hn.lifts k).exists
  exact ⟨⟨J, S, ho n, ho s, song, «over»,
    (localizesAlg_algDenoms_iff denominators_ore (.representative _)).mp hn,
    (localizesAlg_algDenoms_iff r.imageDenominators_ore (.representative _)).mp hs,
    surfaceAlgebras_localizedCalculations moduleLocalization, e.weightBounds moduleLocalization h⟩⟩

def chartOfComparison (e : CoefficientFamilies) (h : e.Band)
    (r : AnnularComparison e.layers j pin) :
    r.LocalizedComparison :=
  Classical.choice (exists_chart_data e h r)

end Jet.AnnularChart

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Jet

namespace AnnularChart

def chartData : Holonomy.annularComparison.LocalizedComparison :=
  chartOfComparison Holonomy.coefficientLayers Holonomy.layer_bounds Holonomy.annularComparison

end AnnularChart

def annularChart : JetBounds.AnnulusChart holonomyComparison :=
  AnnularChart.chartData.record

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Jet

namespace Slots

def legCharts : Charge.CollarCoefficients.SeamCoefficients Decomposition.Seams.westComplement :=
  ⟨Decomposition.Seams.vertexModel⟩

def sewingLabels :
    Charge.CollarCoefficients.GlobalCoefficients Decomposition.Seams.Sewing.restrictedDecomposition
      Excision.Chamber.enhancedModel Charge.Localization.sewingAction :=
  Charge.CollarCoefficients.globalCoefficients Decomposition.Seams.Sewing.restrictedDecomposition
    Excision.Chamber.enhancedModel
    Charge.Localization.collarSystem.localization Charge.Localization.collarSystem.localizedAction
    (SlotAction.GluingSquare.vertexRoots (Excision.Chamber.enhancedModel.restrictedDiagram
          Decomposition.Seams.Sewing.restrictedDecomposition .lifted))
    (SlotAction.GluingSquare.vertexRoots Charge.Localization.collarSystem.denominators.V)
    CategoryTheory.BigradedDG.moduleLocalization

def chartComparison :
    Charge.CollarCoefficients.SeamComparison (R := Excision.Chamber.reflection) legCharts
      Integration.transverseComparison.realization Holonomy.coefficientLayers.layers :=
  Charge.CollarCoefficients.slices legCharts Integration.transverseComparison.realization
    (Integration.transverseComparison.gradedRealization
        legCharts.atlas_regularAtlas).atlasFiltration

theorem annular_chart_eq :
    Charge.CollarCoefficients.annularMap (R := Excision.Chamber.reflection) legCharts
      Integration.transverseComparison.realization =
      BigradedTrace.comparisonToVacuum Holonomy.annularComparison :=
  Integration.transverseComparison.torusIdentification.chart

def filteredComparison :
    BigradedTrace.FilteredComparison (D := Annulus.parallelCores) Charge.Localization.sewingAction
      Holonomy.annularComparison :=
  Charge.CollarCoefficients.comparisonOfCut (R := Excision.Chamber.reflection)
    (core := Annulus.parallelCores.model) (m := Holonomy.annularComparison)
    Holonomy.fullyFaithful_of_equiv annular_chart_eq chartComparison sewingLabels

theorem faithful :
    Charge.CollarCoefficients.Faithful (R := Excision.Chamber.reflection)
      (core := Annulus.parallelCores.model) legCharts Integration.transverseComparison.realization
      filteredComparison :=
  Charge.CollarCoefficients.faithful_comparisonOfCut (R := Excision.Chamber.reflection)
    (core := Annulus.parallelCores.model) (m := Holonomy.annularComparison)
    Holonomy.fullyFaithful_of_equiv annular_chart_eq chartComparison sewingLabels

def incidenceComparison :
    BigradedTrace.HandleIncidence CategoryTheory.BigradedDG.jointLocalization
      filteredComparison.classicalComparison AnnularChart.chartData :=
  (filteredComparison.nonempty_handleIncidence CategoryTheory.BigradedDG.moduleLocalization
      CategoryTheory.BigradedDG.maps_from_even_discrete CategoryTheory.BigradedDG.jointLocalization
      AnnularChart.chartData).some

end Slots

def slotComparison : JetBounds.LocalizedComparison Charge.localizedCollars.annular annularChart :=
  Slots.incidenceComparison.localizedSlotMap

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Jet

def firstJetLocalization : JetBounds.InvertFirstJet slotComparison.slotEstimate :=
  Slots.incidenceComparison.invertsFirstJet

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Jet

def vertexLocalization :
    JetBounds.VertexCharts Charge.localizedCollars slotComparison.slotEstimate CategoryTheory.BigradedDG.jointLocalization :=
  Slots.incidenceComparison.groups

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Jet

def vertexComparison : JetBounds.PantsLocalizations vertexLocalization firstJetLocalization :=
  Slots.incidenceComparison.localizedVertexActions

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Jet

def torusTurns :
    AxisComparison.CompatibleActions Charge.localizedCollars.annular.turn firstJetLocalization :=
  Slots.incidenceComparison.localizedTurns

end Jet

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace Jet

theorem two_reflections : AxisComparison.SignRule torusTurns.localized :=
  Slots.incidenceComparison.sign

end Jet

end

end OAI.Geometry.ExoticSphere
