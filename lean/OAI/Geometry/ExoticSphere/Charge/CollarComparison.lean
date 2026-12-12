import OAI.Geometry.ExoticSphere.BigradedTrace.FilteredComparison
import OAI.Geometry.ExoticSphere.Charge.GlobalCoefficients
import OAI.Geometry.ExoticSphere.Charge.LiftedSpans
import OAI.Geometry.ExoticSphere.Holonomy.FilteredAtlas

/-!
Local comparisons on regular seams assemble into a faithful comparison on the collar.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.CollarCoefficients

open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Holonomy Holonomy.FilteredCharts Transport
  OAI.CategoryTheory.GroupoidCoefficients
open Decomposition BigradedTrace CollarSlots SlotAction Skein.EnhancedSewing JetCharts
  OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open Incidence
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

attribute [local instance] DGCat.relativeDK has_initial_nullary

local instance : HasInitialNullary (TermContext HandleColors) := LinearGrammar.hasInitialNullary

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}
variable (W : SlotAtlas O) (P : SeamCoefficients O)

abbrev label (c : HandleColors) : P.atlas.withDisk.Label := P.atlas.send c

abbrev atlasCategoryPoint (c : HandleColors) :=
  AtlasContexts.singleContext P.atlas.withDisk (label P c)

lemma exists_seamEmbedding (i : Incidence.Seam) (hi : i ∈ ChosenSeams) (l : BigradedTrace.IncidentSlots i) :
    ∃ (a : singletonSite W .band ⟶ singletonSite W (.vertex i hi)) (f : DirectEmbedding torus
        (P.surface (.vertex i hi))),
      Active a ∧
      annularLoopBasis.Along (P.rotationAction (.vertex i hi)) f (P.legs i hi l) ∧
      (atlasFunctor W P).map a = AtlasContexts.unaryPlacement (label P .band)
        (label P (.vertex i hi)) f ∧
      (forget W).map a = legOp false ChosenSeams i hi l := by
  obtain ⟨a, f, ⟨e, k, bond⟩, m⟩ := exists_seam_leg_embedding W P i hi l
  refine ⟨a, f, ?_, m, ?_, e⟩
  · intro j
    apply ((tight_forget W).mem_live_map a j).mp
    rw [e]
    exact leg_active _ _ i hi l _
  · exact AtlasContexts.PlacementMorphism.ext_move k (fun n => (bond n).choose)
      (fun n => (bond n).choose_spec)

abbrev forgetLabels :=
  Grothendieck.splitPrismAction (IndexedSubstitution.indexedCat (Skein.Collar.PullbackColor
        (chamberRename W)))

attribute [local instance low] ConstantIndex.indexedSubstitution

lemma forgets_labels :
    LocalDescent (CollarCoefficients.forgetLabels W) (SplitPrismAction.constant _) (forget W) := by
  rw [forget, TermContext.normalization_eq_id]
  exact (Skein.Collar.PullbackColor.scrub (chamberRename W)).localDescent.comp
    (ConstantIndex.localDescent (TermContext.uniqueNullary _))

lemma commutes :
    (CollarCoefficients.forgetLabels W).activeCat.Commutes (contextEnvironment P.atlas.withDisk)
      (atlasFunctorContextMap W P).activeCat :=
  SplitPrismAction.commutes_activeCat (toAtlas W P).change.commutes_prismAction _

variable {S : Skein.SpatialAlgebra.PhasePair} {R : S.Reflection}

open OAI.CategoryTheory.DG.SplitDiagram

abbrev chargeSlot (l : Holonomy.FilteredComparison (atlasRoots P S)) (c : HandleColors) :=
  derivedEval (atlasCategoryPoint P c) l.endComparison ≫ derivedEval (atlasCategoryPoint P c)
    l.ray ≫
    ho (cylinderDiagram.evaluationOnEnd S .lifted (P.regularAtlas c))

open Collar

abbrev derivedCoefficient (Q : Realization R.diskAction) (c : HandleColors) :
    DerivedHom (surfaceAlgebras.algebra (BigradedTrace.shape c))
      (FilteredCharts.cylinderVacuumEnd R.diskAction (P.surface c)) :=
  Q.chart (P.regularAtlas c) (P.rotationAction c)

structure SeamComparison (Q : Realization R.diskAction) (a : surfaceAlgebras.Layers) where
  comparison : Holonomy.FilteredComparison (atlasRoots P S)
  chart (c : HandleColors) : LayerChart a (BigradedTrace.shape c) (comparison.secondGrPointing.pointedFiltered.obj (atlasCategoryPoint P c))
  leg (i : Incidence.Seam) (hi : i ∈ ChosenSeams) (j : Legs .pants) (f : DirectEmbedding torus (P.surface (.vertex i hi))) :
    annularLoopBasis.Along (P.rotationAction (.vertex i hi)) f j →
      (chart .band).CollarCompatibility (chart (.vertex i hi)) j
        (ho (comparison.secondGrPointing.pointedFiltered.map (AtlasContexts.active_unaryPlacement (label P .band) (label P (.vertex i hi)) f)))
  chart_chargeSlot_eq_coefficient (c : HandleColors) : DerivedBimodule.quasiFunctorClass ((chart c).base.hom ≫ chargeSlot P comparison c) =
    DerivedBimodule.quasiFunctorClass (derivedCoefficient P Q c)

def slices (Q : Realization R.diskAction) {a : surfaceAlgebras.Layers}
    (d : Q.AtlasFiltration a P.atlas_regularAtlas.withDisk) :
    SeamComparison P Q a where
  comparison := d.filteredComparison
  chart c := d.comparison (label P c) (P.rotationAction c)
  leg i hi j f := d.edge_comparison (label P .band) (label P (.vertex i hi)) annularLoopBasis (P.rotationAction _) j f
  chart_chargeSlot_eq_coefficient c := by
    erw [chargeSlot, cylinderDiagram.evaluationOnEnd_eq, ho_id]
    erw [_root_.CategoryTheory.Category.comp_id]
    exact congrArg DerivedBimodule.quasiFunctorClass (d.comparison_eq_chart (label P c)
        (P.rotationAction c))

variable {H : Morita.PerfectHulls} {b : CylinderOps}
  {s : Morita.DegreeZeroClass (AnnularWords.vacuumEnd AnnularWords.models R.diskAction) ()}
  {F : CollarData H b s p}
  {M : Skein.Collar.EquivariantModel R}
  {k : GenericLocalization F}

namespace Crossing

variable {W} {P} {l : Holonomy.FilteredComparison (atlasRoots P S)}
  {globalCoeffs : GlobalCoefficients W M k}

abbrev ComparisonData (l : Holonomy.FilteredComparison (atlasRoots P S))
    (globalCoeffs : GlobalCoefficients W M k) :=
  Transport.ComparisonLift (atlasFunctorContextMap W P) (forgetContextMap W)
    (markedSpan l) (globalCoeffs.z.pull scaleContextMap)
    (changeBasis (atlasRoots P S) (globalCoeffs.z.pull scaleContextMap) (compare W P M))

def acrossComparison (l : Holonomy.FilteredComparison (atlasRoots P S))
    (globalCoeffs : GlobalCoefficients W M k) :
    Transport.LiftedComparison (atlasFunctorContextMap W P) (forgetContextMap W)
      (markedSpan l) (globalCoeffs.z.pull scaleContextMap) (compare W P M) :=
  (nonempty_liftedComparison (forgets_labels W) (commutes W P) l _ (compare W P M)
      (compare_iso W P M)).some

def ofSeamData (l : Holonomy.FilteredComparison (atlasRoots P S))
    (globalCoeffs : GlobalCoefficients W M k) :
    ComparisonData l globalCoeffs :=
  (acrossComparison l globalCoeffs).comparisonLift

variable (d : ComparisonData l globalCoeffs)

abbrev comparisonAt (c : HandleColors) :
    Ho.of (l.secondGrPointing.pointedFiltered.obj (atlasCategoryPoint P c)) ≅ Ho.of
      (d.span.secondGraded.obj ctx⟦c⟧) :=
  d.componentIso (singletonSite W c)

theorem along (i : Incidence.Seam) (hi : i ∈ ChosenSeams) (j : BigradedTrace.IncidentSlots i) :
    ∃ f : DirectEmbedding torus (P.surface (.vertex i hi)),
      annularLoopBasis.Along (P.rotationAction (.vertex i hi)) f (P.legs i hi j) ∧
      ho (l.secondGrPointing.pointedFiltered.map (AtlasContexts.active_unaryPlacement
            (label P .band) (label P (.vertex i hi)) f)) ≫
        (comparisonAt d (.vertex i hi)).hom =
        (comparisonAt d .band).hom ≫ ho (d.span.secondGraded.map (leg_active _ _ i hi j)) := by
  obtain ⟨a, f, ha, m, e, k⟩ := exists_seamEmbedding W P i hi j
  refine ⟨f, m, ?_⟩
  have eq := d.step ha
  simp only [e, k] at eq
  exact eq

abbrev rebased (globalCoeffs : GlobalCoefficients W M k) (c : HandleColors) :=
  changeBasis (p := atlasFunctorContextMap W P) (q := forgetContextMap W)
    (atlasRoots P S) (globalCoeffs.z.pull scaleContextMap) (compare W P M) (singletonSite W c)

lemma rebased_eq (globalCoeffs : GlobalCoefficients W M k) (c : HandleColors) :
    rebased (P := P) globalCoeffs c =
      ho (cylinderDiagram.evaluationOnEnd S .lifted (P.regularAtlas c)) ≫ chargeMap W M globalCoeffs.z c :=
  (compatibility_charge W P M globalCoeffs.z c :)

abbrev coefficientIso : Ho.of d.span.totalAlgebra ≅ Ho.of k.raw.restrictHandles.diagram :=
  d.totalIso ≪≫ globalCoeffs.gauge

abbrev route (c : HandleColors) :=
  (d.span.evaluate ctx⟦c⟧).algebraComparison ≫ derivedEval ctx⟦c⟧ (coefficientIso d).hom ≫
    k.raw.restrictHandles.label c

lemma componentComparison_slot (l : Holonomy.FilteredComparison (atlasRoots P S))
    (c : HandleColors) :
    componentComparison (markedSpan l) (atlasCategoryPoint P c) =
      derivedEval (atlasCategoryPoint P c) l.endComparison ≫ derivedEval
        (atlasCategoryPoint P c) l.ray :=
  rfl

private lemma comp_eq {C : Type*} [Category* C] {A B C₁ D E G H I J : C}
    (x : A ⟶ B) (y : B ⟶ C₁) (u : C₁ ⟶ D) (v : D ⟶ E) (w : E ⟶ G)
    (a : A ⟶ H) (b : H ⟶ I) (sealX : I ⟶ J)
    (bill : I ⟶ D) (glow : J ⟶ D) (sell : J ⟶ G)
    (h : x ≫ y ≫ u = (a ≫ b) ≫ bill)
    (r : bill = sealX ≫ glow)
    (f : glow ≫ v ≫ w = sell) :
    x ≫ y ≫ (u ≫ v) ≫ w = (a ≫ b ≫ sealX) ≫ sell := by
  rw [_root_.CategoryTheory.Category.assoc, ← _root_.CategoryTheory.Category.assoc y,
      ← _root_.CategoryTheory.Category.assoc, h, _root_.CategoryTheory.Category.assoc,
      _root_.CategoryTheory.Category.assoc, r, _root_.CategoryTheory.Category.assoc, f,
      _root_.CategoryTheory.Category.assoc, _root_.CategoryTheory.Category.assoc]

theorem route_eq (c : HandleColors) :
    CategoryTheory.FilteredDG.PointedCat.homotopical_weightZero.map (comparisonAt d c).hom ≫
      route d c =
      chargeSlot P l c ≫ coefficientMap O F c := by
  have mid :
      CategoryTheory.FilteredDG.PointedCat.homotopical_weightZero.map (comparisonAt d c).hom ≫
        (d.span.evaluate ctx⟦c⟧).algebraComparison ≫ derivedEval ctx⟦c⟧ d.totalIso.hom =
        componentComparison (markedSpan l) (atlasCategoryPoint P c) ≫ rebased (P := P) globalCoeffs c :=
    d.compatibility (singletonSite W c)

  rw [componentComparison_slot] at mid
  rw [route, coefficientIso, Iso.trans_hom, HoAction.comp, chargeSlot]
  exact comp_eq _ _ _ _ _ _ _ _ _ _ _ mid (rebased_eq globalCoeffs c)
    (globalCoeffs.coefficientAt c)

end Crossing

open Crossing

variable {W} {P} {Q : Realization R.diskAction} {a : surfaceAlgebras.Layers}
  (u : SeamComparison P Q a)
  {globalCoeffs : GlobalCoefficients W M k} (d : ComparisonData u.comparison globalCoeffs)

abbrev transportAt (c : HandleColors) :=
  (u.chart c).transport (comparisonAt d c)

lemma restriction_compatible (i : Incidence.Seam) (hi : i ∈ ChosenSeams) (j : BigradedTrace.IncidentSlots i) :
    (transportAt u d .band).CollarCompatibility (transportAt u d (.vertex i hi)) (P.legs i hi j)
      (ho (d.span.secondGraded.map (leg_active _ _ i hi j))) := by
  obtain ⟨f, m, e⟩ := along d i hi j
  exact (u.leg _ _ _ _ m).transport _ _ e

lemma charges (c : HandleColors) :
    DerivedBimodule.quasiFunctorClass ((transportAt u d c).base.hom ≫ route d c) =
      DerivedBimodule.quasiFunctorClass (derivedCoefficient P Q c ≫ coefficientMap O F c) := by
  rw [transportAt, LayerChart.transport_base, _root_.CategoryTheory.Category.assoc, route_eq,
      ← _root_.CategoryTheory.Category.assoc, DerivedBimodule.quasiFunctorClass_comp, u.chart_chargeSlot_eq_coefficient,
    ← DerivedBimodule.quasiFunctorClass_comp]

section
variable (P Q globalCoeffs)
variable (σ : BouquetVacuum.FullyFaithful)

abbrev annularMap := DerivedBimodule.quasiFunctorClass (derivedCoefficient P Q .band)

include σ globalCoeffs

lemma invariant_shear (n : ℤ) (x) :
    (DerivedBimodule.quasiFunctorClass (k.raw.turn (BigradedTrace.shear n))).algebraMap
      ((annularMap P Q).algebraMap x) =
      (annularMap P Q).algebraMap x := by
  obtain ⟨f, e, h⟩ := map_shear F n
  rw [← (globalCoeffs.turn _).ring]
  erw [e]
  exact Q.ring_allowFlip_false σ (P.regularAtlas .band) annularLoopBasis f h x

lemma invariant_flipSecond (x) :
    (DerivedBimodule.quasiFunctorClass (k.raw.turn (AxisComparison.secondReflection 0))).algebraMap
      ((annularMap P Q).algebraMap x) =
      (annularMap P Q).algebraMap (surfaceAlgebras.rev.ring x) := by
  rw [← (globalCoeffs.turn _).ring]
  erw [map_flipSecond F]
  exact Q.ring_allowFlip_true σ (P.regularAtlas .band) annularLoopBasis annularRotation
    allowFlip_annularRotation x

lemma intertwines_flipFirst : ∃ z, ∀ x,
    (DerivedBimodule.quasiFunctorClass (k.raw.turn (AxisComparison.firstReflection 0))).algebraMap
      ((annularMap P Q).algebraMap x) =
      (annularMap P Q).algebraMap ((surfaceAlgebras.scaling z).ring x) := by
  rw [← (globalCoeffs.turn _).ring]
  erw [map_flipFirst F]
  exact Q.ring_annulusReflection σ (P.regularAtlas .band)

end

open JetBounds

variable {core : ∀ h, AnnularWords.AnnularModelAt R.diskAction b AnnularWords.models h}
  {L : CurrentCharacterization} {T : JetRealization L ⟨AnnularWords.models, core⟩}
  {Z : AnnularWords.AnnulusInTorus AnnularWords.models} {j : IntegrationFiltration T Z}
  {m : AnnularComparison a j s}

def Faithful (P : SeamCoefficients O) (Q : Realization R.diskAction)
    (w : BigradedTrace.FilteredComparison (D := ⟨AnnularWords.models, core⟩) k m) :
    Prop :=
  w.order = P.legs ∧
  ∀ (i : Incidence.Seam) (hi : i ∈ ChosenSeams), DerivedBimodule.quasiFunctorClass
    (w.realization (.vertex i hi)) = DerivedBimodule.quasiFunctorClass
    (derivedCoefficient P Q (.vertex i hi))

def collarComparison (σ : BouquetVacuum.FullyFaithful) (pay : annularMap P Q =
      comparisonToVacuum m) :
    BigradedTrace.FilteredComparison (D := ⟨AnnularWords.models, core⟩) k m where
  ribbon := d.span
  segal1 := d.segal₁
  segal2 := d.segal₂
  handleDiagramIso := coefficientIso d
  layerChart := transportAt u d
  order := P.legs
  leg := restriction_compatible u d
  slot_agreement := by
    rw [← pay]
    refine (charges u d .band).trans ?_
    exact congrArg DerivedBimodule.quasiFunctorClass (_root_.CategoryTheory.Category.comp_id _)
  sheared n x := by
    rw [← pay]
    exact invariant_shear P Q globalCoeffs σ n x
  horizontalFlip x := by
    rw [← pay]
    exact invariant_flipSecond P Q globalCoeffs σ x
  verticalFlip := by
    rw [← pay]
    exact intertwines_flipFirst P Q globalCoeffs σ

lemma faithful_collarComparison (σ : BouquetVacuum.FullyFaithful)
    (pay : annularMap P Q = comparisonToVacuum m) :
    Faithful P Q (collarComparison u d σ pay) :=
  ⟨rfl, fun i hi =>
    (charges u d (.vertex i hi)).trans (congrArg DerivedBimodule.quasiFunctorClass (_root_.CategoryTheory.Category.comp_id _))⟩

def comparisonOfCut (σ : BouquetVacuum.FullyFaithful) (pay : annularMap P Q = comparisonToVacuum m)
    (u : SeamComparison P Q a) (globalCoeffs : GlobalCoefficients W M k) :
    BigradedTrace.FilteredComparison (D := ⟨AnnularWords.models, core⟩) k m :=
  collarComparison u (ofSeamData u.comparison globalCoeffs) σ pay

lemma faithful_comparisonOfCut (σ : BouquetVacuum.FullyFaithful)
    (pay : annularMap P Q = comparisonToVacuum m)
    (u : SeamComparison P Q a) (globalCoeffs : GlobalCoefficients W M k) :
    Faithful P Q (comparisonOfCut σ pay u globalCoeffs) :=
  faithful_collarComparison u (ofSeamData u.comparison globalCoeffs) σ pay

end Charge.CollarCoefficients

end

end OAI.Geometry.ExoticSphere
