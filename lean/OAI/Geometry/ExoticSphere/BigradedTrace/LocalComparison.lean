import OAI.Geometry.ExoticSphere.BigradedTrace.ActionComparison
import OAI.Geometry.ExoticSphere.BigradedTrace.JointTensor
import OAI.Geometry.ExoticSphere.BigradedTrace.LocalizedCharts

/-!
Ordered leg maps reduce the comparison at each localized vertex to the slot calculation.
-/

/-! Vertex calculation after either localization. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
attribute [local irreducible] Morita.QuasiFunctor.compose

variable {r : HeightSplitting} {P : SeamDecomposition r}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories}
  {D : AnnularWords.AnnularModel R b} {L : CurrentCharacterization}
variable {pin : Morita.DegreeZeroClass (AnnularWords.vacuumEnd D.models R) ()}
  {F : CollarData H b pin P}
variable {T : JetRealization L D} {Z : AnnularWords.AnnulusInTorus D.models}
  {j : IntegrationFiltration T Z}
variable {c : SurfaceAlgebras} {a : c.Layers} {k : GenericLocalization F}
  {m : AnnularComparison a j pin}
attribute [local instance] pureDegreeLeg

structure LocalComparison (p : ClassicalComparison k m) (dia : Bool) where
  A : SignedColor → Morita.DGAlgebra
  labeledDiagram : LabeledDiagram A
  lift : DiagramMap k.raw labeledDiagram
  jetFactorization : SlotEstimate (A .band)
  annulusLocalization : AnnulusLocalization c dia jetFactorization
  vertex : VertexAlgebras
  chartComparison : ChartComparison (vertexFamily jetFactorization.classical vertex) labeledDiagram
  step : ComparisonSquare lift p.chartComparison chartComparison
  localizesComparison : LocalizesComparison (p.chartDenominators dia) step
  slot : step.classic .band = annulusLocalization.algebraMap
  represents : Represents (chartComparison.compare .band) jetFactorization.comparison

namespace LocalComparison

open MvPolynomial JetCharts.parameterAlgebra

attribute [local irreducible] Morita.tensorFamily Morita.tensorMapFamily Morita.includeFactor
variable {p : ClassicalComparison k m} {dia : Bool} (t : LocalComparison p dia)
variable (i : ExoticSphere.Incidence.Seam) (h : i.val < 6)
variable (u : Morita.JetLocalization t.jetFactorization.generators (seamDenominators i))

abbrev legOrder (p : ClassicalComparison k m) (i h) :=
  (flat (0 : Legs .annulus) (Decomposition.IncidentSlots i)).trans (p.order i h)

def parameterTensor :
    Morita.AlgebraCohomology (jets .pants) →ₐ[ℂ] Morita.AlgebraCohomology
      (Morita.tensorPower t.jetFactorization.parameters (Decomposition.IncidentSlots i)) :=
  parameterTensorMap (legOrder p i h) (fun _ => DerivedBimodule.representative
      t.annulusLocalization.parameterMap)

lemma parameterTensor_leg (l n) :
    t.parameterTensor i h ((jetCoordinate (p.order i h l)).coefficient n) =
      (Morita.includePowerFactor _ l).ring (t.jetFactorization.generators.coefficient n) := by
  rw [← t.annulusLocalization.jets, ← (Represents.representative _).ring]
  exact parameterTensorMap_x (legOrder p i h) (fun _ => DerivedBimodule.representative
      t.annulusLocalization.parameterMap) l 0 n

lemma parameterTensor_poly (x) :
    t.parameterTensor i h (base (rename (p.order i h) x)) = u.eval x := by
  suffices (t.parameterTensor i h).comp (base.comp (rename (p.order i h))) = u.eval from
    DFunLike.congr_fun this x
  refine algHom_ext (fun l => ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, base_X, u.at_var,
    Morita.JetEvaluation.constantTerm, t.parameterTensor_leg]

/-- Localization for joint leg variables. -/
abbrev localizedParameters := u.map.ring.comp (t.parameterTensor i h)

theorem localizes_localizedParameters :
    JetCharts.Localizes (degreeZeroDenominators (p.pantDenominators i h) dia)
      (t.localizedParameters i h u) := by
  refine localizes_parameterTensorMap_joint (legOrder p i h) _
    (fun _ => t.annulusLocalization.localizes_parameters)
    (fun _ _ hx => p.tight_pantDenominators i h (admissibleUnit_map _ hx)) ?_
  change Morita.IsLocalization (Morita.generatedFamilies ((t.parameterTensor i h).comp base ''
        (p.pantDenominators i h))) _
  have e :
      (t.parameterTensor i h).comp base '' (p.pantDenominators i h) =
        u.eval '' seamDenominators i := by
    rw [ClassicalComparison.pantDenominators, Set.image_image]
    exact Set.image_congr fun x _ => t.parameterTensor_poly i h u x
  rw [e]
  exact u.localization.isLocalization

lemma parameterTensor_grade (d x) (gx : Morita.Homogeneous d x.val) :
    Morita.Homogeneous d (t.parameterTensor i h x).val := by
  dsimp only [parameterTensor, parameterTensorMap, AlgHom.comp_apply]
  exact Morita.JetEvaluation.map_degree _ _ (tensorMap_gr _ gx)

lemma localizedParameters_grade (d x) (gx : Morita.Homogeneous d x.val) :
    Morita.Homogeneous d (t.localizedParameters i h u x).val := by
  dsimp only [localizedParameters, AlgHom.comp_apply]
  exact Morita.JetEvaluation.map_degree _ _ (t.parameterTensor_grade i h d x gx)

lemma exists_localizedParameters (z : Morita.AntidiagonalMorphismClassification) :
    ∃ F : Morita.AlgebraMorphism (jets .pants) u.target, F.ring = t.localizedParameters i h u :=
  (z (evenDiagonal _) u.commutativeAntidiagonal.vanishesBelow).2 _
    (t.localizedParameters_grade i h u)

def parameterLift (z : Morita.AntidiagonalMorphismClassification) :=
  (t.exists_localizedParameters i h u z).choose

lemma parameterLift_ring (z : Morita.AntidiagonalMorphismClassification) :
    (t.parameterLift i h u z).ring = t.localizedParameters i h u :=
  (t.exists_localizedParameters i h u z).choose_spec

abbrev classicalMap : DerivedHom (c.algebra .pants) (t.vertex i h) :=
  t.step.classic (.vertex i h)

abbrev collars :
    Morita.AlgebraMorphism (Morita.tensorPower t.jetFactorization.classical
        (Decomposition.IncidentSlots i)) (t.vertex i h) :=
  DerivedBimodule.representative (t.chartComparison.classic.join i h)

abbrev parameterMap :
    Morita.AlgebraMorphism (Morita.tensorPower t.jetFactorization.parameters
        (Decomposition.IncidentSlots i)) (t.vertex i h) :=
  (Morita.tensorPowerMap _ t.jetFactorization.holonomy).compose (t.collars i h)

theorem legInclusion_parameterMap (l) :
    (Morita.includePowerFactor _ l).algebraClass ≫ₜ (t.parameterMap i h).algebraClass =
      t.jetFactorization.holonomy.algebraClass ≫ₜ quasiFunctorClass
        (t.chartComparison.classic.leg i h l) := by
  rw [parameterMap, ofMorphism_comp, ← Morita.AlgebraMorphismClass.assoc, tensorPower_var, Morita.AlgebraMorphismClass.assoc,
    collars, Represents.representative]
  exact congrArg _ (t.chartComparison.classic.legInclusion_join i h l)

theorem parameterMap_leg (l n) :
    (t.parameterMap i h).ring ((Morita.includePowerFactor _ l).ring
        (t.jetFactorization.generators.coefficient n)) =
      homologyMap (t.classicalMap i h) ((c.legSeries .pants (p.order i h l)).coefficient n) := by
  have e := t.step.left.leg i h l
  change p.classic.leg i h l ≫ t.classicalMap i h =
    t.step.classic .band ≫ t.chartComparison.classic.leg i h l at e
  rw [t.slot] at e
  rw [← ofMorphism_algebraMap, ← ofMorphism_algebraMap (Morita.includePowerFactor ..),
    ← comp_algebraMap, t.legInclusion_parameterMap, comp_algebraMap, ofMorphism_algebraMap,
    t.annulusLocalization.jets_j, ← comp_algebraMap, ← quasiFunctorClass_comp, ← e,
    quasiFunctorClass_comp, comp_algebraMap]
  exact congrArg _ (p.leg i h l n)

theorem parameterMap_parameterTensor (x) :
    (t.parameterMap i h).ring (t.parameterTensor i h x) =
      homologyMap (t.classicalMap i h) ((c.parameterArrow .pants).ring x) := by
  suffices (t.parameterMap i h).ring.comp (t.parameterTensor i h) =
      (homologyMap (t.classicalMap i h)).comp (c.parameterArrow .pants).ring from DFunLike.congr_fun this x
  refine parameterAlgebra.hom_ext (fun j n => ?_)
  obtain ⟨l, rfl⟩ := (p.order i h).surjective j
  rw [AlgHom.comp_apply, t.parameterTensor_leg]
  exact t.parameterMap_leg i h l n

variable [HasOreLocalization]

theorem classicalMap_localizes :
    JetCharts.Localizes (c.degreeZeroDenominatorsC .pants (p.pantDenominators i h) dia)
      (homologyMap (t.classicalMap i h)) :=
  (t.localizesComparison.classic (.vertex i h)).localizes

theorem parameterMap_inverts :
    Morita.InvertsAll (Morita.generatedFamilies (u.eval '' seamDenominators i))
      (t.parameterMap i h) := by
  refine Morita.TensorFractions.inverts_generatedFamilies ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← t.parameterTensor_poly i h, t.parameterMap_parameterTensor]
  exact (t.classicalMap_localizes i h).inv _ ⟨_, Or.inl ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩

variable (fr : Morita.FractionCalculus)

def extendParameters :=
  fr.extendAlong u.localization.isLocalization (t.parameterMap i h) (t.parameterMap_inverts i h u)

theorem extendParameters_localizedParameters (x) :
    (t.extendParameters i h u fr).lift.ring (t.localizedParameters i h u x) =
      homologyMap (t.classicalMap i h) ((c.parameterArrow .pants).ring x) := by
  rw [localizedParameters, AlgHom.comp_apply, ← Morita.comp_algebraMap,
      Morita.algebraMap_eq_of_equivalent (t.extendParameters i h u fr).commutes,
    t.parameterMap_parameterTensor]

abbrev mixedTrace : Morita.AlgebraCohomology (t.vertex i h) :=
  (DerivedBimodule.representative (t.classicalMap i h)).ring c.mixedTrace

omit [HasOreLocalization] in
lemma b_homologyMap : t.mixedTrace i h = homologyMap (t.classicalMap i h) c.mixedTrace := by
  rw [mixedTrace, (Represents.representative _).ring]

theorem mixedTrace_sq :
    t.mixedTrace i h ^ 2 = (t.extendParameters i h u fr).lift.ring u.constantProduct := by
  have e : rename (p.order i h) (∏ j, X j) =
      (∏ j, X j : Morita.PolynomialRing (Legs .pants)) := by
    simp only [map_prod, rename_X]
    exact Equiv.prod_comp _ _
  rw [b_homologyMap, ← map_pow, m.compatible.b_square, ← t.extendParameters_localizedParameters i h
      u fr, localizedParameters,
    AlgHom.comp_apply, ← e, t.parameterTensor_poly i h u]
  rfl

variable (z : Morita.AntidiagonalMorphismClassification)

def square : c.LocalizationSquare .pants where
  denominators := degreeZeroDenominators (p.pantDenominators i h) dia
  contains := degreeZeroDenominators_mono (p.tight_pantDenominators i h) (by simp)
  parameters := u.target
  algebra := t.vertex i h
  parametersMap := t.parameterLift i h u z
  algebraMap := DerivedBimodule.representative (t.classicalMap i h)
  localizedMap := (t.extendParameters i h u fr).lift
  localizes_parameters := by
    apply Localizes.loc _ (Morita.CentralFractions.centralAntidiagonal_ore
        degreeZeroDenominators_dew)
    rw [parameterLift_ring]
    exact t.localizes_localizedParameters i h u
  localizes_algebra := (t.localizesComparison.classic (.vertex i h)).spec (.representative _)
  commutes x := by
    rw [parameterLift_ring, (Represents.representative _).ring]
    exact t.extendParameters_localizedParameters i h u fr x

abbrev actual :
    Morita.AlgebraMorphism (Morita.tensorPower (t.A .band) (Decomposition.IncidentSlots i))
      (t.A (SlotAction.vertex i)) :=
  DerivedBimodule.representative (t.chartComparison.actual.join i h)

abbrev vertexMap : Morita.AlgebraMorphism (t.vertex i h) (t.A (SlotAction.vertex i)) :=
  DerivedBimodule.representative (t.chartComparison.compare (.vertex i h))

omit [HasOreLocalization] in
theorem overC :
    Nonempty (((t.collars i h).compose (t.vertexMap i h)).MarkedIso
      ((Morita.tensorPowerMap _ t.jetFactorization.comparison).compose (t.actual i h))) := by
  apply ((Represents.representative _).comp (Represents.representative _)).path
  erw [t.chartComparison.map.joins i h]
  exact (tensorPowerMap_denotes _ t.represents).comp (.representative _)

omit [HasOreLocalization] in
theorem legInclusion_actual (l) :
    (Morita.includePowerFactor _ l).algebraClass ≫ₜ (t.actual i h).algebraClass =
      quasiFunctorClass (t.labeledDiagram.leg i trivial l) := by
  rw [actual, Represents.representative]
  apply (t.chartComparison.actual.legInclusion_join i h l).trans
  rw [t.chartComparison.derivedAgreement.leg, t.labeledDiagram.handleColors_leg]

variable (har : CompatibleFiltrations p) (s : m.LocalizedComparison)

include har s fr in
lemma filtration_exists : ∃ w : Morita.UnitFiltration (t.vertexMap i h), RelativeLayerBounds w :=
  let ⟨w, cost, _⟩ :=
    t.localizesComparison.filtration_exists fr har s (.vertex i h) (.representative _)
  ⟨w, cost⟩

def vertexComparison {leg : Decomposition.IncidentSlots i → Morita.AlgebraMorphism (t.A .band)
      (t.A (SlotAction.vertex i))}
    (den : ∀ l, Represents (t.labeledDiagram.leg i trivial l) (leg l)) :
    PantsChart t.jetFactorization u leg where
  coefficientRing := t.vertex i h
  parameterMap := (t.extendParameters i h u fr).lift
  mild := s.calculations.evenDiagonal (t.square i h u fr z) (by intro; contradiction)
  root := t.mixedTrace i h
  square := t.mixedTrace_sq i h u fr
  basis := s.calculations.pants (t.square i h u fr z)
  collars := t.collars i h
  actual := t.actual i h
  via l := by
    rw [← OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_eq, OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass.ofMorphism_comp, t.legInclusion_actual, den l]
  comparison := t.vertexMap i h
  overJ := ⟨(t.extendParameters i h u fr).commutes⟩
  overC := t.overC i h
  filtration := (t.filtration_exists i h fr har s).choose
  layer_bounds := (t.filtration_exists i h fr har s).choose_spec

omit [HasOreLocalization] in
theorem trace :
    (t.vertexMap i h).ring (t.mixedTrace i h) =
      homologyMap (t.lift.run (SlotAction.vertex i)) (homologyMap (p.map.run (.vertex i h)) c.mixedTrace) := by
  rw [vertexMap, (Represents.representative _).ring, b_homologyMap, ← homologyMap_comp]
  exact (congrArg (fun z => homologyMap z c.mixedTrace) (t.step.commutes (.vertex i h))).trans
    (homologyMap_comp ..)

end LocalComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
