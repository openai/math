import OAI.Geometry.ExoticSphere.BigradedTrace.ChartTransport
import OAI.Geometry.ExoticSphere.BigradedTrace.HandleIncidence
import OAI.Geometry.ExoticSphere.BigradedTrace.IncidenceSquare
import OAI.Geometry.ExoticSphere.BigradedTrace.LocalComparison

/-!
Localized slot and vertex comparisons assemble into the handle incidence estimates, including the
turn sign at the second localization.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.FilteredDG JetCharts OAI.CategoryTheory.DG.DerivedBimodule

attribute [local instance] hasCofModel_alg

variable [HasCofModel (PointedCat .graded)]

lemma filteredExtension_run (R : ComparisonData Unit) :
    FilteredExtension R.algebraComparison (fun i j => PointedCat.columnClass R.secondGraded
        (i+1, j)) := by
  rw [FilteredExtension, restrictionBimodule, scalarBimodule_principal, scalarBimodule_principal]
  exact R.columnClass_hasRefinement

lemma filteredExtension_layerChart {c : SurfaceAlgebras} {a : c.Layers} {s}
    (R : ComparisonData Unit) (b : LayerChart a s R.secondGraded)
    {A : Morita.DGAlgebra} (e : Ho.of R.totalAlgebra ≅ Ho.of A) :
    FilteredExtension (b.base.hom ≫ R.algebraComparison ≫ e.hom)
      (fun i j => (a.edge s i j).zeroMark) := by
  have h : DerivedBaseChange R.algebraComparison b.base.inv e.hom
      (b.base.hom ≫ R.algebraComparison ≫ e.hom) :=
    DerivedBaseChange.vert b.base.isIso_inv e.isIso_hom (b.base.inv_hom_id_assoc _).symm
  convert (filteredExtension_run R).bc h using 1
  ext i j
  rw [b.edge_columnClass, iso_adjointClass]
  simp

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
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

open OAI.CategoryTheory.FilteredDG
namespace FilteredComparison
variable (w : FilteredComparison k m)

theorem compatibleFiltrations : CompatibleFiltrations w.classicalComparison := by
  intro b
  change FilteredExtension (w.classicalComparison.map.run b) _
  rw [w.classicalComparison_run]
  exact filteredExtension_layerChart (w.run b) (w.layerChart b) (w.identifyTotal b)

end FilteredComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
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

variable {p : ClassicalComparison k m} {s : m.LocalizedComparison}

open AxisComparison
attribute [local instance] hasCofModel_alg

variable {f : VertexComparison p s} (g : LocalizedCharts f)
  (t : LocalizedComparison F.annular s.record)

namespace LocalizedCharts

abbrev annulusStep : DerivedHom s.S g.annulusAlgebra := g.step.classic .band

abbrev annulusMap : DerivedHom (c.algebra .annulus) g.annulusAlgebra :=
  g.comparisonSquare.classic .band

abbrev slotComparison : DerivedHom g.annulusAlgebra g.slotAlgebra := g.chartComparison.compare .band

abbrev localizeSlot : DerivedHom F.annular.algebra g.slotAlgebra := g.localizationMap.run .band

theorem slot : g.annulusMap = s.compatibleC ≫ g.annulusStep := by
  rw [annulusMap, comparisonSquare, ComparisonSquare.comp_classic, f.slot]

theorem annulusMap_localizesAt [HasOreLocalization] :
    LocalizesAt (c.algebraDenominators .annulus true) g.annulusMap :=
  g.localizes_comp.classic .band

theorem annulusStep_localizesAt :
    LocalizesAt {t.slotEstimate.holonomy.ring t.slotEstimate.generators.linearTerm}
      g.annulusStep := by
  rw [← f.firstJet_eq t]
  exact g.localizesComparison.classic .band

theorem annulusStep_wine' :
    LocalizesAt (homologyMap s.localizedMap '' {t.slotEstimate.generators.linearTerm})
      g.annulusStep := by
  rw [Set.image_singleton, homologyMap, ← (Represents.representative _).ring]
  exact g.annulusStep_localizesAt t

theorem localizeSlot_localizesAt : LocalizesAt {t.slotEstimate.first} g.localizeSlot := by
  rw [← f.jetImage_eq t]
  exact g.localizesAt .band

def slotLocalization [HasOreLocalization] : Morita.LocalizationAt {t.slotEstimate.first} :=
  ⟨g.slotAlgebra, DerivedBimodule.representative g.localizeSlot, (g.localizeSlot_localizesAt t).spec
      (.representative _)⟩

end LocalizedCharts

structure SecondLocalization where
  compatibleFiltrations : CompatibleFiltrations p
  represents : Represents (f.chartComparison.compare .band) t.comparison
  J : Morita.DGAlgebra
  parameterComparison : DerivedHom s.J J
  annulusComparison : DerivedHom J g.annulusAlgebra
  parameterComparison_localizesAt : LocalizesAt {t.slotEstimate.generators.linearTerm} parameterComparison
  seam : s.localizedMap ≫ g.annulusStep = parameterComparison ≫ annulusComparison

variable [HasOreLocalization]

theorem LocalizedCharts.secondLocalization (har : CompatibleFiltrations p)
    (den : Represents (f.chartComparison.compare .band) t.comparison) :
    Nonempty (SecondLocalization g t) := by
  have h : Morita.OreSystem (Morita.generatedFamilies {t.slotEstimate.generators.linearTerm}) := by
    apply Morita.CentralFractions.centralAntidiagonal_ore
    rintro x (rfl : x = _)
    exact t.slotEstimate.mild.centralAntidiagonal (t.slotEstimate.generators.degree 1)
  obtain ⟨J, shift, w⟩ := LocalizesAt.exists_of_ore h
  have inv :
      InvertsAlg (algDenoms {t.slotEstimate.generators.linearTerm}) (s.localizedMap ≫
          g.annulusStep) := by
    rw [invertsAlg_algDenoms w.gr]
    intro x hx
    rw [quasiFunctorClass_comp, Morita.AlgebraMorphismClass.comp_algebraMap]
    exact (g.annulusStep_wine' t).localizes.inv _ ⟨x, hx, rfl⟩
  obtain ⟨song, e⟩ := (w.localization.lifts inv).exists
  exact ⟨har, den, J, shift, song, w, e.symm⟩

namespace SecondLocalization
variable {g t} (o : SecondLocalization g t)

abbrev parameterLift : DerivedHom (jets .annulus) o.J := s.parametersMap ≫ o.parameterComparison

abbrev x : Morita.JetEvaluation o.J :=
  t.slotEstimate.generators.map (DerivedBimodule.representative o.parameterComparison)

lemma parameterLift_localizesAt :
    LocalizesAt (allowedDenominators (Legs .annulus) true) o.parameterLift := by
  have e : allowedDenominators (Legs .annulus) true =
      allowedDenominators (Legs .annulus) false ∪ {annularParameter.linearTerm} := by
    rw [allowedDenominators, degreeZeroDenominators_true, degreeZeroDenominators_false]
    congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩
      obtain rfl := Subsingleton.elim i 0
      exact Eq.refl _
    · rintro (rfl : x = annularParameter.linearTerm)
      exact ⟨0, rfl⟩
  rw [e, parameterLift]
  refine LocalizesAt.localizes_comp ?_ _ ?_ ?_
  · rw [allowedDenominators_generic (0 : Legs .annulus)]
    exact LocalizesAt.of_spec (.representative _) s.localizes_parameters
  · rw [← e]
    exact Morita.CentralFractions.centralAntidiagonal_ore degreeZeroDenominators_dew
  rw [Set.image_singleton, homologyMap, ← (Represents.representative _).ring]
  exact o.parameterComparison_localizesAt

omit [HasOreLocalization] in
lemma change (x) :
    (DerivedBimodule.representative g.annulusMap).ring x =
      (DerivedBimodule.representative g.annulusStep).ring
        ((DerivedBimodule.representative s.compatibleC).ring x) := by
  rw [g.slot, AnnularComparison.depict_seq]

def square : c.LocalizationSquare .annulus where
  denominators := allowedDenominators (Legs .annulus) true
  contains := degreeZeroDenominators_mono le_rfl (by decide)
  parameters := o.J
  algebra := g.annulusAlgebra
  parametersMap := DerivedBimodule.representative o.parameterLift
  algebraMap := DerivedBimodule.representative g.annulusMap
  localizedMap := DerivedBimodule.representative o.annulusComparison
  localizes_parameters := o.parameterLift_localizesAt.spec (.representative _)
  localizes_algebra := g.annulusMap_localizesAt.spec (.representative _)
  commutes x := by
    rw [change]
    rw [parameterLift, AnnularComparison.depict_seq, ← AnnularComparison.depict_seq, ← o.seam,
        AnnularComparison.depict_seq]
    exact congrArg _ (s.square.commutes x)

variable (fr : Morita.FractionCalculus)

def jetFactorization : SlotEstimate g.slotAlgebra where
  parameters := o.J
  classical := g.annulusAlgebra
  holonomy := DerivedBimodule.representative o.annulusComparison
  comparison := DerivedBimodule.representative g.slotComparison
  generators := o.x
  mild := o.square.evenDiagonal
  exteriorBasis := s.calculations.exteriorBasis o.square
  strict := g.localizes_comp.strict fr o.compatibleFiltrations s .band (.representative _)

def invertsFirstJet : InvertFirstJet t.slotEstimate where
  localizedSlot := g.slotLocalization t
  estimate := o.jetFactorization fr
  parameterMap := DerivedBimodule.representative o.parameterComparison
  classicalMap := DerivedBimodule.representative g.annulusStep
  locJ := o.parameterComparison_localizesAt.spec (.representative _)
  locC := (g.annulusStep_localizesAt t).spec (.representative _)
  parameterSquare :=
    (DerivedBimodule.DerivedBaseChange.localizesEnd_vert fr o.seam o.parameterComparison_localizesAt.localizes_homology (g.annulusStep_wine' t).localizes_homology).quasiFunctor_square
      (.representative _) (.representative _) (.representative _) (.representative _)
  comparisonSquare := (g.localizesComparison.bc fr .band).quasiFunctor_square o.represents (.representative _) (.representative _) (.representative _)
  preserves_basis := s.calculations.exteriorBasis_change s.square o.square _ (fun x => (change x).symm)
  params _ := rfl
  unit := by
    have h : IsUnit o.x.linearTerm :=
      (localizes (o.parameterComparison_localizesAt.spec (.representative _))).inv _
        (by exact Eq.refl _)
    exact h.map (o.jetFactorization fr).slotMap.ring
  preserves_inversion g ff _ := (LocalizationWitness.annulusLocalization t).crop.associated_up_to_unit g ff

def annulusLocalization : AnnulusLocalization c true (o.jetFactorization fr) where
  parameterMap := o.parameterLift
  algebraMap := g.annulusMap
  localizes_parameters := o.square.localizes_parameters
  localizes_algebra := o.square.localizes_algebra
  «over» x := by
    rw [← (Represents.representative _).ring, ← (Represents.representative g.annulusMap).ring]
    exact o.square.commutes x
  jets n := by
    rw [← (Represents.representative _).ring, parameterLift, AnnularComparison.depict_seq]
    rfl

lemma agreesOnBasis : (o.annulusLocalization fr).AgreesOnBasis s.calculations :=
  fun i => s.calculations.exteriorBasis_change o.square (o.annulusLocalization fr).square
    (AlgHom.id ℂ _) (fun _ => rfl) i

lemma witness : (o.annulusLocalization fr).TurnInvariance g.labeledDiagram.turnAction := by
  refine p.witness (k.localize.comp g.localizationMap) _ (fun x => ?_)
  change (DerivedBimodule.representative g.slotComparison).ring (homologyMap g.annulusMap x) =
    homologyMap _ (homologyMap (p.chartComparison.compare .band) x)
  rw [(Represents.representative _).ring, ← homologyMap_comp, ← homologyMap_comp]
  exact congrArg (fun y => homologyMap y x) (g.comparisonSquare.commutes .band)

def localizedTurns (b : Morita.AntidiagonalMorphismClassification) :
    CompatibleActions F.annular.turn (o.invertsFirstJet fr) where
  original := k.generic.turnAction.torusAction b _ (LocalizationWitness.fixed t p)
  localized := g.labeledDiagram.turnAction.torusAction b _ ((o.witness fr).fixed m.compatible)
  base_turn u := (Represents.representative _).path (k.turn u)
  localize_commutes u :=
    ((Represents.representative (g.localizationMap.run .band)).comp (Represents.representative (g.labeledDiagram.turn u))).path (by
      rw [← g.localizationMap.turn]
      exact (Represents.representative _).comp (Represents.representative _))

lemma sign (b : Morita.AntidiagonalMorphismClassification) :
    SignRule (o.localizedTurns fr b).localized :=
  (o.witness fr).rule m.compatible s.calculations (o.agreesOnBasis fr) b

end SecondLocalization
end BigradedTrace

end

end OAI.Geometry.ExoticSphere

/-! Simultaneous assembly of collar data. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open JetCharts JetBounds OAI.CategoryTheory.DG.DerivedBimodule
open Incidence Decomposition Skein.EnhancedSewing Charge.Collar SlotAction
open scoped OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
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

variable {p : ClassicalComparison k m} {s : m.LocalizedComparison}

attribute [local instance] hasCofModel_alg

section
variable {σ : Bool} {v : Set Incidence.Seam} {A B : VertexColor σ v → Morita.DGAlgebra}

def LabeledDiagram.relabelTargets (x : LabeledDiagram A) (e : ∀ a, A a = B a) :
    LabeledDiagram B where
  diagram := x.diagram
  segal := x.segal
  label a := (e a) ▸ x.label a
  iso a := by
    obtain rfl : A = B := funext e
    exact x.iso a

theorem DerivedAgreement.relabelTargets {x y : LabeledDiagram A} (h : DerivedAgreement x y)
    (e : ∀ a, A a = B a) :
    DerivedAgreement (x.relabelTargets e) (y.relabelTargets e) := by
  obtain rfl : A = B := funext e
  exact h

end

section
variable {A B : HandleColors → Morita.DGAlgebra}

theorem LabeledDiagram.relabelTargets_join (x : LabeledDiagram A) (e : ∀ a, A a = B a) (i hi) :
    (x.relabelTargets e).join i hi =
      ((e .band) ▸ ((e (.vertex i hi)) ▸ x.join i hi)) := by
  obtain rfl : A = B := funext e
  rfl

end

namespace LocalizedCharts
variable {f : VertexComparison p s} (g : LocalizedCharts f)
  (t : LocalizedComparison F.annular s.record)

lemma flood_localizesAt (i) :
    LocalizesAt (Set.range fun l => ((F.v i).leg l).ring t.slotEstimate.first)
      (g.localizationMap.run (.vertex i trivial)) := by
  rw [← f.jetImage_eq t,
    show (fun l => ((F.v i).leg l).ring f.jetImage) =
        (fun l => homologyMap (k.generic.leg i trivial l) f.jetImage) from
      funext (fun l => DFunLike.congr_fun (k.leg i l).ring _)]
  exact g.localizesAt (.vertex i trivial)

variable [HasOreLocalization]

def vertexLocalization (i) :
    Morita.LocalizationAt (Set.range fun l => ((F.v i).leg l).ring t.slotEstimate.first) :=
  ⟨g.vertexFamily i, DerivedBimodule.representative _, (g.flood_localizesAt t i).spec
      (.representative _)⟩

lemma via (i l) :
    Nonempty (((g.slotLocalization t).map.compose (DerivedBimodule.representative
            (g.labeledDiagram.leg i trivial l))).MarkedIso
      (((F.v i).leg l).compose (g.vertexLocalization t i).map)) := by
  apply ((Represents.representative (g.localizationMap.run .band)).comp
      (.representative (g.labeledDiagram.leg i trivial l))).path
  rw [← g.localizationMap.leg]
  exact (k.leg i l).comp (.representative _)

end LocalizedCharts

namespace SecondLocalization

variable {f : VertexComparison p s} {g : LocalizedCharts f}
  {t : LocalizedComparison F.annular s.record}
variable (o : SecondLocalization g t)

def genericComparison : LocalComparison p false where
  A := genericTargets F
  labeledDiagram := k.generic
  lift := k.localize
  jetFactorization := t.slotEstimate
  annulusLocalization := LocalizationWitness.annulusLocalization t
  vertex := f.vertex
  chartComparison := f.chartComparison
  step := f.step
  localizesComparison := f.localizesComparison
  slot := f.slot
  represents := o.represents

variable [HasOreLocalization] (fr : Morita.FractionCalculus)

def firstJetComparison : LocalComparison p true where
  A := slotAndVertices g.slotAlgebra g.vertexFamily
  labeledDiagram := g.labeledDiagram
  lift := k.localize.comp g.localizationMap
  jetFactorization := o.jetFactorization fr
  annulusLocalization := o.annulusLocalization fr
  vertex := g.vertex
  chartComparison := g.chartComparison
  step := g.comparisonSquare
  localizesComparison := g.localizes_comp
  slot := rfl
  represents := .representative _

lemma mixedTrace (i h) :
    (DerivedBimodule.representative (g.step.classic (.vertex i h))).ring
      (o.genericComparison.mixedTrace i h) =
      (o.firstJetComparison fr).mixedTrace i h := by
  rw [LocalComparison.b_homologyMap, LocalComparison.b_homologyMap,
      (Represents.representative _).ring]
  change homologyMap _ (homologyMap (f.step.classic _) _) = homologyMap
    (g.comparisonSquare.classic _) _
  rw [LocalizedCharts.comparisonSquare, ComparisonSquare.comp_classic, homologyMap_comp]

variable (z : Morita.AntidiagonalMorphismClassification) (l : Morita.JetLocalizations)

def groups : VertexCharts F t.slotEstimate l :=
  fun i h => o.genericComparison.vertexComparison i h _ fr z o.compatibleFiltrations s (k.leg i)

def localizedVertexActions : PantsLocalizations (o.groups fr z l) (o.invertsFirstJet fr) where
  localizedVertex := g.vertexLocalization t
  leg i j := DerivedBimodule.representative (g.labeledDiagram.leg i trivial j)
  via := g.via t
  chart i h := (o.firstJetComparison fr).vertexComparison i h _ fr z o.compatibleFiltrations s (fun _ => .representative _)
  raise i h := DerivedBimodule.representative (g.step.classic (.vertex i h))
  changeS i h := (g.localizesComparison.bc fr (.vertex i h)).quasiFunctor_square
    (.representative _) (.representative _) (.representative _) (.representative _)
  equal := o.mixedTrace fr

theorem furtherLocalization_targets (a) :
    slotAndVertices g.slotAlgebra g.vertexFamily a = localizedTargets (o.localizedVertexActions fr z l) a := by cases a <;> rfl

theorem classic_targets (a) :
    vertexFamily g.annulusAlgebra g.vertex a = classicTargets (o.localizedVertexActions fr z l) a := by cases a <;> rfl

theorem actual_targets (a) :
    RestrictColors (slotAndVertices g.slotAlgebra g.vertexFamily) a =
      RestrictColors (localizedTargets (o.localizedVertexActions fr z l)) a :=
  o.furtherLocalization_targets fr z l _

def furtherLocalization :
    FurtherLocalization k (o.localizedVertexActions fr z l) (o.localizedTurns fr z) where
  labeledDiagram := g.labeledDiagram.relabelTargets (o.furtherLocalization_targets fr z l)
  localize := ⟨g.localizationMap.f⟩
  slot := .representative _
  vertex _ := .representative _
  turn _ := .representative _
  leg _ _ := .representative _

def pair : ActionComparison (o.furtherLocalization fr z l) where
  classic := g.chartComparison.classic.relabelTargets (o.classic_targets fr z l)
  actual := g.chartComparison.actual.relabelTargets (o.actual_targets fr z l)
  derivedAgreement := g.chartComparison.derivedAgreement.relabelTargets (o.actual_targets fr z l)
  map := ⟨g.chartComparison.map.f⟩
  c := .representative _
  represents_vertexMap _ _ := .representative _
  join_classic i h := by
    rw [LabeledDiagram.relabelTargets_join]
    exact Represents.representative (g.chartComparison.classic.join i h)
  join_actual i h := by
    rw [LabeledDiagram.relabelTargets_join]
    exact Represents.representative (g.chartComparison.actual.join i h)

def handleEstimates : HandleEstimates l p s where
  localizedSlotMap := t
  invertsFirstJet := o.invertsFirstJet fr
  groups := o.groups fr z l
  localizedVertexActions := o.localizedVertexActions fr z l
  localizedTurns := o.localizedTurns fr z
  sign := o.sign fr z
  furtherLocalization := o.furtherLocalization fr z l
  pair := o.pair fr z l
  trace i h := by
    rw [(k.vertex i).ring]
    exact (o.genericComparison.trace i h).symm

end SecondLocalization

namespace FilteredComparison

open OAI.CategoryTheory.FilteredDG

theorem nonempty_handleIncidence [HasOreLocalization] [HasCofModel (PointedCat .graded)]
    (w : FilteredComparison k m) (fr : Morita.FractionCalculus)
      (z : Morita.AntidiagonalMorphismClassification) (l : Morita.JetLocalizations)
      (s : m.LocalizedComparison) :
    Nonempty (HandleIncidence l w.classicalComparison s) := by
  obtain ⟨f⟩ := w.classicalComparison.nonempty_vertexComparison s
  obtain ⟨t, den⟩ := f.localizedSlotMap fr w.compatibleFiltrations
  obtain ⟨g⟩ := f.localizedCharts t
  obtain ⟨o⟩ := g.secondLocalization t w.compatibleFiltrations den
  exact ⟨o.handleEstimates fr z l, w.incidenceSquare g.comparisonSquare fr g.localizes_comp⟩

end FilteredComparison
end BigradedTrace

end

end OAI.Geometry.ExoticSphere
