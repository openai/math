import OAI.Geometry.ExoticSphere.Charge.CollarAction
import OAI.Geometry.ExoticSphere.Charge.MatchingAction
import OAI.Geometry.ExoticSphere.JetBounds.Annulus

/-!
Localized slot bounds pass through the pair of pants and vertex calculations to the handle chart.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp
set_option genInjectivity false

structure SlotEstimate (E : Morita.DGAlgebra) where
  parameters : Morita.DGAlgebra
  classical : Morita.DGAlgebra
  holonomy : Morita.AlgebraMorphism parameters classical
  comparison : Morita.AlgebraMorphism classical E
  generators : Morita.JetEvaluation parameters
  mild : Morita.CommutativeAntidiagonal parameters
  exteriorBasis : JetBounds.ExteriorBasis holonomy
  strict : Morita.LeftStrict comparison

namespace SlotEstimate
variable {E : Morita.DGAlgebra} (r : SlotEstimate E)

def slotMap : Morita.AlgebraMorphism r.parameters E := r.holonomy.compose r.comparison

def localizedSlots : Morita.JetEvaluation E := r.generators.map r.slotMap

abbrev mark := r.localizedSlots.constantTerm

abbrev first := r.localizedSlots.linearTerm

lemma comparison_strict : Morita.LeftStrict r.slotMap := r.exteriorBasis.strict.comp r.strict

lemma control : Morita.ConeBound 1 (r.slotMap.mapCohomology (i := ()) (i' := ())) :=
  r.comparison_strict.action_bound r.mild.vanishesBelow

include r in
lemma depth : Morita.VanishesBelow (E.homComplex () ()) 0 :=
  r.comparison_strict.vanishesBelow r.mild.vanishesBelow

end SlotEstimate

open Skein.EnhancedSewing AnnularWords Charge.Collar

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {L : CurrentCharacterization} {T : JetRealization L D} {Z : AnnulusInTorus D.models}
variable {j : IntegrationFiltration T Z} {pin : Morita.DegreeZeroClass (vacuumEnd D.models R) ()}
variable {s : HolonomyFormula j pin}
variable {H : Morita.PerfectHulls}

structure LocalizedComparison (w : AnnularAction H b pin) (r : AnnulusChart s) where
  comparison : Morita.AlgebraMorphism r.annulusLocalization.target w.algebra
  path : Nonempty ((r.annulusLocalization.map.compose comparison).MarkedIso (j.compareVacuum.compose (w.slot.endMap emptyTangle)))
  filtration : Morita.UnitFiltration comparison
  localized (p n) : Nonempty (Morita.DerivedEquivalence (r.rightAdjoint.bimodule ⊚ j.filtration.layer p n) (filtration.layer p n))

namespace LocalizedComparison
variable {w : AnnularAction H b pin} {r : AnnulusChart s}
variable (jam : LocalizedComparison w r)

lemma layer_bounds : RelativeLayerBounds jam.filtration := fun p n d h =>
  (r.layer_bounds p n d h).equiv (jam.localized p n).some

def slotEstimate : SlotEstimate w.algebra :=
  ⟨_, _, r.localizedHolonomy, jam.comparison, s.generators.map r.parameterLocalization.map, r.mild,
      r.exteriorBasis,
   Morita.UnitFiltration.strict jam.filtration jam.layer_bounds.layerBound_one⟩

lemma slotEstimate_mark : jam.slotEstimate.mark = w.parameter := by
  change (r.localizedHolonomy.compose jam.comparison).ring
    (r.parameterLocalization.map.ring s.generators.constantTerm) = _
  rw [Morita.comp_algebraMap, ← Morita.comp_algebraMap r.parameterLocalization.map,
      Morita.algebraMap_eq_of_equivalent r.chart.some, Morita.comp_algebraMap,
    ← Morita.comp_algebraMap, Morita.algebraMap_eq_of_equivalent jam.path.some, Morita.comp_algebraMap]
  have u :
      j.compareVacuum.ring (s.holonomy.ring s.generators.constantTerm) = w.slot.endEval emptyTangle
        (MvPolynomial.X ()) :=
    s.maps_mark.trans w.pinned.symm
  rw [u]
  rfl

end LocalizedComparison

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

set_option genInjectivity false

/-- First jet inversion, also unit condition under reparametrization of slots. -/
structure InvertFirstJet {E} (r : SlotEstimate E) where
  localizedSlot : Morita.LocalizationAt {r.first}
  estimate : SlotEstimate localizedSlot.target
  parameterMap : Morita.AlgebraMorphism r.parameters estimate.parameters
  classicalMap : Morita.AlgebraMorphism r.classical estimate.classical
  locJ : Morita.IsLocalization (Morita.generatedFamilies {r.generators.linearTerm}) parameterMap
  locC : Morita.IsLocalization (Morita.generatedFamilies {r.holonomy.ring r.generators.linearTerm}) classicalMap
  parameterSquare : Morita.BaseChangeSquare r.holonomy parameterMap classicalMap estimate.holonomy
  comparisonSquare : Morita.BaseChangeSquare r.comparison classicalMap localizedSlot.map estimate.comparison
  preserves_basis (s) : classicalMap.ring (r.exteriorBasis.basis s) = estimate.exteriorBasis.basis s
  params (i) : parameterMap.ring (r.generators.coefficient i) = estimate.generators.coefficient i
  unit : IsUnit estimate.first
  preserves_inversion (g : Morita.AlgebraMorphism E E) : g.FullyFaithful → g.ring r.mark = r.mark →
    ∃ u : Morita.AlgebraCohomology E, Morita.Homogeneous 0 u.val ∧ IsUnit u ∧ g.ring r.first = u * r.first

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {E V : Morita.DGAlgebra} {I : Type} [Fintype I]
variable {r : SlotEstimate E} {D : Set (Morita.PolynomialRing I)}

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.tensorFamily Morita.tensorMapFamily
  Morita.includeFactor
set_option genInjectivity false

/-- Joint scalar ring. -/
def SlotEstimate.parameterRing (r : SlotEstimate E) (l : Morita.JetLocalizations)
    (D : Set (Morita.PolynomialRing I)) :
    Morita.JetLocalization r.generators D :=
  l.localize _ r.mild D

structure PantsChart (r : SlotEstimate E) (u : Morita.JetLocalization r.generators D)
    (legs : I → Morita.AlgebraMorphism E V) where
  coefficientRing : Morita.DGAlgebra
  parameterMap : Morita.AlgebraMorphism u.target coefficientRing
  mild : Morita.CommutativeAntidiagonal coefficientRing
  root : Morita.AlgebraCohomology coefficientRing
  square : root ^ 2 = parameterMap.ring u.constantProduct
  basis : Morita.ExtensionBasis parameterMap (fun _ => 0) (fun bit : Bool => if bit then root else 1)
  collars : Morita.AlgebraMorphism (Morita.tensorPower r.classical I) coefficientRing
  actual : Morita.AlgebraMorphism (Morita.tensorPower E I) V
  via (i) : Nonempty (((Morita.includePowerFactor _ i).compose actual).MarkedIso (legs i))
  comparison : Morita.AlgebraMorphism coefficientRing V
  overJ : Nonempty ((u.map.compose parameterMap).MarkedIso ((Morita.tensorPowerMap I r.holonomy).compose collars))
  overC : Nonempty ((collars.compose comparison).MarkedIso ((Morita.tensorPowerMap I r.comparison).compose actual))
  filtration : Morita.UnitFiltration comparison
  layer_bounds : RelativeLayerBounds filtration

namespace PantsChart
variable {u : Morita.JetLocalization r.generators D} {legs : I → Morita.AlgebraMorphism E V}
variable (t : PantsChart r u legs)

abbrev rootAction := t.comparison.ring t.root

end PantsChart

open Decomposition Skein.EnhancedSewing AnnularWords Charge.Collar Incidence

variable {x : HeightSplitting} {P : SeamDecomposition x}
variable {H : Morita.PerfectHulls} {b : CylinderOps} {R : PhasedCategories} {m : Models}
  {p : Morita.DegreeZeroClass (vacuumEnd m R) ()}

abbrev VertexCharts (F : CollarData H b p P) (r : SlotEstimate F.annular.algebra)
    (l : Morita.JetLocalizations) :=
  ∀ (i : Seam), i.val < 6 →
    PantsChart r (r.parameterRing l (seamDenominators i)) (F.v i).leg

structure PantsLocalizations {F : CollarData H b p P} {r : SlotEstimate F.annular.algebra}
    {l : Morita.JetLocalizations}
    (g : VertexCharts F r l) (d : InvertFirstJet r) where
  localizedVertex (i) : Morita.LocalizationAt (Set.range fun j => ((F.v i).leg j).ring r.first)
  leg (i : Seam) (j : IncidentSlots i) : Morita.AlgebraMorphism d.localizedSlot.target (localizedVertex i).target
  via (i j) : Nonempty ((d.localizedSlot.map.compose (leg i j)).MarkedIso
    (((F.v i).leg j).compose (localizedVertex i).map))
  chart (i : Seam) (h : i.val < 6) : PantsChart d.estimate (d.estimate.parameterRing l (seamDenominators i)) (leg i)
  raise (i h) : Morita.AlgebraMorphism (g i h).coefficientRing (chart i h).coefficientRing
  changeS (i h) : Morita.BaseChangeSquare (g i h).comparison (raise i h) (localizedVertex i).map (chart i h).comparison
  equal (i h) : (raise i h).ring (g i h).root = (chart i h).root

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Charge.Collar Incidence

variable {E A : Morita.DGAlgebra} {t : Morita.AlgebraCohomology E}

def handleIndices := Morita.NonvanishingPolynomials (matchCap ∘ handleMatch)

/-- Handle basis labels. -/
abbrev HandleLabels := Fin 3 → Bool × Bool

abbrev HandleCoefficients (r : SlotEstimate E) (l : Morita.JetLocalizations)
    (p : HandleCoefficient t A) :=
  (r.parameterRing l handleIndices).ModuleLift r.slotMap p.coeff

set_option genInjectivity false
attribute [local irreducible] SlotEstimate.parameterRing HandleCoefficient.coeff

structure HandleChart (r : SlotEstimate E) (l : Morita.JetLocalizations)
    (p : HandleCoefficient t A) where
  handleCoefficientData : HandleCoefficients r l p
  classical : Morita.PointedLeftModule (r.parameterRing l handleIndices).target ()
  basis : HandleLabels → classical.bimodule.cohomology () ()
  vacuum_basis : basis (fun _ => (false, false)) = classical.point
  roll : Morita.DerivedBasis classical.bimodule (fun _ => 0) basis
  ridge : Morita.PointedFiltration classical handleCoefficientData.lifted
  layer_bounds : RelativeLayerBounds ridge

lemma HandleChart.cofiberBound {r : SlotEstimate E} {l : Morita.JetLocalizations}
    {p : HandleCoefficient t A}
    (w : HandleChart r l p) : w.handleCoefficientData.lifted.CofiberBound 0 := by
  apply w.ridge.cofiberBound
  · exact w.roll.cofiberBound _ w.vacuum_basis rfl 0 fun _ _ => le_refl 0
  · intro i n
    exact w.layer_bounds i n _ fun h => by omega

end JetBounds

end

end OAI.Geometry.ExoticSphere
