import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization
import OAI.Geometry.ExoticSphere.JetBounds.Characterization

/-!
Holonomy and the exterior degree filtration in the annular calculation of the jet bounds.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords
variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
  {L : CurrentCharacterization}

attribute [local irreducible] Morita.QuasiFunctor.compose
set_option genInjectivity false

abbrev annularWords (D : AnnularModel R b) (Z : AnnulusInTorus D.models) :=
  WordAppend R (onTorus Z R (D.model .lifted).words)

structure IntegrationFiltration (T : JetRealization L D) (Z : AnnulusInTorus D.models) where
  classical : Morita.IndexedCategory Label
  compare : Morita.QuasiFunctor classical (annularWords D Z) id
  inclusion : Morita.QuasiFunctor L.jet.dg classical id
  onDisk : Nonempty
    ((inclusion.compose compare).MarkedIso
      (T.map.compose (Z.enter R (D.model .lifted).words)))
  filtration : Morita.UnitFiltration (compare.endAt Word.nil)

abbrev IntegrationFiltration.classicalVacuum {T : JetRealization L D} {Z : AnnulusInTorus D.models}
    (j : IntegrationFiltration T Z) :=
  j.classical.endAlgebra Word.nil

abbrev IntegrationFiltration.compareVacuum {T : JetRealization L D} {Z : AnnulusInTorus D.models}
    (j : IntegrationFiltration T Z) :
    Morita.AlgebraMorphism j.classicalVacuum (vacuumEnd D.models R) :=
  j.compare.endAt Word.nil

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords
variable {A B : Morita.DGAlgebra}

set_option genInjectivity false

def layerBound (p n : ℕ) (d : ℤ) :=
  2 * (p+1) ≤ n → d ≤ (n : ℤ) - (p+1)

lemma layerBound_one (p n) : layerBound p n 1 := by
  intro; omega

def RelativeLayerBounds {P Q : Morita.PointedBimodule A B () ()}
    (v : Morita.PointedFiltration P Q) :=
  ∀ p n d, layerBound p n d → (v.layer p n).ShiftsBound d

lemma RelativeLayerBounds.layerBound_one {P Q : Morita.PointedBimodule A B () ()}
    {v : Morita.PointedFiltration P Q} (h : RelativeLayerBounds v) :
    v.HasLayerBound 1 := fun p n => h p n _ (JetBounds.layerBound_one p n)

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {L : CurrentCharacterization} {T : JetRealization L D} {Z : AnnulusInTorus D.models}

structure HolonomyFormula (j : IntegrationFiltration T Z)
    (pin : Morita.DegreeZeroClass (vacuumEnd D.models R) ()) where
  parameters : Morita.DGAlgebra
  mild : Morita.CommutativeAntidiagonal parameters
  generators : Morita.JetEvaluation parameters
  polynomial : Function.Bijective generators.eval
  holonomy : Morita.AlgebraMorphism parameters j.classicalVacuum
  maps_mark : (j.compareVacuum.ring (holonomy.ring generators.constantTerm)).val = pin.val
  depth : Morita.VanishesBelow (j.classicalVacuum.homComplex () ()) 0
  layer_bounds (p n d) : layerBound p n d → (j.filtration.layer p n).VanishesBelow d

end JetBounds

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

namespace JetBounds
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing AnnularWords

/-- Index i = jet at order i+1. -/
def jetDegree (i : ℕ) : Degree := (1-2*(i+1 : ℤ), 2*(i+1 : ℤ))

def exteriorDegree (s : Finset ℕ) := ∑ i ∈ s, jetDegree i

lemma delta_exteriorDegree (s : Finset ℕ) : totalDegree (exteriorDegree s) = s.card := by
  induction s using Finset.induction_on with
  | empty =>
      unfold exteriorDegree
      rw [Finset.sum_empty]; rfl
  | @insert a s h ih =>
      have e : exteriorDegree (insert a s) = jetDegree a + exteriorDegree s := Finset.sum_insert h
      rw [e, Finset.card_insert_of_notMem h]
      change (1-2*(a+1 : ℤ)+(exteriorDegree s).1) + (2*(a+1 : ℤ)+(exteriorDegree s).2) = _
      change (exteriorDegree s).1 + (exteriorDegree s).2 = _ at ih
      omega

set_option genInjectivity false

structure ExteriorBasis {A C : Morita.DGAlgebra} (F : Morita.AlgebraMorphism A C) where
  basis : Finset ℕ → Morita.AlgebraCohomology C
  unit : basis ∅ = 1
  freeBasis : Morita.ExtensionBasis F exteriorDegree basis
  mul_generator (i) (s) : (∀ j ∈ s, i < j) → basis {i} * basis s = basis (insert i s)

lemma ExteriorBasis.strict {A C} {F : Morita.AlgebraMorphism A C} (l : JetBounds.ExteriorBasis F) :
    Morita.LeftStrict F := by
  apply (F.markedColumn_cofiberBound () 1).mp
  apply l.freeBasis.cofiberBound ∅ l.unit (by simp [exteriorDegree])
  intro s hs
  rw [delta_exteriorDegree]
  have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  omega

attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

variable {R : PhasedCategories} {b : CylinderOps} {D : AnnularModel R b}
variable {L : CurrentCharacterization} {T : JetRealization L D} {Z : AnnulusInTorus D.models}
variable {j : IntegrationFiltration T Z} {pin : Morita.DegreeZeroClass (vacuumEnd D.models R) ()}

structure AnnulusChart (s : HolonomyFormula j pin) where
  parameterLocalization : Morita.LocalizationAt s.generators.constantDenominators
  mild : Morita.CommutativeAntidiagonal parameterLocalization.target
  annulusLocalization : Morita.LocalizationAt (s.generators.map s.holonomy).constantDenominators
  localizedHolonomy : Morita.AlgebraMorphism parameterLocalization.target annulusLocalization.target
  chart : Nonempty ((parameterLocalization.map.compose localizedHolonomy).MarkedIso (s.holonomy.compose annulusLocalization.map))
  exteriorBasis : JetBounds.ExteriorBasis localizedHolonomy
  rightAdjoint : Morita.RightAdjoint annulusLocalization.map
  layer_bounds (p n d) : layerBound p n d →
    (rightAdjoint.bimodule ⊚ j.filtration.layer p n).ShiftsBound d

end JetBounds

end

end OAI.Geometry.ExoticSphere
