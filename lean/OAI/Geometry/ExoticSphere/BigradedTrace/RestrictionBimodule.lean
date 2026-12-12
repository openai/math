import OAI.CategoryTheory.DG.DerivedBimodule.FilteredClasses
import OAI.CategoryTheory.DG.DerivedBimodule.Localization
import OAI.CategoryTheory.DG.DerivedBimodule.PointedRetract
import OAI.Geometry.ExoticSphere.BigradedTrace.ComparisonSquare

/-!
The principal module of a filtered extension determines a restriction bimodule and its base change.
-/

open scoped OAI.CategoryTheory

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace BigradedTrace
open _root_.CategoryTheory Category MonoidalCategory
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG.DerivedBimodule

attribute [local instance] hasCofModel_alg

variable {A B C D : Morita.DGAlgebra}

abbrev fromUnit (A : Morita.DGAlgebra) : Morita.scalarAlgebra ⟶ A := A.scalar ()

theorem fromUnit_ext (f g : Morita.scalarAlgebra ⟶ A) : f = g :=
  DGCat.unit_ext (A := A.toCategory) rfl

theorem fromUnit_comp (f : A ⟶ B) : fromUnit A ≫ f = fromUnit B :=
  fromUnit_ext ..

theorem scalar_comp (d : DerivedHom A B) : ho (fromUnit A) ≫ d = ho (fromUnit B) := by
  induction d using DerivedHom.induct with
  | arr g => rw [← ho_comp, fromUnit_comp]
  | rev wg =>
    rw [← cancel_mono wg.isoHo.hom, assoc, Iso.inv_hom_id, comp_id, WeakEq.isoHo_hom,
      ← ho_comp, fromUnit_comp]
  | comp _ _ h k => rw [← assoc,h,k]

/-- Free module. -/
abbrev scalarBimodule (A : Morita.DGAlgebra) : MarkedClass A Morita.scalarAlgebra :=
  adjointClass (ho (fromUnit A))

/-- Target free module restricted along a map. -/
def restrictionBimodule (f : DerivedHom A B) := graphClass f ⋈ₘ scalarBimodule B

theorem scalarBimodule_principal (A : Morita.DGAlgebra) :
    scalarBimodule A = (Morita.pointedCorepresentable A ()).toPointedAlgebraHom :=
  adjointClass_ho _

theorem scalarBimodule_transfer (d : DerivedHom A B) :
    adjointClass d ⋈ₘ scalarBimodule A = scalarBimodule B := by
  rw [scalarBimodule, ← adjointClass_comp, scalar_comp]

variable {f : DerivedHom A B}

theorem restrictionBimodule_pocket {F : Morita.AlgebraMorphism A B} (h : Represents f F) :
    restrictionBimodule f = (F.markedColumn ()).toPointedAlgebraHom := by
  rw [restrictionBimodule, h.graphClass]
  exact (markedClass_resR F.pointedBimodule (fromUnit B)).symm

theorem restrictionBimodule_bc {u : DerivedHom A C} {v : DerivedHom B D} {f' : DerivedHom C D}
    (h : DerivedBaseChange f u v f') :
    adjointClass u ⋈ₘ restrictionBimodule f = restrictionBimodule f' := by
  rw [restrictionBimodule, ← MarkedClass.assoc, h.markedClass, MarkedClass.assoc, scalarBimodule_transfer]; rfl

def FilteredExtension (f : DerivedHom A B) (e : ℕ → ℕ → MarkedClass A Morita.scalarAlgebra) :
    Prop :=
  MarkedClass.HasRefinement (scalarBimodule A) (restrictionBimodule f) e

namespace FilteredExtension

variable {e : ℕ → ℕ → MarkedClass A Morita.scalarAlgebra}

theorem filtration_exists (w : FilteredExtension f e) {F : Morita.AlgebraMorphism A B}
    (h : Represents f F) :
    ∃ r : Morita.UnitFiltration F, ∀ i j, (r.layer i j).zeroMark = e i j := by
  rw [FilteredExtension, scalarBimodule_principal, restrictionBimodule_pocket h] at w
  exact w.refinementData

theorem bc (w : FilteredExtension f e) {u : DerivedHom A C} {v : DerivedHom B D}
    {f' : DerivedHom C D}
    (h : DerivedBaseChange f u v f') :
    FilteredExtension f' (fun i j => adjointClass u ⋈ₘ e i j) := by
  rw [FilteredExtension, ← scalarBimodule_transfer u, ← restrictionBimodule_bc h]
  exact MarkedClass.HasRefinement.prepend w _

end FilteredExtension

theorem LocalizesAt.localizes_homology [HasOreLocalization] {S} (w : LocalizesAt S f) :
    RestorationSquare.Localizes (quasiFunctorClass f) S := by
  rw [← Represents.representative, RestorationSquare.localizes_iff]
  exact w.spec (.representative f)

end BigradedTrace

end

end OAI.Geometry.ExoticSphere
