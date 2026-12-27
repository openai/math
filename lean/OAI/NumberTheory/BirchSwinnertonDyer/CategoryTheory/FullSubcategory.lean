module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.CategoryTheory.Preadditive.LeftExact
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Functor

/-!
# Full subcategories of abelian categories

Closure under finite products, kernels and cokernels gives abelian structure
(mathlib) and exact inclusion. In particular this holds for Serre classes.
Closure under subobjects gives a subobject order isomorphism.
-/

@[expose] public section

noncomputable section

universe v u v' u'

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace CategoryTheory.ObjectProperty
open _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C] (P : ObjectProperty C)

theorem isClosedUnderFiniteProducts_of_biprod [P.ContainsZero] [P.IsClosedUnderIsomorphisms]
    (h : ∀ ⦃X Y⦄, P X → P Y → P (X ⊞ Y)) : P.IsClosedUnderFiniteProducts := by
  have : P.IsClosedUnderBinaryProducts := {
    limitsOfShape_le := by
      rintro X ⟨p⟩
      let hc := (IsLimit.postcomposeHomEquiv (diagramIsoPair _) _).symm p.isLimit
      exact P.prop_of_iso ((BinaryBiproduct.isLimit _ _).conePointUniqueUpToIso hc)
        (h (p.prop_diag_obj _) (p.prop_diag_obj _)) }
  exact .mk'

instance (priority := 50) [P.IsSerreClass] : P.IsClosedUnderFiniteProducts :=
  P.isClosedUnderFiniteProducts_of_biprod (fun _ _ a b => P.prop_biprod a b)

section

variable [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
  [P.IsClosedUnderFiniteProducts]

instance : PreservesFiniteLimits P.ι := by
  have := P.preservesKernels_ι
  exact P.ι.preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits P.ι := by
  have := P.preservesCokernels_ι
  exact P.ι.preservesFiniteColimits_of_preservesCokernels

theorem mono_hom_iff {X Y : P.FullSubcategory} (f : X ⟶ Y) : Mono f.hom ↔ Mono f :=
  ⟨P.ι.mono_of_mono_map, fun _ => inferInstanceAs (Mono (P.ι.map f))⟩

theorem epi_hom_iff {X Y : P.FullSubcategory} (f : X ⟶ Y) : Epi f.hom ↔ Epi f :=
  ⟨P.ι.epi_of_epi_map, fun _ => inferInstanceAs (Epi (P.ι.map f))⟩

end

end CategoryTheory.ObjectProperty

namespace CategoryTheory.ObjectProperty
open _root_.CategoryTheory _root_.CategoryTheory.ObjectProperty

open Limits

variable {C : Type u} [Category.{v} C] (P : ObjectProperty C)
  {D : Type u'} [Category.{v'} D] (F : D ⥤ C) (h : ∀ X, P (F.obj X))

instance [PreservesFiniteLimits F] : PreservesFiniteLimits (P.lift F h) := by
  have : PreservesFiniteLimits (P.lift F h ⋙ P.ι) := inferInstanceAs (PreservesFiniteLimits F)
  exact preservesFiniteLimits_of_reflects_of_preserves _ P.ι

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (P.lift F h) := by
  have : PreservesFiniteColimits (P.lift F h ⋙ P.ι) := inferInstanceAs (PreservesFiniteColimits F)
  exact preservesFiniteColimits_of_reflects_of_preserves _ P.ι

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Subobject
open _root_.CategoryTheory _root_.CategoryTheory.Subobject

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {P : ObjectProperty C} {X Y : P.FullSubcategory}

/-- View a subobject in the ambient category. This is `fmap P.ι` with the
target type written as `Subobject X.obj`. -/
def ambient (S : Subobject X) : Subobject X.obj := S.fmap P.ι

theorem ambient_eq_image (S : Subobject X) :
    S.ambient = imageSubobject S.arrow.hom := rfl

theorem ambient_mk (f : X ⟶ Y) [Mono f] :
    (mk f).ambient = imageSubobject f.hom := fmap_mk P.ι f

@[simp] theorem ambient_top :
    (⊤ : Subobject X).ambient = ⊤ := fmap_top P.ι

variable [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
  [P.IsClosedUnderFiniteProducts]

@[simp] theorem ambient_bot :
    (⊥ : Subobject X).ambient = ⊥ := fmap_bot P.ι

theorem ambient_sup (S T : Subobject X) :
    (S ⊔ T).ambient = S.ambient ⊔ T.ambient := fmap_sup P.ι S T

theorem ambient_inf (S T : Subobject X) :
    (S ⊓ T).ambient = S.ambient ⊓ T.ambient := fmap_inf P.ι S T

@[simp] theorem ambient_le_ambient (S T : Subobject X) :
    S.ambient ≤ T.ambient ↔ S ≤ T := fmap_le_fmap_iff P.ι S T

theorem ambient_injective : Function.Injective (ambient (X := X)) :=
  fmap_injective P.ι

theorem ambient_push (f : X ⟶ Y) (S : Subobject X) :
    (S.push f).ambient = S.ambient.push f.hom := fmap_push P.ι f S

theorem ambient_pull (f : X ⟶ Y) (T : Subobject Y) :
    (T.pull f).ambient = T.ambient.pull f.hom := fmap_pull P.ι f T

theorem ambient_image (f : X ⟶ Y) :
    (imageSubobject f).ambient = imageSubobject f.hom := fmap_image P.ι f

theorem ambient_kernel (f : X ⟶ Y) :
    (kernelSubobject f).ambient = kernelSubobject f.hom := fmap_kernel P.ι f

variable [P.IsClosedUnderSubobjects]

theorem ambient_surjective : Function.Surjective (ambient (X := X)) := by
  intro T
  let Z : P.FullSubcategory := ⟨T, P.prop_of_mono T.arrow X.property⟩
  let f : Z ⟶ X := ObjectProperty.homMk T.arrow
  have : Mono f := (P.mono_hom_iff f).mp (inferInstanceAs (Mono T.arrow))
  refine ⟨mk f, (ambient_mk f).trans ?_⟩
  exact (imageSubobject_mono T.arrow).trans (mk_arrow T)

/-- All subobjects computed in the ambient category. -/
def ambientOrderIso (X : P.FullSubcategory) : Subobject X ≃o Subobject X.obj where
  toEquiv := Equiv.ofBijective ambient ⟨ambient_injective, ambient_surjective⟩
  map_rel_iff' := ambient_le_ambient _ _

/-- View an ambient subobject as a subobject in the full subcategory. -/
def fromAmbient (X : P.FullSubcategory) (T : Subobject X.obj) : Subobject X :=
  (ambientOrderIso X).symm T

theorem ambientOrderIso_apply (S : Subobject X) : ambientOrderIso X S = S.ambient := rfl

@[simp] theorem ambient_fromAmbient (X : P.FullSubcategory) (T : Subobject X.obj) :
    (fromAmbient X T).ambient = T := (ambientOrderIso X).apply_symm_apply T

@[simp] theorem fromAmbient_ambient (S : Subobject X) :
    fromAmbient X S.ambient = S := (ambientOrderIso X).symm_apply_apply S

open BSD.SharedCat
variable [SubobjectComplete C]

instance : SubobjectComplete P.FullSubcategory where
  exists_isLUB {X} s := by
    refine ⟨fromAmbient X (SupSet.sSup (ambient '' s)), ?_, ?_⟩
    · intro T hT
      rw [← ambient_le_ambient, ambient_fromAmbient]
      exact _root_.le_sSup ⟨T, hT, rfl⟩
    · intro T hT
      rw [← ambient_le_ambient, ambient_fromAmbient]
      apply _root_.sSup_le
      rintro _ ⟨S, hS, rfl⟩
      exact (ambient_le_ambient ..).mpr (hT hS)

theorem ambient_iSup {ι : Sort*} (S : ι → Subobject X) :
    (⨆ i, S i).ambient = ⨆ i, (S i).ambient :=
  (ambientOrderIso X).map_iSup S

theorem ambient_iInf {ι : Sort*} (S : ι → Subobject X) :
    (⨅ i, S i).ambient = ⨅ i, (S i).ambient :=
  (ambientOrderIso X).map_iInf S

end CategoryTheory.Subobject

end OAI.NumberTheory.BirchSwinnertonDyer
