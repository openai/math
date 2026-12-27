module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits

universe u

variable (R : Type*) [Ring R]

/-- Underlying ℤ-module, with scalar action from the additive group
(as opposed to restriction of scalars via the cast). -/
def forgetAb : ModuleCat.{u} R ⥤ ModuleCat.{u} ℤ where
  obj M := ModuleCat.of _ M
  map f := ModuleCat.ofHom (f.hom.restrictScalars ℤ)

instance : (forgetAb R).Additive where
  map_add := rfl

instance : (forgetAb R).Faithful where
  map_injective h := ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom h x)


instance : PreservesLimitsOfSize.{u,u} (forgetAb.{u} R) := by
  constructor
  intro J _
  have : PreservesLimitsOfShape J (forgetAb.{u} R ⋙ forget₂ _ AddCommGrpCat) :=
    inferInstanceAs (PreservesLimitsOfShape J (forget₂ (ModuleCat.{u} R) AddCommGrpCat))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

instance : PreservesColimitsOfSize.{u,u} (forgetAb.{u} R) := by
  constructor
  intro J _
  have : PreservesColimitsOfShape J (forgetAb.{u} R ⋙ forget₂ _ AddCommGrpCat) :=
    inferInstanceAs (PreservesColimitsOfShape J (forget₂ (ModuleCat.{u} R) AddCommGrpCat))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

variable {R} {M N : ModuleCat.{u} R}

lemma forgetAb_map_apply (f : M ⟶ N) (x : M) :
    (forgetAb R).map f x = f x := rfl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
