module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Defs
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Impl.Model


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace BSD.P4.Env

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
  (σ : ExactData E)

theorem model_nonempty : Nonempty (Model σ) := by
  exact Impl.model_nonempty σ

theorem Model.universalAt (M : Model σ) (D : Type u') [Category.{v'} D]
    [Abelian D] : UniversalAt σ M.U D := by
  exact Impl.universalAt σ M D

def model : Model σ := (model_nonempty σ).some

@[expose] public section

/-- Abelian envelope for a one-sided exact structure. -/
def Envelope : Type (max u v) := (model σ).A

instance : SmallCategory (Envelope σ) := (model σ).cat

instance : Abelian (Envelope σ) := (model σ).ab

/-- Embedding in the abelian envelope. -/
def inc : E ⥤ Envelope σ := (model σ).U

instance : (inc σ).Additive := (model σ).add

instance : (inc σ).Full := (model σ).full

instance : (inc σ).Faithful := (model σ).faithful

theorem inc_mapsSES : σ.mapsSES (inc σ) := (model σ).exact

theorem inc_effaces : Effaces σ (inc σ) := (model σ).effaces


theorem universalAt (D : Type u') [Category.{v'} D] [Abelian D] :
    UniversalAt σ (inc σ) D := (model σ).universalAt σ D

variable {D : Type u'} [Category.{v'} D] [Abelian D]

section

variable (F : E ⥤ D) [F.Additive] (h : σ.mapsSES F)

/-- Exact extension. -/
def lift : Envelope σ ⥤ D := ((universalAt σ D).lift F h).choose

instance : (lift σ F h).Additive := ((universalAt σ D).lift F h).choose_spec.1

instance : PreservesFiniteLimits (lift σ F h) :=
  ((universalAt σ D).lift F h).choose_spec.2.1

instance : PreservesFiniteColimits (lift σ F h) :=
  ((universalAt σ D).lift F h).choose_spec.2.2.1

/-- Comparison with the lifted functor. -/
def liftIso : inc σ ⋙ lift σ F h ≅ F :=
  ((universalAt σ D).lift F h).choose_spec.2.2.2.some

end

section

variable {σ} {F G : Envelope σ ⥤ D}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

theorem hom_ext {α β : F ⟶ G}
    (h : ∀ X : E, α.app ((inc σ).obj X) = β.app ((inc σ).obj X)) : α = β :=
  ((universalAt σ D).liftHom F G).1 (NatTrans.ext (funext h))

/-- Lift a natural transformation. -/
def liftHom (α : inc σ ⋙ F ⟶ inc σ ⋙ G) : F ⟶ G :=
  (((universalAt σ D).liftHom F G).2 α).choose

@[simp, reassoc]
theorem liftHom_app (α : inc σ ⋙ F ⟶ inc σ ⋙ G) (X : E) :
    (liftHom α).app ((inc σ).obj X) = α.app X :=
  NatTrans.congr_app ((((universalAt σ D).liftHom F G).2 α).choose_spec) X

/-- Lift a natural isomorphism. -/
@[simps]
def liftIsoHom (α : inc σ ⋙ F ≅ inc σ ⋙ G) : F ≅ G where
  hom := liftHom α.hom
  inv := liftHom α.inv
  hom_inv_id := hom_ext fun X => by
    simp only [NatTrans.comp_app, liftHom_app]
    exact (α.app X).hom_inv_id
  inv_hom_id := hom_ext fun X => by
    simp only [NatTrans.comp_app, liftHom_app]
    exact (α.app X).inv_hom_id

end

/-! ## Free abelian category -/

variable (E) in
/-- Free abelian category on an additive category. -/
abbrev FreeAb := Envelope (empty E)

variable (E) in
/-- Embedding in the free abelian category. -/
abbrev free := inc (empty E)

/-- Exact extension through free abelian category. -/
abbrev freeLift (F : E ⥤ D) [F.Additive] : FreeAb E ⥤ D :=
  lift (empty E) F (empty_mapsSES F)

/-- Comparison with the lifted functor. -/
abbrev freeLiftIso (F : E ⥤ D) [F.Additive] : free E ⋙ freeLift F ≅ F :=
  liftIso (empty E) F (empty_mapsSES F)


instance (X : E) : Injective ((inc (empty E)).obj X) where
  factors g f hf := by
    obtain ⟨_, i, hi, h, hh⟩ := inc_effaces (empty E) f g
    have : IsIso i := hi
    refine ⟨h ≫ inv ((inc (empty E)).map i), ?_⟩
    rw [← Category.assoc, ← hh, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end

end BSD.P4.Env

end OAI.NumberTheory.BirchSwinnertonDyer
