module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
public import OAI.NumberTheory.Langlands.OfCategory

/-!
# Realization of a PP system in an abelian category

For a system S over wires C, an additive functor F : C → D realizes S if
its objects subquotient-generate D and the subobject PP system on F is isomorphic
to S. Here we bundle the choice of isomorphism.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u

variable {C D : Ac.{u}} [Abel D]

/-- Realization. -/
structure RawPP.Realization (S : RawPP C) (F : AF C D) where
  dense : F.SubquotDense
  hom : S.Hom F.pp
  inj : hom.Injective
  surj : hom.Surjective

namespace RawPP.Realization

variable {S : RawPP C} {F : AF C D} (R : S.Realization F) {X Y : C}

/-- The inverse homomorphism. -/
def inv : F.pp.Hom S := R.hom.inv R.inj R.surj

@[simp] theorem inv_hom (p : S.pred X) : R.inv (R.hom p) = p := R.hom.inv_app _ _ _

@[simp] theorem hom_inv (q : F.pp.pred X) : R.hom (R.inv q) = q := R.hom.app_inv _ _ _

/-- Convert predicate to subobject (same as `hom` but returns `Sb`). -/
def cut (p : S.pred X) : Sb (F X) := R.hom p

/-- Read a subobject as a predicate (same as `inv` but takes `Sb`). -/
def read (q : Sb (F X)) : S.pred X := R.inv q

@[simp] theorem read_cut (p : S.pred X) : R.read (R.cut p) = p := R.inv_hom _

@[simp] theorem cut_read (q : Sb (F X)) : R.cut (R.read q) = q := R.hom_inv _

/-- Identification of predicates with subobjects. -/
def cutIso (X : C) : S.pred X ≃o Sb (F X) where
  toFun := R.cut
  invFun := R.read
  left_inv := R.read_cut
  right_inv := R.cut_read
  map_rel_iff' := R.inj.le_iff

@[simp] theorem cutIso_apply (p : S.pred X) : R.cutIso X p = R.cut p := rfl

@[simp] theorem cutIso_symm_apply (q : Sb (F X)) : (R.cutIso X).symm q = R.read q := rfl

theorem cut_surjective : Function.Surjective (R.cut (X := X)) := fun q => R.surj q

@[simp] theorem cut_top : R.cut (⊤ : S.pred X) = ⊤ := R.hom.app_top
@[simp] theorem cut_bot : R.cut (⊥ : S.pred X) = ⊥ := R.hom.app_bot
@[simp] theorem cut_sup (p q : S.pred X) : R.cut (p ⊔ q) = R.cut p ⊔ R.cut q :=
  R.hom.app_sup p q
@[simp] theorem cut_inf (p q : S.pred X) : R.cut (p ⊓ q) = R.cut p ⊓ R.cut q :=
  R.hom.app_inf p q
@[simp] theorem cut_map (f : Mor X Y) (p) : R.cut (S.map f p) = (F.map f).push (R.cut p) :=
  R.hom.app_map f p
@[simp] theorem cut_pre (f : Mor X Y) (q) : R.cut (S.pre f q) = (F.map f).pull (R.cut q) :=
  R.hom.app_pre f q

@[simp] theorem read_top : R.read (⊤ : Sb (F X)) = ⊤ := R.inv.app_top
@[simp] theorem read_bot : R.read (⊥ : Sb (F X)) = ⊥ := R.inv.app_bot
@[simp] theorem read_sup (p q : Sb (F X)) : R.read (p ⊔ q) = R.read p ⊔ R.read q :=
  R.inv.app_sup p q
@[simp] theorem read_inf (p q : Sb (F X)) : R.read (p ⊓ q) = R.read p ⊓ R.read q :=
  R.inv.app_inf p q
@[simp] theorem read_push (f : Mor X Y) (p) : R.read ((F.map f).push p) = S.map f (R.read p) :=
  R.inv.app_map f p
@[simp] theorem read_pull (f : Mor X Y) (q) : R.read ((F.map f).pull q) = S.pre f (R.read q) :=
  R.inv.app_pre f q

end RawPP.Realization

/-- Theorem interface for existence of realizations. -/
class HasRealizations : Prop where
  realizes {C : Ac.{u}} (S : PP C) :
    ∃ (D : Ac.{u}) (_ : Abel D) (F : AF C D), Nonempty (S.Realization F)

theorem PP.exists_realization [HasRealizations.{u}] (S : PP C) :
    ∃ (D : Ac.{u}) (_ : Abel D) (F : AF C D), Nonempty (S.Realization F) :=
  HasRealizations.realizes S

end OAI.NumberTheory.Langlands
