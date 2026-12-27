module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.EndAlgebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Linear

/-!
# Projectors of coefficient systems

`act` extends a coefficient realization to tensors of coefficient arrows.
`present`, `entryMap` put a split semiabelian variety in the entry category;
`entryAct` extends to tensors of geometric arrows, and `entryProj`
gives the action of an endomorphism tensor.

When comparing two post-realizations through additive, possibly **not**
complex-linear functors, intertwining can be checked by tensor induction:
check pure tensors by combining the integral instance and compatibility
with the actions of scalar endomorphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open Common CategoryTheory Filter
open scoped TensorProduct

section Coeff

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
variable {S : Set Nat.Primes} (F : Entries S ⥤ C) [F.Additive]

def includeMap (X Y : Entries S) :
    (X.obj.obj ⟶ Y.obj.obj) →+ (X ⟶ Y) where
  toFun f := ObjectProperty.homMk (ObjectProperty.homMk f)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma includeMap_id (X : Entries S) : includeMap X X (𝟙 _) = 𝟙 _ := rfl

lemma includeMap_comp (X Y Z : Entries S) (f : X.obj.obj ⟶ Y.obj.obj) (g : Y.obj.obj ⟶ Z.obj.obj) :
    includeMap X Z (f ≫ g) = includeMap X Y f ≫ includeMap Y Z g := rfl

/-- The extension from integral coefficients.
Using coefficient arrows (not entry arrows) keeps the tensors independent of S. -/
def act (X Y : Entries S) :
    ℂ ⊗[ℤ] (X.obj.obj ⟶ Y.obj.obj) →ₗ[ℂ] (F.obj X ⟶ F.obj Y) :=
  ((F.mapAddHom).comp (includeMap X Y)).toIntLinearMap.liftBaseChange ℂ

lemma act_tmul (X Y : Entries S) (z : ℂ) (f : X.obj.obj ⟶ Y.obj.obj) :
    act F X Y (z ⊗ₜ f) = z • F.map (includeMap X Y f) := by simp [act]

lemma act_id (X : Entries S) : act F X X (1 ⊗ₜ 𝟙 _) = 𝟙 _ := by
  rw [act_tmul, one_smul, includeMap_id, F.map_id]

lemma act_comp (X Y Z : Entries S) (f : ℂ ⊗[ℤ] (Y.obj.obj ⟶ Z.obj.obj))
    (g : ℂ ⊗[ℤ] (X.obj.obj ⟶ Y.obj.obj)) :
    act F X Z (tcomp f g) = act F X Y g ≫ act F Y Z f := by
  induction f with
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul =>
    induction g with
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul =>
      rw [tcomp_tmul, act_tmul, act_tmul, act_tmul, includeMap_comp X Y Z, F.map_comp,
        Linear.comp_smul, Linear.smul_comp, mul_smul]

lemma act_sq (X : Entries S) {b : ℂ ⊗[ℤ] (X.obj.obj ⟶ X.obj.obj)}
    (hb : tcomp b b = b) :
    act F X X b ≫ act F X X b = act F X X b := by
  rw [← act_comp, hb]


lemma act_naturality (X Y : Entries S)
    {G : Entries S ⥤ C} [G.Additive] (e : F ⟶ G)
    (f : ℂ ⊗[ℤ] (X.obj.obj ⟶ Y.obj.obj)) :
    act F X Y f ≫ e.app Y = e.app X ≫ act G X Y f := by
  induction f with
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul =>
    rw [act_tmul, act_tmul, Linear.smul_comp, Linear.comp_smul, e.naturality]

end Coeff

section Geo

variable {Y Z W : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV] [W.IsSemiAV]

/-- Extension of the geometric coefficient map to tensors. -/
def cofTensor :
    ℂ ⊗[ℤ] (Y ⟶ Z) →ₗ[ℂ] ℂ ⊗[ℤ] (Y.cof ⟶ Z.cof) :=
  (Y.cofHom Z).toIntLinearMap.baseChange ℂ

lemma cofTensor_tmul (z : ℂ) (f : Y ⟶ Z) :
    cofTensor (z ⊗ₜ f) = z ⊗ₜ f.cof := rfl

lemma cofTensor_id :
    cofTensor (1 ⊗ₜ 𝟙 Y) = 1 ⊗ₜ 𝟙 _ := by simp [cofTensor_tmul]

lemma cofTensor_comp (f : ℂ ⊗[ℤ] (Z ⟶ W)) (g : ℂ ⊗[ℤ] (Y ⟶ Z)) :
    cofTensor (tcomp f g) = tcomp (cofTensor f) (cofTensor g) := by
  induction f with
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | tmul =>
    induction g with
    | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | tmul => simp [cofTensor_tmul, GS.NatHom.comp_cof]

end Geo


section Present

variable {S : Set Nat.Primes}

@[instance_reducible] def present (Y : GS ℚ) [Y.IsSplitSemiAV] (h : Entry S Y.primary) :
    Entries S :=
  ⟨Y.primary,h⟩

variable {Y Z W : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV] [W.IsSplitSemiAV]

def entryMap (hy : Entry S Y.primary) (hz : Entry S Z.primary) :
    (Y ⟶ Z) →+ (present Y hy ⟶ present Z hz) :=
  (includeMap (present Y hy) (present Z hz)).comp (Y.cofHom Z)

lemma entryMap_eq (hy : Entry S Y.primary) (hz : Entry S Z.primary) (f : Y ⟶ Z) :
    entryMap hy hz f = includeMap _ _ f.cof := rfl

lemma entryMap_id (hy : Entry S Y.primary) : entryMap hy hy (𝟙 _) = 𝟙 _ := by
  rw [entryMap_eq, GS.NatHom.id_cof]
  rfl

lemma entryMap_comp (hy : Entry S Y.primary) (hz : Entry S Z.primary)
    (hw : Entry S W.primary) (f : Y ⟶ Z) (g : Z ⟶ W) :
    entryMap hy hw (f ≫ g) = entryMap hy hz f ≫ entryMap hz hw g := by
  rw [entryMap_eq, entryMap_eq, entryMap_eq, GS.NatHom.comp_cof, includeMap_comp _ (present Z hz)]

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  (F : Entries S ⥤ C) [F.Additive]

def entryAct (hy : Entry S Y.primary) (hz : Entry S Z.primary) :
    ℂ ⊗[ℤ] (Y ⟶ Z) →ₗ[ℂ] (F.obj (present Y hy) ⟶ F.obj (present Z hz)) :=
  (act F _ _).comp cofTensor

lemma entryAct_eq (hy : Entry S Y.primary) (hz : Entry S Z.primary) (f : ℂ ⊗[ℤ] (Y ⟶ Z)) :
    entryAct F hy hz f = act F _ _ (cofTensor f) := rfl

lemma entryAct_id (hy : Entry S Y.primary) : entryAct F hy hy (1 ⊗ₜ 𝟙 _) = 𝟙 _ := by
  rw [entryAct_eq, cofTensor_id]
  exact act_id F _

lemma entryAct_comp (hy : Entry S Y.primary) (hz : Entry S Z.primary)
    (hw : Entry S W.primary) (f : ℂ ⊗[ℤ] (Z ⟶ W)) (g : ℂ ⊗[ℤ] (Y ⟶ Z)) :
    entryAct F hy hw (tcomp f g) = entryAct F hy hz g ≫ entryAct F hz hw f := by
  rw [entryAct_eq, entryAct_eq, entryAct_eq, cofTensor_comp]
  exact act_comp F _ (present Z hz) _ _ _

lemma entryAct_tmul (hy : Entry S Y.primary) (hz : Entry S Z.primary)
    (z : ℂ) (f : Y ⟶ Z) :
    entryAct F hy hz (z ⊗ₜ f) = z • F.map (entryMap hy hz f) := by
  rw [entryAct_eq, cofTensor_tmul, entryMap_eq]
  exact act_tmul F _ _ _ _

/-- On endomorphism tensors, e.g. a complex projector. -/
def entryProj (hy : Entry S Y.primary) :
    ℂ ⊗[ℤ] End Y →ₗ[ℂ] (F.obj (present Y hy) ⟶ F.obj (present Y hy)) :=
  (entryAct F hy hy).comp endAsHom.toLinearMap

lemma entryProj_eq (hy : Entry S Y.primary) (b : ℂ ⊗[ℤ] End Y) :
    entryProj F hy b = entryAct F hy hy (endAsHom b) := rfl


lemma entryProj_tmul (hy : Entry S Y.primary) (z : ℂ) (e : End Y) :
    entryProj F hy (z ⊗ₜ e) = z • F.map (entryMap hy hy (forgetEnd e)) := by
  rw [entryProj_eq, endAsHom_tmul, entryAct_tmul]

lemma entryProj_one (hy : Entry S Y.primary) :
    entryProj F hy 1 = 𝟙 _ := by rw [entryProj_eq, endAsHom_one, entryAct_id]

lemma entryProj_mul (hy : Entry S Y.primary) (a b : ℂ ⊗[ℤ] End Y) :
    entryProj F hy (a * b) = entryProj F hy b ≫ entryProj F hy a := by
  rw [entryProj_eq, entryProj_eq, entryProj_eq, endAsHom_mul, entryAct_comp F hy hy hy]

lemma entryProj_sq (hy : Entry S Y.primary) {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b) :
    entryProj F hy b ≫ entryProj F hy b = entryProj F hy b := by
  rw [← entryProj_mul, hb.eq]

end Present

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
