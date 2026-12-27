module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.RHom

/-!
# Rational isomorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open BSD.SharedCat

namespace BSD.P2.H

attribute [-simp] End.one_def End.mul_def

universe u
variable {A : Arith.{u}} {U V W X Y Z X' Y' Z' : A.C}

open RHom (assoc)

/-- Rational isomorphism. -/
structure RIso (X Y : A.C) where
  hom : RHom X Y
  inv : RHom Y X
  hom_inv : hom ≫ᵣ inv = 1
  inv_hom : inv ≫ᵣ hom = 1

namespace RIso

attribute [simp] hom_inv inv_hom

@[simp] lemma hom_inv_assoc (e : RIso X Y) (f : RHom X Z) : e.hom ≫ᵣ e.inv ≫ᵣ f = f := by
  rw [← assoc, hom_inv, RHom.one_comp]

@[simp] lemma inv_hom_assoc (e : RIso X Y) (f : RHom Y Z) : e.inv ≫ᵣ e.hom ≫ᵣ f = f := by
  rw [← assoc, inv_hom, RHom.one_comp]

@[ext] lemma ext {e e' : RIso X Y} (h : e.hom = e'.hom) : e = e' := by
  have : e.inv = e'.inv := by
    rw [← inv_hom_assoc e e'.inv, h, hom_inv, RHom.comp_one]
  cases e; cases e'
  congr

lemma hom_injective : Function.Injective (hom : RIso X Y → _) := fun _ _ => RIso.ext

def gen (e : RIso X Y) : A.η.obj X ≅ A.η.obj Y where
  hom := e.hom.gen
  inv := e.inv.gen
  hom_inv_id := congrArg RHom.gen e.hom_inv
  inv_hom_id := congrArg RHom.gen e.inv_hom

@[simp] lemma gen_hom (e : RIso X Y) : e.gen.hom = e.hom.gen := rfl
@[simp] lemma gen_inv (e : RIso X Y) : e.gen.inv = e.inv.gen := rfl

instance (e : RIso X Y) : IsIso e.hom.gen := inferInstanceAs (IsIso e.gen.hom)
instance (e : RIso X Y) : IsIso e.inv.gen := inferInstanceAs (IsIso e.gen.inv)

@[reassoc (attr := simp)] lemma hom_inv_gen (e : RIso X Y) :
    e.hom.gen ≫ e.inv.gen = 𝟙 _ := e.gen.hom_inv_id

@[reassoc (attr := simp)] lemma inv_hom_gen (e : RIso X Y) :
    e.inv.gen ≫ e.hom.gen = 𝟙 _ := e.gen.inv_hom_id

abbrev push (e : RIso X Y) (S : Cut X) := e.hom.push S
abbrev pull (e : RIso X Y) (S : Cut Y) := e.hom.pull S

@[simps] def refl (X : A.C) : RIso X X :=
  ⟨1,1,by simp,by simp⟩

@[simps] def symm (e : RIso X Y) : RIso Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

@[simps] def trans (e : RIso X Y) (g : RIso Y Z) : RIso X Z :=
  ⟨e.hom ≫ᵣ g.hom, g.inv ≫ᵣ e.inv, by simp, by simp⟩

@[simp] lemma trans_refl (e : RIso X Y) : e.trans (refl Y) = e := RIso.ext (RHom.comp_one ..)
@[simp] lemma refl_trans (e : RIso X Y) : (refl X).trans e = e := RIso.ext (RHom.one_comp ..)

@[simp] lemma trans_assoc (e : RIso X Y) (g : RIso Y Z) (h : RIso Z W) :
    (e.trans g).trans h = e.trans (g.trans h) := RIso.ext (assoc ..)

@[simp] lemma trans_symm (e : RIso X Y) : e.trans e.symm = refl _ := RIso.ext e.hom_inv
@[simp] lemma symm_trans (e : RIso X Y) : e.symm.trans e = refl _ := RIso.ext e.inv_hom
@[simp] lemma symm_symm (e : RIso X Y) : e.symm.symm = e := rfl
@[simp] lemma symm_refl (X : A.C) : (refl X).symm = refl X := rfl
lemma symm_trans_eq (e : RIso X Y) (g : RIso Y Z) :
    (e.trans g).symm = g.symm.trans e.symm := rfl

@[simp] lemma trans_symm_assoc (e : RIso X Y) (g : RIso X Z) :
    e.trans (e.symm.trans g) = g := RIso.ext (hom_inv_assoc ..)

@[simp] lemma symm_trans_assoc (e : RIso X Y) (g : RIso Y Z) :
    e.symm.trans (e.trans g) = g := RIso.ext (inv_hom_assoc ..)

instance : Group (RIso X X) where
  mul e f := f.trans e
  one := refl X
  mul_assoc _ _ _ := (trans_assoc ..).symm
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := trans_symm

lemma one_def : (1 : RIso X X) = refl _ := rfl
lemma mul_def (e g : RIso X X) : e*g = g.trans e := rfl
lemma inv_def (e : RIso X X) : e⁻¹ = e.symm := rfl

@[simp] lemma one_hom : (1 : RIso X X).hom = 1 := rfl
@[simp] lemma mul_hom (e g : RIso X X) : (e*g).hom = e.hom*g.hom := rfl
@[simp] lemma inv_hom_eq (e : RIso X X) : (e⁻¹).hom = e.inv := rfl

@[simp] lemma one_inv : (1 : RIso X X).inv = 1 := rfl
@[simp] lemma mul_inv (e g : RIso X X) : (e*g).inv = g.inv*e.inv := rfl
@[simp] lemma inv_inv_eq (e : RIso X X) : (e⁻¹).inv = e.hom := rfl

@[simp] lemma hom_mul_inv (e : RIso X X) : e.hom*e.inv = 1 := e.inv_hom
@[simp] lemma inv_mul_hom (e : RIso X X) : e.inv*e.hom = 1 := e.hom_inv

@[simps] def homMon (X : A.C) : RIso X X →* RHom X X where
  toFun := hom
  map_one' := one_hom
  map_mul' := mul_hom

def unit (e : RIso X X) : (RHom X X)ˣ :=
  ⟨e.hom, e.inv, e.hom_mul_inv, e.inv_mul_hom⟩

@[simp] lemma coe_unit (e : RIso X X) : (e.unit : RHom X X) = e.hom := rfl
@[simp] lemma coe_inv_unit (e : RIso X X) : (↑(e.unit)⁻¹ : RHom X X) = e.inv := rfl

@[simps] def ofUnit (u : (RHom X X)ˣ) : RIso X X :=
  ⟨u, ↑u⁻¹, u.inv_val, u.val_inv⟩

@[simp] lemma ofUnit_unit (e : RIso X X) : ofUnit e.unit = e := rfl
@[simp] lemma unit_ofUnit (u : (RHom X X)ˣ) : (ofUnit u).unit = u := rfl

def unitEquiv (X : A.C) : RIso X X ≃* (RHom X X)ˣ where
  toFun := unit
  invFun := ofUnit
  left_inv := ofUnit_unit
  right_inv := unit_ofUnit
  map_mul' _ _ := rfl

lemma isUnit_hom (e : RIso X X) : IsUnit e.hom := ⟨e.unit,rfl⟩
lemma commute_iff (e g : RIso X X) :
    Commute e g ↔ Commute e.hom g.hom :=
  hom_injective.eq_iff.symm

lemma commute_inv_of_commute_hom {e : RIso X X} {g : RHom X X}
    (h : Commute g e.hom) : Commute g e.inv :=
  (show Commute g ↑e.unit from h).units_inv_right

@[simps] def map (i : X ≅ Y) : RIso X Y where
  hom := RHom.map i.hom
  inv := RHom.map i.inv
  hom_inv := by rw [← RHom.map_comp, i.hom_inv_id, RHom.map_id]
  inv_hom := by rw [← RHom.map_comp, i.inv_hom_id, RHom.map_id]

@[simp] lemma map_refl (X : A.C) : map (Iso.refl X) = refl _ := RIso.ext (RHom.map_id ..)

@[simp] lemma map_trans (i : X ≅ Y) (j : Y ≅ Z) :
    map (i ≪≫ j) = (map i).trans (map j) := RIso.ext (RHom.map_comp ..)

@[simp] lemma map_symm (i : X ≅ Y) : map i.symm = (map i).symm := rfl

lemma cancel_hom (e : RIso X Y) (f g : RHom Z X) :
    f ≫ᵣ e.hom = g ≫ᵣ e.hom ↔ f = g :=
  ⟨fun h => by simpa using congrArg (· ≫ᵣ e.inv) h, fun h => by rw [h]⟩

lemma cancel_hom' (e : RIso X Y) (f g : RHom Y Z) :
    e.hom ≫ᵣ f = e.hom ≫ᵣ g ↔ f = g :=
  ⟨fun h => by simpa using congrArg (e.inv ≫ᵣ ·) h, fun h => by rw [h]⟩

end RIso

namespace RHom

/-- Inverting a generically invertible rational map. -/
def asRIso (f : RHom X Y) [IsIso f.gen] : RIso X Y where
  hom := f
  inv := { gen := inv f.gen
           span := by
             obtain ⟨W,p,q,ep,h⟩ := f.span
             exact ⟨W, q, p, by rw [h]; infer_instance, by simp [h]⟩ }
  hom_inv := RHom.ext (IsIso.hom_inv_id _)
  inv_hom := RHom.ext (IsIso.inv_hom_id _)

@[simp] lemma asRIso_hom (f : RHom X Y) [IsIso f.gen] : f.asRIso.hom = f := rfl

@[simp] lemma asRIso_inv_gen (f : RHom X Y) [IsIso f.gen] : f.asRIso.inv.gen = inv f.gen := rfl

lemma isUnit_iff (f : RHom X X) : IsUnit f ↔ IsIso f.gen := by
  constructor
  · rintro ⟨u,rfl⟩
    exact inferInstanceAs (IsIso (RIso.ofUnit u).hom.gen)
  · intro _
    exact f.asRIso.isUnit_hom

end RHom

namespace RIso

def mkIso (p : X ⟶ Y) [IsIso (A.η.map p)] : RIso X Y :=
  have : IsIso (RHom.map p).gen := by simpa
  (RHom.map p).asRIso

@[simp] lemma mkIso_hom (p : X ⟶ Y) [IsIso (A.η.map p)] :
    (mkIso p).hom = RHom.map p := rfl

@[simps] def tensor (e : RIso X Y) (g : RIso X' Y') : RIso (X⊗X') (Y⊗Y') where
  hom := e.hom.tensor g.hom
  inv := e.inv.tensor g.inv
  hom_inv := by simp [RHom.tensor_comp]
  inv_hom := by simp [RHom.tensor_comp]

@[simp] lemma tensor_refl_refl (X Y : A.C) :
    (refl X).tensor (refl Y) = refl (X⊗Y) := RIso.ext RHom.tensor_one_one

lemma tensor_trans (e : RIso X Y) (e' : RIso X' Y') (g : RIso Y Z) (g' : RIso Y' Z') :
    (e.tensor e').trans (g.tensor g') = (e.trans g).tensor (e'.trans g') :=
  RIso.ext (RHom.tensor_comp ..)

lemma tensor_mul (e : RIso X X) (e' : RIso X' X') (g : RIso X X) (g' : RIso X' X') :
    (e*g).tensor (e'*g') = e.tensor e' * g.tensor g' := RIso.ext (RHom.tensor_mul ..)

lemma map_tensorIso (i : X ≅ Y) (j : X' ≅ Y') :
    map (tensorIso i j) = (map i).tensor (map j) :=
  RIso.ext (RHom.map_tensorHom ..)

def left (X : A.C) (e : RIso Y Z) : RIso (X⊗Y) (X⊗Z) :=
  tensor (refl X) e

@[simp] lemma left_hom (X : A.C) (e : RIso Y Z) :
    (left X e).hom = e.hom.left X := rfl

@[simp] lemma left_inv (X : A.C) (e : RIso Y Z) :
    (left X e).inv = e.inv.left X := rfl

lemma map_whiskerLeftIso (X : A.C) (i : Y ≅ Z) :
    map (whiskerLeftIso X i) = left X (map i) :=
  RIso.ext (RHom.map_whiskerLeft ..)

@[simp] lemma left_refl (X Y : A.C) : left X (refl Y) = refl _ := tensor_refl_refl ..

@[simp] lemma left_trans (X : A.C) (e : RIso Y Z) (g : RIso Z W) :
    left X (e.trans g) = (e.left X).trans (g.left X) :=
  RIso.ext (RHom.left_comp ..)

@[simp] lemma left_mul (X : A.C) (e g : RIso Y Y) :
    left X (e*g) = e.left X * g.left X := left_trans ..

def right (e : RIso Y Z) (X : A.C) : RIso (Y⊗X) (Z⊗X) :=
  tensor e (refl X)

@[simp] lemma right_hom (e : RIso Y Z) (X : A.C) :
    (right e X).hom = e.hom.right X := rfl

@[simp] lemma right_inv (e : RIso Y Z) (X : A.C) :
    (right e X).inv = e.inv.right X := rfl

lemma map_whiskerRightIso (i : Y ≅ Z) (X : A.C) :
    map (whiskerRightIso i X) = right (map i) X :=
  RIso.ext (RHom.map_whiskerRight ..)

@[simp] lemma right_refl (Y X : A.C) : right (refl Y) X = refl _ := tensor_refl_refl ..

@[simp] lemma right_trans (e : RIso Y Z) (g : RIso Z W) (X : A.C) :
    right (e.trans g) X = (e.right X).trans (g.right X) :=
  RIso.ext (RHom.right_comp ..)

@[simp] lemma right_mul (e g : RIso Y Y) (X : A.C) :
    right (e*g) X = e.right X * g.right X := right_trans ..

/-- Conjugation by a rational isomorphism. -/
def conj (e : RIso X Y) : RHom X X ≃+* RHom Y Y where
  toFun f := e.inv ≫ᵣ f ≫ᵣ e.hom
  invFun f := e.hom ≫ᵣ f ≫ᵣ e.inv
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' _ _ := by simp [RHom.mul_def]
  map_add' _ _ := by simp [RHom.add_comp, RHom.comp_add]

def conjIso (e : RIso X Y) : RIso X X ≃* RIso Y Y where
  toFun f := e.symm.trans (f.trans e)
  invFun f := e.trans (f.trans e.symm)
  left_inv _ := by simp
  right_inv _ := by simp
  map_mul' _ _ := by simp [mul_def]

@[simp] lemma conjIso_hom (e : RIso X Y) (f : RIso X X) :
    (e.conjIso f).hom = e.conj f.hom := rfl

@[simp] lemma conjIso_inv (e : RIso X Y) (f : RIso X X) :
    (e.conjIso f).inv = e.conj f.inv := by
  change (e.inv ≫ᵣ f.inv) ≫ᵣ e.hom = _
  rw [assoc]; rfl

lemma conj_apply (e : RIso X Y) (f : RHom X X) :
    e.conj f = e.inv ≫ᵣ f ≫ᵣ e.hom := rfl

lemma conjIso_apply (e : RIso X Y) (f : RIso X X) :
    e.conjIso f = e.symm.trans (f.trans e) := rfl

lemma conj_symm (e : RIso X Y) : e.conj.symm = e.symm.conj := rfl

lemma conjIso_symm (e : RIso X Y) : e.conjIso.symm = e.symm.conjIso := rfl

lemma conj_eq_iff (e : RIso X Y) (f : RHom X X) (g : RHom Y Y) :
    e.conj f = g ↔ f ≫ᵣ e.hom = e.hom ≫ᵣ g := by
  rw [← e.cancel_hom', conj_apply, hom_inv_assoc]

@[simp] lemma refl_conj (f : RHom X X) : (refl X).conj f = f := by simp [conj_apply]

@[simp] lemma trans_conj (e : RIso X Y) (g : RIso Y Z) (f : RHom X X) :
    (e.trans g).conj f = g.conj (e.conj f) := by simp [conj_apply]

@[simp] lemma symm_conj_conj (e : RIso X Y) (f : RHom X X) :
    e.symm.conj (e.conj f) = f := e.conj.symm_apply_apply _

@[simp] lemma conj_symm_conj (e : RIso X Y) (f : RHom Y Y) :
    e.conj (e.symm.conj f) = f := e.conj.apply_symm_apply _

lemma tensor_conj (e : RIso X Y) (e' : RIso X' Y') (f : RHom X X) (f' : RHom X' X') :
    (e.tensor e').conj (f.tensor f') = (e.conj f).tensor (e'.conj f') := by
  simp [conj_apply, RHom.tensor_comp]

lemma tensor_conj_left (e : RIso X Y) (e' : RIso X' Y') (f : RHom X' X') :
    (e.tensor e').conj (f.left X) = (e'.conj f).left Y := by
  simp [RHom.left, tensor_conj]

lemma tensor_conj_right (e : RIso X Y) (e' : RIso X' Y') (f : RHom X X) :
    (e.tensor e').conj (f.right X') = (e.conj f).right Y' := by
  simp [RHom.right, tensor_conj]

lemma conj_braiding (f : RHom X X) (g : RHom Y Y) :
    (map (β_ _ _)).conj (f.tensor g) = g.tensor f :=
  (conj_eq_iff ..).mpr (RHom.braiding ..)

lemma conj_associator (f : RHom X X) (g : RHom Y Y) (h : RHom Z Z) :
    (map (α_ _ _ _)).conj ((f.tensor g).tensor h) = f.tensor (g.tensor h) :=
  (conj_eq_iff ..).mpr (RHom.associator ..)

lemma conj_map (i : X ≅ Y) (p : X ⟶ X) :
    (map i).conj (RHom.map p) = RHom.map (i.inv ≫ p ≫ i.hom) := by
  simp [conj_apply]

lemma conjIso_map (i : X ≅ Y) (j : X ≅ X) :
    (map i).conjIso (map j) = map (i.symm ≪≫ j ≪≫ i) := by
  simp [conjIso_apply]

end RIso
end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
