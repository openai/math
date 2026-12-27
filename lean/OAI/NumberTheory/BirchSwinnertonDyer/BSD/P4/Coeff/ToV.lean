module
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops

/-!
# Coefficient maps on rational local realizations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix

namespace BSD.P4.Coeff

open Common

variable {X Y Z : Coeff} (p ℓ : Nat.Primes)

abbrev Hom.atPrimeV (f : X ⟶ Y) : (X.atPrime p ℓ).V ⟶ (Y.atPrime p ℓ).V :=
  (f.isEquivariant.atPrime p ℓ).Vhom

abbrev Hom.localV (f : X ⟶ Y) : (X.localRep p).V ⟶ (Y.localRep p).V :=
  f.atPrimeV p p

lemma Hom.atPrimeV_apply (f : X ⟶ Y) (x : (X.atPrime p ℓ).V) :
    f.atPrimeV p ℓ x = f.matrix.castInt ℚ_[ℓ] *ᵥ x := by
  rfl

lemma id_atPrimeV : Hom.atPrimeV p ℓ (𝟙 X) = 𝟙 _ := by
  apply CRep.hom_ext
  intro x
  rw [Hom.atPrimeV_apply, id_matrix, castInt_one, one_mulVec]
  rfl

lemma comp_atPrimeV (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).atPrimeV p ℓ = f.atPrimeV p ℓ ≫ g.atPrimeV p ℓ := by
  apply CRep.hom_ext
  intro x
  rw [Hom.atPrimeV_apply, CRep.hom_comp, LinearMap.comp_apply, Hom.atPrimeV_apply,
    Hom.atPrimeV_apply, mulVec_mulVec, comp_matrix, castInt_mul]

lemma zero_atPrimeV : (0 : X ⟶ Y).atPrimeV p ℓ = 0 := by
  apply CRep.hom_ext
  intro x
  rw [Hom.atPrimeV_apply, zero_matrix, castInt_zero, zero_mulVec]
  rfl

lemma add_atPrimeV (f g : X ⟶ Y) : (f + g).atPrimeV p ℓ = f.atPrimeV p ℓ + g.atPrimeV p ℓ := by
  apply CRep.hom_ext
  intro x
  rw [Hom.atPrimeV_apply, CRep.hom_add, LinearMap.add_apply, Hom.atPrimeV_apply,
    Hom.atPrimeV_apply, add_matrix, castInt_add, add_mulVec]

def atPrimeV : Coeff ⥤ CRep ℚ_[ℓ] (GalAbs ℚ_[p]) where
  obj X := (X.atPrime p ℓ).V
  map f := f.atPrimeV p ℓ
  map_id _ := id_atPrimeV p ℓ
  map_comp f g := comp_atPrimeV p ℓ f g

instance : (atPrimeV p ℓ).Additive where
  map_add := add_atPrimeV p ℓ _ _

lemma Hom.localV_apply (f : X ⟶ Y) (x : (X.localRep p).V) :
    f.localV p x = f.matrix.castInt ℚ_[p] *ᵥ x :=
  f.atPrimeV_apply p p x

lemma id_localV : Hom.localV p (𝟙 X) = 𝟙 _ :=
  id_atPrimeV p p

lemma comp_localV (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).localV p = f.localV p ≫ g.localV p :=
  comp_atPrimeV p p f g

lemma zero_localV : (0 : X ⟶ Y).localV p = 0 :=
  zero_atPrimeV p p

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
