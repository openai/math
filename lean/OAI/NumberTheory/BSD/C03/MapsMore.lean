module
public import OAI.NumberTheory.BSD.C03.Maps

/-!
# Additive operations with morphisms of bundles; iso algebra
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC} {B D E K : A.Bundle}

namespace Hom

@[simp] theorem zero_comp (f : B ⟶ᵦ D) :
    (0 : D ⟶ᵦ E) ∘ᵦ f = 0 := by ext; simp

@[simp] theorem add_comp (g g' : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (g + g') ∘ᵦ f = (g ∘ᵦ f) + (g' ∘ᵦ f) := by ext; simp

@[simp] theorem comp_zero (g : D ⟶ᵦ E) :
    g ∘ᵦ (0 : B ⟶ᵦ D) = 0 := by ext; simp

@[simp] theorem comp_add (g : D ⟶ᵦ E) (f f' : B ⟶ᵦ D) :
    g ∘ᵦ (f + f') = (g ∘ᵦ f) + (g ∘ᵦ f') := by ext; simp

def compAdd (g : D ⟶ᵦ E) (B : A.Bundle) : (B ⟶ᵦ D) →+ (B ⟶ᵦ E) where
  toFun f := g ∘ᵦ f
  map_zero' := comp_zero g
  map_add' := comp_add g

def precompAdd (f : B ⟶ᵦ D) (E : A.Bundle) : (D ⟶ᵦ E) →+ (B ⟶ᵦ E) where
  toFun g := g ∘ᵦ f
  map_zero' := zero_comp f
  map_add' _ _ := add_comp _ _ _

@[simp] theorem neg_comp (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (-g) ∘ᵦ f = -(g ∘ᵦ f) := map_neg (precompAdd f E) g

@[simp] theorem comp_neg (g : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    g ∘ᵦ (-f) = -(g ∘ᵦ f) := map_neg (compAdd g B) f

@[simp] theorem sub_comp (g g' : D ⟶ᵦ E) (f : B ⟶ᵦ D) :
    (g - g') ∘ᵦ f = (g ∘ᵦ f) - (g' ∘ᵦ f) := map_sub (precompAdd f E) g g'

@[simp] theorem comp_sub (g : D ⟶ᵦ E) (f f' : B ⟶ᵦ D) :
    g ∘ᵦ (f - f') = (g ∘ᵦ f) - (g ∘ᵦ f') := map_sub (compAdd g B) f f'

theorem sum_comp {ι : Type*} (s : Finset ι) (g : ι → (D ⟶ᵦ E)) (f : B ⟶ᵦ D) :
    (∑ i ∈ s, g i) ∘ᵦ f = ∑ i ∈ s, g i ∘ᵦ f := map_sum (precompAdd f E) g s

theorem comp_sum {ι : Type*} (g : D ⟶ᵦ E) (s : Finset ι) (f : ι → (B ⟶ᵦ D)) :
    g ∘ᵦ (∑ i ∈ s, f i) = ∑ i ∈ s, g ∘ᵦ f i := map_sum (compAdd g B) f s

end Hom

namespace Iso

theorem hom_injective : Injective (hom : (B ≅ᵦ D) → _) := by
  intro e e' h
  ext x
  exact DFunLike.congr_fun (congrArg Hom.obj h) x

@[simp] theorem refl_hom : (refl B).hom = B.id := rfl

@[simp] theorem trans_hom (e : B ≅ᵦ D) (e' : D ≅ᵦ E) :
    (e.trans e').hom = e'.hom ∘ᵦ e.hom := rfl

@[simp] theorem trans_refl (e : B ≅ᵦ D) : e.trans (refl D) = e := hom_injective (by simp)

@[simp] theorem refl_trans (e : B ≅ᵦ D) : (refl B).trans e = e := hom_injective (by simp)

@[simp] theorem symm_trans (e : B ≅ᵦ D) : e.symm.trans e = refl D := hom_injective (by simp)

@[simp] theorem trans_symm (e : B ≅ᵦ D) : e.trans e.symm = refl B := hom_injective (by simp)

@[simp] theorem hom_symm_hom_assoc (e : B ≅ᵦ D) (f : E ⟶ᵦ D) :
    e.hom ∘ᵦ e.symm.hom ∘ᵦ f = f := by rw [← Hom.comp_assoc]; simp

@[simp] theorem symm_hom_hom_assoc (e : B ≅ᵦ D) (f : E ⟶ᵦ B) :
    e.symm.hom ∘ᵦ e.hom ∘ᵦ f = f := by rw [← Hom.comp_assoc]; simp

@[simp] theorem cancel_left (e : B ≅ᵦ D) (f g : E ⟶ᵦ B) :
    e.hom ∘ᵦ f = e.hom ∘ᵦ g ↔ f = g := by
  constructor
  · intro h
    rw [← symm_hom_hom_assoc e f, h, symm_hom_hom_assoc]
  · exact congrArg _

@[simp] theorem cancel_right (e : B ≅ᵦ D) (f g : D ⟶ᵦ E) :
    f ∘ᵦ e.hom = g ∘ᵦ e.hom ↔ f = g := by
  constructor
  · intro h
    rw [← Hom.comp_id f, ← e.hom_symm_hom, ← Hom.comp_assoc, h, Hom.comp_assoc]
    simp
  · rintro rfl
    rfl

@[simp] theorem symm_refl : (refl B).symm = refl B := by
  apply hom_injective
  simpa using (refl B).hom_symm_hom

@[simp] theorem symm_symm (e : B ≅ᵦ D) : e.symm.symm = e := by
  apply hom_injective
  rw [← cancel_left e.symm, e.symm.hom_symm_hom, e.symm_hom_hom]

theorem trans_assoc (e : B ≅ᵦ D) (e' : D ≅ᵦ E) (e'' : E ≅ᵦ K) :
    (e.trans e').trans e'' = e.trans (e'.trans e'') :=
  hom_injective (by simp [Hom.comp_assoc])

@[simp] theorem trans_symm_eq (e : B ≅ᵦ D) (e' : D ≅ᵦ E) :
    (e.trans e').symm = e'.symm.trans e.symm := by
  apply hom_injective
  rw [← cancel_right (e.trans e'), symm_hom_hom]
  simp [Hom.comp_assoc]

theorem hom_comp_eq (e : B ≅ᵦ D) (f : E ⟶ᵦ B) (g : E ⟶ᵦ D) :
    e.hom ∘ᵦ f = g ↔ f = e.symm.hom ∘ᵦ g := by
  rw [← cancel_left e f, hom_symm_hom_assoc]

theorem comp_hom_eq (e : B ≅ᵦ D) (f : D ⟶ᵦ E) (g : B ⟶ᵦ E) :
    f ∘ᵦ e.hom = g ↔ f = g ∘ᵦ e.symm.hom := by
  rw [← cancel_right e f, Hom.comp_assoc, symm_hom_hom, Hom.comp_id]

end Iso
end OAI.NumberTheory.BSD.AC.Bundle
