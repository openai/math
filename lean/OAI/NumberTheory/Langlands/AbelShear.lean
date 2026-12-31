module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Shears

Lower triangular row operations on a biproduct.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.bip

open scoped Ac
variable {C : Ac} {A B D : C}

/-- The isomorphism (a,b) ↦ (a,b+fa). -/
def shear (f : Mor A B) : IsoA (bip A B) (bip A B) where
  hom := lift fst (snd + fst ≫ₐ f)
  inv := lift fst (snd + fst ≫ₐ (-f))
  hom_inv := by apply ext_in <;> simp [Mor.seq_add]
  inv_hom := by apply ext_in <;> simp [Mor.seq_add]

@[simp] theorem shear_zero (A B : C) : shear (0 : Mor A B) = IsoA.refl _ :=
  IsoA.ext (by simp [shear])

theorem shear_add (f g : Mor A B) : shear (f + g) = (shear f).trans (shear g) :=
  IsoA.ext (by apply ext_in <;> simp [shear, Mor.seq_add, add_assoc])

theorem shear_neg (f : Mor A B) : shear (-f) = (shear f).symm := IsoA.ext rfl

@[simp] theorem shear_hom_fst (f : Mor A B) : (shear f).hom ≫ₐ fst = fst := by
  simp [shear]

@[simp] theorem shear_hom_snd (f : Mor A B) : (shear f).hom ≫ₐ snd = snd + fst ≫ₐ f := by
  simp [shear]

@[simp] theorem inl_shear_hom (f : Mor A B) : inl ≫ₐ (shear f).hom = inl + f ≫ₐ inr := by
  apply ext_in <;> simp [Mor.seq_add, Mor.add_seq]

@[simp] theorem inr_shear_hom (f : Mor A B) : inr ≫ₐ (shear f).hom = inr := by
  apply ext_in <;> simp [Mor.seq_add]

@[simp] theorem shear_hom_fst_seq (f : Mor A B) (g : Mor A D) :
    (shear f).hom ≫ₐ fst ≫ₐ g = fst ≫ₐ g := by rw [← Mor.seq_assoc, shear_hom_fst]

theorem shear_hom_snd_seq (f : Mor A B) (g : Mor B D) :
    (shear f).hom ≫ₐ snd ≫ₐ g = snd ≫ₐ g + fst ≫ₐ f ≫ₐ g := by
  rw [← Mor.seq_assoc, shear_hom_snd, Mor.add_seq, Mor.seq_assoc]

theorem inl_shear_hom_seq (f : Mor A B) (g : Mor (bip A B) D) :
    inl ≫ₐ (shear f).hom ≫ₐ g = inl ≫ₐ g + f ≫ₐ inr ≫ₐ g := by
  rw [← Mor.seq_assoc, inl_shear_hom, Mor.add_seq, Mor.seq_assoc]

@[simp] theorem inr_shear_hom_seq (f : Mor A B) (g : Mor (bip A B) D) :
    inr ≫ₐ (shear f).hom ≫ₐ g = inr ≫ₐ g := by rw [← Mor.seq_assoc, inr_shear_hom]

end OAI.NumberTheory.Langlands.bip
