module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame

/-!
# Shear isomorphisms in explicit binary sums

`s.shearIso f` is the shear adding f(left) to right in a sum with frame `s`.
For the opposite direction use `s.swap.shearIso`.
(`s.shear` in `SumFrame` is *data of a new frame*, via such
an opposite-direction shear.)
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.SumFrame

noncomputable section

variable {C : Type*} [Category C] [Preadditive C]
  {A B T : C} (s : SumFrame A B T) (f : A ⟶ B)

/-- Add f(left) to right. -/
@[simps -isSimp]
def shearIso : T ≅ T where
  hom := 𝟙 _ + s.fst ≫ f ≫ s.inr
  inv := 𝟙 _ - s.fst ≫ f ≫ s.inr
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp]
lemma shearIso_zero : s.shearIso 0 = Iso.refl _ := by
  ext; simp [shearIso]

lemma shearIso_neg : s.shearIso (-f) = (s.shearIso f).symm := by
  ext; simp [shearIso, sub_eq_add_neg]

lemma shearIso_add (g : A ⟶ B) :
    s.shearIso (f + g) = s.shearIso f ≪≫ s.shearIso g := by
  ext; simp [shearIso, add_assoc]


@[reassoc (attr := simp)]
lemma shearIso_hom_fst :
    (s.shearIso f).hom ≫ s.fst = s.fst := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma shearIso_hom_snd :
    (s.shearIso f).hom ≫ s.snd = s.snd + s.fst ≫ f := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma inl_shearIso_hom :
    s.inl ≫ (s.shearIso f).hom = s.inl + f ≫ s.inr := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma inr_shearIso_hom :
    s.inr ≫ (s.shearIso f).hom = s.inr := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma shearIso_inv_fst :
    (s.shearIso f).inv ≫ s.fst = s.fst := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma shearIso_inv_snd :
    (s.shearIso f).inv ≫ s.snd = s.snd - s.fst ≫ f := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma inl_shearIso_inv :
    s.inl ≫ (s.shearIso f).inv = s.inl - f ≫ s.inr := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma inr_shearIso_inv :
    s.inr ≫ (s.shearIso f).inv = s.inr := by
  simp [shearIso]

@[reassoc (attr := simp)]
lemma swap_shearIso_hom_fst (f : B ⟶ A) :
    (s.swap.shearIso f).hom ≫ s.fst = s.fst + s.snd ≫ f := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma swap_shearIso_hom_snd (f : B ⟶ A) :
    (s.swap.shearIso f).hom ≫ s.snd = s.snd := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma inl_swap_shearIso_hom (f : B ⟶ A) :
    s.inl ≫ (s.swap.shearIso f).hom = s.inl := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma inr_swap_shearIso_hom (f : B ⟶ A) :
    s.inr ≫ (s.swap.shearIso f).hom = s.inr + f ≫ s.inl := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma swap_shearIso_inv_fst (f : B ⟶ A) :
    (s.swap.shearIso f).inv ≫ s.fst = s.fst - s.snd ≫ f := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma swap_shearIso_inv_snd (f : B ⟶ A) :
    (s.swap.shearIso f).inv ≫ s.snd = s.snd := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma inl_swap_shearIso_inv (f : B ⟶ A) :
    s.inl ≫ (s.swap.shearIso f).inv = s.inl := by
  simp [swap, shearIso]

@[reassoc (attr := simp)]
lemma inr_swap_shearIso_inv (f : B ⟶ A) :
    s.inr ≫ (s.swap.shearIso f).inv = s.inr - f ≫ s.inl := by
  simp [swap, shearIso]

lemma map_shearIso {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] :
    F.mapIso (s.shearIso f) = (s.image F).shearIso (F.map f) := by
  ext; simp [shearIso, image]

end

end BSD.SumFrame

end OAI.NumberTheory.BirchSwinnertonDyer
