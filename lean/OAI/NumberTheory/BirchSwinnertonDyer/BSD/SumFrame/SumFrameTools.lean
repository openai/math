module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Binary sum frame compatibility
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits MonoidalCategory

noncomputable section
namespace BSD.SumFrame

variable {C : Type*} [Category C] [Preadditive C]
variable {A B X A' B' X' : C}
variable (s : SumFrame A B X) (t : SumFrame A' B' X')

/-- Change of summands induces iso of sums. -/
def mapIso (e : A ≅ A') (f : B ≅ B') : X ≅ X' := s.bin.mapIso t.bin e f

variable (e : A ≅ A') (f : B ≅ B')

theorem mapIso_hom : (s.mapIso t e f).hom = s.bin.map t.bin e.hom f.hom := rfl

theorem mapIso_inv : (s.mapIso t e f).inv = t.bin.map s.bin e.inv f.inv := rfl

@[simp] theorem mapIso_symm : (s.mapIso t e f).symm = t.mapIso s e.symm f.symm := rfl

@[reassoc (attr := simp)] theorem inl_mapIso_hom :
    s.inl ≫ (s.mapIso t e f).hom = e.hom ≫ t.inl :=
  s.bin.inl_map t.bin ..

@[reassoc (attr := simp)] theorem mapIso_hom_fst :
    (s.mapIso t e f).hom ≫ t.fst = s.fst ≫ e.hom :=
  s.bin.map_fst t.bin ..

@[reassoc (attr := simp)] theorem inr_mapIso_hom :
    s.inr ≫ (s.mapIso t e f).hom = f.hom ≫ t.inr :=
  s.bin.inr_map t.bin ..

@[reassoc (attr := simp)] theorem mapIso_hom_snd :
    (s.mapIso t e f).hom ≫ t.snd = s.snd ≫ f.hom :=
  s.bin.map_snd t.bin ..

@[reassoc (attr := simp)] theorem inl_mapIso_inv :
    t.inl ≫ (s.mapIso t e f).inv = e.inv ≫ s.inl :=
  t.bin.inl_map s.bin ..

@[reassoc (attr := simp)] theorem mapIso_inv_fst :
    (s.mapIso t e f).inv ≫ s.fst = t.fst ≫ e.inv :=
  t.bin.map_fst s.bin ..

@[reassoc (attr := simp)] theorem inr_mapIso_inv :
    t.inr ≫ (s.mapIso t e f).inv = f.inv ≫ s.inr :=
  t.bin.inr_map s.bin ..

@[reassoc (attr := simp)] theorem mapIso_inv_snd :
    (s.mapIso t e f).inv ≫ s.snd = t.snd ≫ f.inv :=
  t.bin.map_snd s.bin ..

theorem mapIso_eq (g : X ≅ X')
    (ha : s.inl ≫ g.hom = e.hom ≫ t.inl)
    (hb : s.inr ≫ g.hom = f.hom ≫ t.inr) :
    s.mapIso t e f = g := by
  apply Iso.ext
  exact s.hom_ext' ((s.inl_mapIso_hom ..).trans ha.symm)
    ((s.inr_mapIso_hom ..).trans hb.symm)

@[simp] theorem mapIso_refl : s.mapIso s (.refl _) (.refl _) = .refl _ := by
  apply s.mapIso_eq <;> simp

@[simp] theorem mapIso_trans {A'' B'' X'' : C} (u : SumFrame A'' B'' X'')
    (e' : A' ≅ A'') (f' : B' ≅ B'') :
    s.mapIso t e f ≪≫ t.mapIso u e' f' = s.mapIso u (e ≪≫ e') (f ≪≫ f') := by
  symm
  apply s.mapIso_eq <;> simp

@[simp] theorem swap_mapIso_swap : s.swap.mapIso t.swap f e = s.mapIso t e f := by
  apply mapIso_eq
  · exact s.inr_mapIso_hom ..
  · exact s.inl_mapIso_hom ..

@[simp] theorem mapIso_changePt (g : X ≅ X') :
    s.mapIso (s.changePt g) (.refl _) (.refl _) = g := by
  apply mapIso_eq <;> simp [changePt]

/-- Frames determined by inclusions. -/
theorem of_inclusions {s t : SumFrame A B X} (hl : s.inl = t.inl) (hr : s.inr = t.inr) :
    s = t := by
  have ha : s.fst = t.fst := s.hom_ext'
    (by rw [s.inl_fst, hl, t.inl_fst]) (by rw [s.inr_fst, hr, t.inr_fst])
  have hb : s.snd = t.snd := s.hom_ext'
    (by rw [s.inl_snd, hl, t.inl_snd]) (by rw [s.inr_snd, hr, t.inr_snd])
  cases s; cases t
  cases ha; cases hb; cases hl; cases hr; rfl

section Image

variable {D : Type*} [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]

theorem image_mapIso :
    (s.image F).mapIso (t.image F) (F.mapIso e) (F.mapIso f) = F.mapIso (s.mapIso t e f) := by
  apply mapIso_eq <;> simp only [image_inl, image_inr, Functor.mapIso_hom,
    ← F.map_comp, inl_mapIso_hom, inr_mapIso_hom]

theorem image_swap : (s.swap.image F) = (s.image F).swap := rfl

theorem image_assoc {A₁ A₂ Z : C} (l : SumFrame A₁ A₂ A) (r : SumFrame A₂ B Z) :
    (s.assoc l r).image F = (s.image F).assoc (l.image F) (r.image F) := by
  apply of_inclusions
  · simp [image, assoc]
  · apply (r.image F).hom_ext' <;> simp only [assoc_inr, inl_desc, inr_desc]
    all_goals simp only [image_inl, image_inr, assoc_inr, ← F.map_comp, inl_desc, inr_desc]

end Image

variable [MonoidalCategory C] [MonoidalPreadditive C]

@[simps! -isSimp]
def left (Y : C) : SumFrame (Y ⊗ A) (Y ⊗ B) (Y ⊗ X) :=
  s.image (tensorLeft Y)

@[simps! -isSimp]
def right (Y : C) : SumFrame (A ⊗ Y) (B ⊗ Y) (X ⊗ Y) :=
  s.image (tensorRight Y)

theorem left_swap (Y : C) : s.swap.left Y = (s.left Y).swap := rfl

theorem right_swap (Y : C) : s.swap.right Y = (s.right Y).swap := rfl

theorem braid (Y : C) [BraidedCategory C] :
    (s.left Y).mapIso (s.right Y) (β_ _ _) (β_ _ _) = β_ _ _ := by
  apply mapIso_eq
  · simp [left_inl, right_inl]
  · simp [left_inr, right_inr]

theorem braid' (Y : C) [BraidedCategory C] :
    (s.right Y).mapIso (s.left Y) (β_ _ _) (β_ _ _) = β_ _ _ := by
  apply mapIso_eq
  · simp [left_inl, right_inl]
  · simp [left_inr, right_inr]

theorem left_tensorIso {Y Y' : C} (g : Y ≅ Y') :
    (s.left Y).mapIso (t.left Y') (g ⊗ᵢ e) (g ⊗ᵢ f) = g ⊗ᵢ s.mapIso t e f := by
  apply mapIso_eq <;>
    simp only [left_inl, left_inr, tensorIso_hom, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      inl_mapIso_hom, inr_mapIso_hom]

theorem right_tensorIso {Y Y' : C} (g : Y ≅ Y') :
    (s.right Y).mapIso (t.right Y') (e ⊗ᵢ g) (f ⊗ᵢ g) = s.mapIso t e f ⊗ᵢ g := by
  apply mapIso_eq <;>
    simp only [right_inl, right_inr, tensorIso_hom, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      inl_mapIso_hom, inr_mapIso_hom]

open CategoryTheory.Functor.Monoidal

theorem leftUnitor :
    (s.left (𝟙_ C)).mapIso s (λ_ _) (λ_ _) = λ_ _ := by
  apply mapIso_eq
  · simp [left_inl]
  · simp [left_inr]

theorem left_μIso {D : Type*} [Category D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (Y : C) :
    ((s.image F).left (F.obj Y)).mapIso ((s.left Y).image F)
      (μIso F Y A) (μIso F Y B) = μIso F Y X := by
  apply mapIso_eq
  · simp [left_inl, image_inl]
  · simp [left_inr, image_inr]

theorem rightUnitor :
    (s.right (𝟙_ C)).mapIso s (ρ_ _) (ρ_ _) = ρ_ _ := by
  apply mapIso_eq
  · simp [right_inl]
  · simp [right_inr]

theorem right_μIso {D : Type*} [Category D] [Preadditive D]
    [MonoidalCategory D] [MonoidalPreadditive D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (Y : C) :
    ((s.image F).right (F.obj Y)).mapIso ((s.right Y).image F)
      (μIso F A Y) (μIso F B Y) = μIso F X Y := by
  apply mapIso_eq
  · simp [right_inl, image_inl]
  · simp [right_inr, image_inr]

theorem left_left (Y Z : C) :
    (s.left (Y ⊗ Z)).mapIso ((s.left Z).left Y) (α_ _ _ _) (α_ _ _ _) = α_ _ _ _ := by
  apply mapIso_eq
  · simp [left_inl]
  · simp [left_inr]

theorem right_left (Y Z : C) :
    ((s.left Y).right Z).mapIso ((s.right Z).left Y) (α_ _ _ _) (α_ _ _ _) = α_ _ _ _ := by
  apply mapIso_eq
  · simp [left_inl, right_inl]
  · simp [left_inr, right_inr]

theorem right_right (Y Z : C) :
    ((s.right Y).right Z).mapIso (s.right (Y ⊗ Z)) (α_ _ _ _) (α_ _ _ _) = α_ _ _ _ := by
  apply mapIso_eq
  · simp [right_inl]
  · simp [right_inr]

end BSD.SumFrame

end
end OAI.NumberTheory.BirchSwinnertonDyer
