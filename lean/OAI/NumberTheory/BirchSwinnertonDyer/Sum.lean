module

public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Maps for direct sums -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace Matrix
open _root_.Matrix
variable {m n k : Type*} (R : Type*) [Ring R]

@[simp] theorem castInt_fromRows (a : Matrix m k ℤ) (b : Matrix n k ℤ) :
    (fromRows a b).castInt R = fromRows (a.castInt R) (b.castInt R) :=
  fromRows_map ..

@[simp] theorem castInt_fromCols (a : Matrix k m ℤ) (b : Matrix k n ℤ) :
    (fromCols a b).castInt R = fromCols (a.castInt R) (b.castInt R) :=
  fromCols_map ..

end Matrix

namespace BSD.P4.Coeff

variable {A B C : Coeff}

theorem IsEquivariant.fromRows {f : Matrix A.ι C.ι ℤ} {g : Matrix B.ι C.ι ℤ}
    (hf : C.IsEquivariant A f) (hg : C.IsEquivariant B g) :
    C.IsEquivariant (A.sum B) (.fromRows f g) := by
  intro p σ
  rw [sum_act, Matrix.castInt_fromRows, Matrix.fromBlocks_mul_fromRows,
    Matrix.fromRows_mul, hf p σ, hg p σ]
  simp

theorem IsEquivariant.fromCols {f : Matrix C.ι A.ι ℤ} {g : Matrix C.ι B.ι ℤ}
    (hf : A.IsEquivariant C f) (hg : B.IsEquivariant C g) :
    (A.sum B).IsEquivariant C (.fromCols f g) := by
  intro p σ
  rw [sum_act, Matrix.castInt_fromCols, Matrix.fromCols_mul_fromBlocks,
    Matrix.mul_fromCols, hf p σ, hg p σ]
  simp

/-- Pair maps to a direct sum. -/
@[simps] def lift (f : C ⟶ A) (g : C ⟶ B) : C ⟶ A.sum B :=
  ⟨_, f.isEquivariant.fromRows g.isEquivariant⟩

/-- Pair maps from a direct sum. -/
@[simps] def desc (f : A ⟶ C) (g : B ⟶ C) : A.sum B ⟶ C :=
  ⟨_, f.isEquivariant.fromCols g.isEquivariant⟩

variable (A B)

/-- Left inclusion. -/
@[simps!] def inl : A ⟶ A.sum B := lift (𝟙 A) 0

/-- Right inclusion. -/
@[simps!] def inr : B ⟶ A.sum B := lift 0 (𝟙 B)

/-- Left projection. -/
@[simps!] def fst : A.sum B ⟶ A := desc (𝟙 A) 0

/-- Right projection. -/
@[simps!] def snd : A.sum B ⟶ B := desc 0 (𝟙 B)

variable {A B}

theorem lift_desc {D : Coeff} (f : C ⟶ A) (g : C ⟶ B) (f' : A ⟶ D) (g' : B ⟶ D) :
    lift f g ≫ desc f' g' = f ≫ f' + g ≫ g' :=
  hom_ext (Matrix.fromCols_mul_fromRows ..)

@[reassoc (attr := simp)]
theorem lift_fst (f : C ⟶ A) (g : C ⟶ B) : lift f g ≫ fst A B = f := by
  simp [fst, lift_desc]

@[reassoc (attr := simp)]
theorem lift_snd (f : C ⟶ A) (g : C ⟶ B) : lift f g ≫ snd A B = g := by
  simp [snd, lift_desc]

@[reassoc (attr := simp)]
theorem inl_desc (f : A ⟶ C) (g : B ⟶ C) : inl A B ≫ desc f g = f := by
  simp [inl, lift_desc]

@[reassoc (attr := simp)]
theorem inr_desc (f : A ⟶ C) (g : B ⟶ C) : inr A B ≫ desc f g = g := by
  simp [inr, lift_desc]

variable (A B)

@[reassoc (attr := simp)] theorem inl_fst : inl A B ≫ fst A B = 𝟙 A := lift_fst ..
@[reassoc (attr := simp)] theorem inr_fst : inr A B ≫ fst A B = 0 := lift_fst ..
@[reassoc (attr := simp)] theorem inl_snd : inl A B ≫ snd A B = 0 := lift_snd ..
@[reassoc (attr := simp)] theorem inr_snd : inr A B ≫ snd A B = 𝟙 B := lift_snd ..

@[simp] theorem fst_inl_add_snd_inr :
    fst A B ≫ inl A B + snd A B ≫ inr A B = 𝟙 (A.sum B) := by
  apply hom_ext
  rw [add_matrix, comp_matrix, comp_matrix, id_matrix, inl_matrix, inr_matrix,
    fst_matrix, snd_matrix, Matrix.fromRows_mul_fromCols, Matrix.fromRows_mul_fromCols,
    Matrix.fromBlocks_add]
  simp [Matrix.fromBlocks_one]

variable {A B}

theorem sum_hom_ext {f g : C ⟶ A.sum B}
    (h₁ : f ≫ fst A B = g ≫ fst A B) (h₂ : f ≫ snd A B = g ≫ snd A B) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← fst_inl_add_snd_inr,
    Preadditive.comp_add, Preadditive.comp_add]
  simp only [← Category.assoc, h₁, h₂]

theorem sum_hom_ext' {f g : A.sum B ⟶ C}
    (h₁ : inl A B ≫ f = inl A B ≫ g) (h₂ : inr A B ≫ f = inr A B ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← fst_inl_add_snd_inr,
    Preadditive.add_comp, Preadditive.add_comp]
  simp only [Category.assoc, h₁, h₂]

variable {A' B' : Coeff} (f : A ⟶ A') (g : B ⟶ B')

@[reassoc (attr := simp)] theorem inl_sum : inl A B ≫ f.sum g = f ≫ inl A' B' := by
  apply hom_ext
  rw [comp_matrix, comp_matrix, inl_matrix, inl_matrix, Hom.sum_matrix,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
  simp

@[reassoc (attr := simp)] theorem inr_sum : inr A B ≫ f.sum g = g ≫ inr A' B' := by
  apply hom_ext
  rw [comp_matrix, comp_matrix, inr_matrix, inr_matrix, Hom.sum_matrix,
    Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]
  simp

@[reassoc (attr := simp)] theorem sum_fst : f.sum g ≫ fst A' B' = fst A B ≫ f := by
  apply sum_hom_ext' <;> simp

@[reassoc (attr := simp)] theorem sum_snd : f.sum g ≫ snd A' B' = snd A B ≫ g := by
  apply sum_hom_ext' <;> simp

end BSD.P4.Coeff

end OAI.NumberTheory.BirchSwinnertonDyer
