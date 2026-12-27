module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.BoxBasic

/-!
# Flip isomorphism (Koszul sign)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

open CategoryTheory Category Limits Preadditive HomologicalComplex

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Preadditive A] [Preadditive B] [Preadditive C] [HasFiniteBiproducts C]
  (F : BiAdd A B C) (X : CochainComplex A ℤ) (Y : CochainComplex B ℤ)
  [CochainLower X] [CochainLower Y]

def swapTerm (n) : (F.box X Y).X n ⟶ (F.flip.box Y X).X n :=
  (F.boxParts X Y n).desc fun
    | ⟨(i,j), h⟩ =>
      ((i*j).negOnePow : ℤ) • F.flip.boxι Y X j i n ((add_comm j i).trans h)

@[reassoc]
lemma boxι_swapTerm (i j n) (h : i+j=n) :
    F.boxι X Y i j n h ≫ F.swapTerm X Y n =
      ((i*j).negOnePow : ℤ) • F.flip.boxι Y X j i n (by omega) :=
  (F.boxParts X Y n).ι_desc _ ⟨(i,j), h⟩

set_option backward.isDefEq.respectTransparency false

@[simps]
def swap : F.box X Y ⟶ F.flip.box Y X where
  f := F.swapTerm X Y
  comm' := by
    rintro n _ rfl
    refine boxι_ext _ _ _ (fun i j h => ?_)
    rw [boxι_swapTerm_assoc, zsmul_comp, boxι_d, boxι_d_assoc,
      add_comp, zsmul_comp, assoc, assoc, boxι_swapTerm, boxι_swapTerm]
    simp only [smul_add, smul_smul, flip_map, comp_zsmul, add_mul,
      mul_add, one_mul, mul_one, Int.negOnePow_add, Units.val_mul]

    rw [mul_left_comm (i.negOnePow : ℤ)]
    have w : (i.negOnePow : ℤ) * (i.negOnePow : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [w, mul_one]
    exact add_comm _ _

lemma swap_swap : F.swap X Y ≫ F.flip.swap Y X = 𝟙 (F.box X Y) := by
  ext n
  refine boxι_ext _ _ _ (fun i j h => ?_)
  rw [comp_f, id_f, comp_id, swap_f, swap_f,
    boxι_swapTerm_assoc, zsmul_comp, boxι_swapTerm, mul_comm j i,
    smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  rfl

def boxFlip : F.box X Y ≅ F.flip.box Y X where
  hom := F.swap X Y
  inv := F.flip.swap Y X
  hom_inv_id := F.swap_swap X Y
  inv_hom_id := F.flip.swap_swap Y X

@[reassoc]
lemma boxι_flip (i j n h) :
    F.boxι X Y i j n h ≫ (F.boxFlip X Y).hom.f n =
      ((i*j).negOnePow : ℤ) • F.flip.boxι Y X j i n (by omega) :=
  F.boxι_swapTerm ..

variable {X Y} {X' : CochainComplex A ℤ} {Y' : CochainComplex B ℤ}
  [CochainLower X'] [CochainLower Y']

@[reassoc]
lemma boxFlip_nat (x : X ⟶ X') (y : Y ⟶ Y') :
    F.boxMap x y ≫ (F.boxFlip X' Y').hom =
      (F.boxFlip X Y).hom ≫ F.flip.boxMap y x := by
  ext n
  refine boxι_ext _ _ _ (fun i j h => ?_)
  rw [comp_f, comp_f, boxι_map_assoc, boxι_flip, boxι_flip_assoc,
    zsmul_comp, boxι_map, comp_zsmul, flip_map]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
