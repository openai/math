module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Kunneth
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiSES

/-!
# Box as everywhere-defined bifunctor in an AB4 category

For exteriority of tuples we need exact functors on whole complex
categories; here we bundle box as such a bifunctor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive _root_.HomologicalComplex HomologicalComplex

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

section

variable [Preadditive A] [Preadditive B] [Preadditive C]
  [HasCoproducts.{0} C] (F : BiAdd A B C)

open HomologicalComplex₂

def boxAll : BiAdd (CochainComplex A ℤ) (CochainComplex B ℤ) (CochainComplex C ℤ) where
  obj X Y := (F.bic X Y).total (.up ℤ)
  map f g := total.map (F.bicMap f g) (.up ℤ)
  map_id X Y := by
    rw [show F.bicMap (𝟙 X) (𝟙 Y) = 𝟙 _ by ext; simp [bicMap_f_f]; rfl, total.map_id]
  map_comp f f' g g' := by
    rw [← total.map_comp]
    congr 1
    ext; simp [bicMap_f_f, map_comp]
  map_add₁ f f' g := by
    rw [show F.bicMap (f + f') g = F.bicMap f g + F.bicMap f' g by
      ext; simp [bicMap_f_f, map_add₁]]
    ext; simp [ιTotal_map]
  map_add₂ f g g' := by
    rw [show F.bicMap f (g + g') = F.bicMap f g + F.bicMap f g' by
      ext; simp [bicMap_f_f, map_add₂]]
    ext; simp [ιTotal_map]

variable {X X' : CochainComplex A ℤ} {Y Y' : CochainComplex B ℤ}

def boxAllHomotopy {f f' : X ⟶ X'} {g g' : Y ⟶ Y'}
    (hf : Homotopy f f') (hg : Homotopy g g') :
    Homotopy (F.boxAll.map f g) (F.boxAll.map f' g') :=
  (mapBifunctorMapHomotopy₁ hf g F.toFunctor (.up ℤ)).trans
    (mapBifunctorMapHomotopy₂ f' hg F.toFunctor (.up ℤ))

-- No simp here: TC risk if matching huge box after unfolding,
-- nor helpful for uniform statements on both bounded and unbounded.
section

variable [HasFiniteBiproducts C] [CochainLower X] [CochainLower Y]

lemma boxAll_obj : F.boxAll.obj X Y = F.box X Y := rfl

lemma boxAll_map [CochainLower X'] [CochainLower Y'] (f : X ⟶ X') (g : Y ⟶ Y') :
    F.boxAll.map f g = F.boxMap f g := rfl

end

instance [HasFiniteBiproducts C] [CochainLower X] [CochainLower Y] : CochainLower (F.boxAll.obj X Y) := by
  rw [boxAll_obj]
  infer_instance

end

variable [Abelian A] [Abelian B] [Abelian C] [HasCoproducts.{0} C] [AB4OfSize.{0} C]

open HomologicalComplex₂
section
variable {K L M : Bichain C}

private def diag (u : K ⟶ L) (n) :
    Discrete.functor (K.family n) ⟶ Discrete.functor (L.family n) :=
  Discrete.natTrans fun i => (u.f i.1.1.1).f i.1.1.2

omit [AB4OfSize.{0} C] in
private lemma colim_diag (u : K ⟶ L) (n) :
    (total.map u (.up ℤ)).f n = colim.map (diag u n) := by
  apply total.hom_ext
  intro i j h
  rw [ιTotal_map]
  exact (colimit.ι_map (diag u n) ⟨⟨⟨i,j⟩, h⟩⟩).symm

lemma ses_total {f : K ⟶ L} {g : L ⟶ M} (h : IsSES f g) :
    IsSES (total.map f (.up ℤ)) (total.map g (.up ℤ)) := by
  apply IsSES.of_f
  intro n
  rw [colim_diag, colim_diag]
  exact IsSES.map (IsSES.of_app fun i => (h.f i.1.1.1).f i.1.1.2) colim

end

variable (F : BiAdd A B C)

lemma boxAll_left_exact {X} (h : F.Flat₁ X) :
    IsExactFunctor (F.boxAll.left X) := by
  apply IsExactFunctor.of_ses
  intro _ _ _ _ _ e
  refine ses_total (.of_f fun i => .of_f fun j => ?_)
  rw [bicMap_f_f, bicMap_f_f, id_f]
  exact (h i).ses (e.f j)

lemma boxAll_right_exact {Y} (h : F.Flat₂ Y) :
    IsExactFunctor (F.boxAll.right Y) := by
  apply IsExactFunctor.of_ses
  intro _ _ _ _ _ e
  refine ses_total (.of_f fun i => .of_f fun j => ?_)
  rw [bicMap_f_f, bicMap_f_f, id_f]
  exact (h j).ses (e.f i)
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd
