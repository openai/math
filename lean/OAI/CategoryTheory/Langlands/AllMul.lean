module

public import OAI.CategoryTheory.Langlands.AllLast
public import OAI.CategoryTheory.Langlands.AllSplit
import OAI.NumberTheory.Langlands.BatchMul
import OAI.CategoryTheory.Langlands.AllSplitLast

/-! Compatibility formulas for multiplying batches. -/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C]
variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

lemma tAllMul_nat {X Y X' Y' : I → C} (f : ∀ i, Mor (X i) (X' i)) (g : ∀ i, Mor (Y i) (Y' i)) :
    tAllMap f ⊗ₐ tAllMap g ≫ₐ (tAllMul X' Y').hom =
      (tAllMul X Y).hom ≫ₐ tAllMap fun i => f i ⊗ₐ g i :=
  (tAll.shape I).mul_nat ..

lemma tAllMul_interchange (W X Y Z : I → C) :
    (tAllMul W X).hom ⊗ₐ (tAllMul Y Z).hom ≫ₐ
      (tAllMul ..).hom ≫ₐ tAllMap (fun i => (tInterchange (W i) (X i) (Y i) (Z i)).hom) =
    (tInterchange ..).hom ≫ₐ (tAllMul W Y).hom ⊗ₐ (tAllMul X Z).hom ≫ₐ
      (tAllMul ..).hom :=
  (tAll.shape I).mul_interchange ..

variable (X Y : I → C)

lemma tAllMul_perm (e : J ≃ I) :
    (tAllMul X Y).hom ≫ₐ (tAllPerm _ e).hom =
      (tAllPerm X e).hom ⊗ₐ (tAllPerm Y e).hom ≫ₐ (tAllMul ..).hom :=
  (tAll.perm e).coh_batchMul X Y

lemma tAllMul_peel (i : I) :
    (tAllMul X Y).hom ≫ₐ (tAllPeel _ i).hom =
      (tAllPeel X i).hom ⊗ₐ (tAllPeel Y i).hom ≫ₐ
      (tInterchange ..).hom ≫ₐ _ ◁ₐ (tAllMul ..).hom :=
  (tAll.peel i).coh_batchMul X Y

lemma tAllMul_last (i : I) :
    (tAllMul X Y).hom ≫ₐ (tLast _ i).hom =
      (tLast X i).hom ⊗ₐ (tLast Y i).hom ≫ₐ
      (tInterchange ..).hom ≫ₐ (tAllMul ..).hom ▷ₐ _ := by
  rw [← tAll.coh_last, ← tAll.coh_last, ← tAll.coh_last]
  exact (tAll.last i).coh_batchMul X Y

lemma tAllMul_split (e : J ⊕ K ≃ I) :
    (tAllMul X Y).hom ≫ₐ (tAllSplit _ e).hom =
      (tAllSplit X e).hom ⊗ₐ (tAllSplit Y e).hom ≫ₐ
      (tInterchange ..).hom ≫ₐ (tAllMul ..).hom ⊗ₐ (tAllMul ..).hom :=
  (tAll.split e).coh_batchMul X Y

end OAI.CategoryTheory.Langlands
