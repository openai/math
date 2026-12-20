module
public import OAI.NumberTheory.BSD.AG.Nary.IsPerm

/-! # Finite tensor products and binary tensor -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.VB
variable {X Y : Space} {I J : Type} [Finite I] [Finite J]

private theorem tensor_frame_entry (E F : VB X) (p x y) :
    ((E.tensor F).frame p).val x y =
      (E.frame p).val x.1 y.1 * (F.frame p).val x.2 y.2 := rfl

def prodTensorSumPerm (U : I ⊕ J → VB X) :
    FramePerm (prodTensor U)
      ((prodTensor (fun i => U (.inl i))).tensor (prodTensor (fun j => U (.inr j)))) where
  e := Equiv.sumPiEquivProdPi (fun k => (U k).ι)
  frame p x y := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    simp only [tensor_frame_entry, prodTensor_frame, Tensor.mat_apply, Fintype.prod_sum_type]
    rfl

def prodTensorSum (U : I ⊕ J → VB X) :
    prodTensor U ≃ᵥ
      (prodTensor (fun i => U (.inl i))).tensor (prodTensor (fun j => U (.inr j))) :=
  (prodTensorSumPerm U).iso

theorem prodTensorSum_isPerm (U : I ⊕ J → VB X) :
    (prodTensorSum U).IsPerm := (prodTensorSumPerm U).iso_isPerm

theorem prodTensorSum_pull (U : I ⊕ J → VB X) (k : AG.Hom Y X) :
    (prodTensorSum U).pull k = prodTensorSum (fun i => (U i).pull k) := rfl

theorem prodTensorSum_natural {U V : I ⊕ J → VB X} (f : ∀ i, U i ⟶ᵥ V i) :
    (prodTensorSum V).hom.comp (Hom.prodTensor f) =
      ((Hom.prodTensor (fun i => f (.inl i))).tensor
        (Hom.prodTensor (fun j => f (.inr j)))).comp (prodTensorSum U).hom := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply FramePerm.square
  intro x y
  simp only [Hom.tensor_mat, Matrix.kroneckerMap_apply,
    Hom.prodTensor_mat, Tensor.mat_apply, Fintype.prod_sum_type]
  rfl

def prodTensorTensorPerm (U V : I → VB X) :
    FramePerm (prodTensor (fun i => (U i).tensor (V i)))
      ((prodTensor U).tensor (prodTensor V)) where
  e := Equiv.arrowProdEquivProdArrow I (fun i => (U i).ι) (fun i => (V i).ι)
  frame p x y := by
    let := Fintype.ofFinite I
    simp only [tensor_frame_entry, prodTensor_frame, Tensor.mat_apply, Finset.prod_mul_distrib]
    rfl

def prodTensorTensor (U V : I → VB X) :
    prodTensor (fun i => (U i).tensor (V i)) ≃ᵥ (prodTensor U).tensor (prodTensor V) :=
  (prodTensorTensorPerm U V).iso

theorem prodTensorTensor_isPerm (U V : I → VB X) :
    (prodTensorTensor U V).IsPerm := (prodTensorTensorPerm U V).iso_isPerm

theorem prodTensorTensor_pull (U V : I → VB X) (k : AG.Hom Y X) :
    (prodTensorTensor U V).pull k =
      prodTensorTensor (fun i => (U i).pull k) (fun i => (V i).pull k) := rfl

theorem prodTensorTensor_natural {U V U' V' : I → VB X}
    (f : ∀ i, U i ⟶ᵥ U' i) (g : ∀ i, V i ⟶ᵥ V' i) :
    (prodTensorTensor U' V').hom.comp (Hom.prodTensor (fun i => (f i).tensor (g i))) =
      ((Hom.prodTensor f).tensor (Hom.prodTensor g)).comp (prodTensorTensor U V).hom := by
  let := Fintype.ofFinite I
  apply FramePerm.square
  intro x y
  simp only [Hom.tensor_mat, Matrix.kroneckerMap_apply,
    Hom.prodTensor_mat, Tensor.mat_apply, Finset.prod_mul_distrib]
  rfl

end OAI.NumberTheory.BSD.AG.VB
