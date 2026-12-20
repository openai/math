module
public import OAI.NumberTheory.BSD.AG.Nary.Defs
public import OAI.NumberTheory.BSD.AG.Nary.Permute
public import OAI.NumberTheory.BSD.AG.VB.More

/-!
# Structural isomorphisms for finite tensor products

All defined as coordinate reindexings. Thus they act tautologically
on fibers and the constructions are strict for pullback whenever the
objects are.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG.VB

variable {X Y : Space} {I J : Type}

section Equiv

variable [Finite I] [Finite J] (e : I ≃ J)

def prodTensorEquivPerm (E : J → VB X) :
    FramePerm (prodTensor (fun i => E (e i))) (prodTensor E) where
  e := Equiv.piCongrLeft (fun j => (E j).ι) e
  frame p x y := by
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    rw [prodTensor_frame, prodTensor_frame, Tensor.mat_apply, Tensor.mat_apply]
    symm
    refine Fintype.prod_equiv e _ _ (fun i => ?_)
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

def prodTensorEquiv (E : J → VB X) :
    prodTensor (fun i => E (e i)) ≃ᵥ prodTensor E :=
  (prodTensorEquivPerm e E).iso

theorem prodTensorEquiv_natural {E F : J → VB X} (f : ∀ j, E j ⟶ᵥ F j) :
    (prodTensorEquiv e F).hom.comp (Hom.prodTensor (fun i => f (e i))) =
    (Hom.prodTensor f).comp (prodTensorEquiv e E).hom := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  apply FramePerm.square
  intro x y
  rw [Hom.prodTensor_mat, Hom.prodTensor_mat, Tensor.mat_apply, Tensor.mat_apply]
  symm
  refine Fintype.prod_equiv e _ _ (fun i => ?_)
  simp only [prodTensorEquivPerm]
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

theorem prodTensorEquiv_pull (E : J → VB X) (k : AG.Hom Y X) :
    (prodTensorEquiv e E).pull k = prodTensorEquiv e (fun i => (E i).pull k) := rfl

end Equiv

section One

variable [Unique I]

def prodTensorOnePerm (E : I → VB X) : FramePerm (prodTensor E) (E default) where
  e := Equiv.piUnique _
  frame p x y := by
    rw [prodTensor_frame, Tensor.mat_apply, Fintype.prod_unique]
    rfl

def prodTensorOne (E : I → VB X) : prodTensor E ≃ᵥ E default :=
  (prodTensorOnePerm E).iso

theorem prodTensorOne_natural {E F : I → VB X} (f : ∀ i, E i ⟶ᵥ F i) :
    (prodTensorOne F).hom.comp (Hom.prodTensor f) =
    (f default).comp (prodTensorOne E).hom := by
  apply FramePerm.square
  intro x y
  rw [Hom.prodTensor_mat, Tensor.mat_apply, Fintype.prod_unique]
  rfl

theorem prodTensorOne_pull (E : I → VB X) (k : AG.Hom Y X) :
    (prodTensorOne E).pull k = prodTensorOne (fun i => (E i).pull k) := rfl

end One

section Empty

variable [IsEmpty I]

def prodTensorEmptyPerm (E : I → VB X) : FramePerm (prodTensor E) (triv X Unit) where
  e := Equiv.ofUnique (∀ i, (E i).ι) Unit
  frame p x y := by
    let := Fintype.ofFinite I
    rw [prodTensor_frame, Tensor.mat_apply, Fintype.prod_empty]
    exact Matrix.one_apply_eq _

def prodTensorEmpty (E : I → VB X) : prodTensor E ≃ᵥ triv X Unit :=
  (prodTensorEmptyPerm E).iso

theorem prodTensorEmpty_natural {E F : I → VB X} (f : ∀ i, E i ⟶ᵥ F i) :
    (prodTensorEmpty F).hom.comp (Hom.prodTensor f) = (prodTensorEmpty E).hom := by
  rw [← Hom.id_comp (prodTensorEmpty E).hom]
  apply FramePerm.square
  intro x y
  let := Fintype.ofFinite I
  rw [id_mat, Hom.prodTensor_mat, Tensor.mat_apply, Fintype.prod_empty]
  exact Matrix.one_apply_eq _

theorem prodTensorEmpty_pull (E : I → VB X) (k : AG.Hom Y X) :
    (prodTensorEmpty E).pull k = prodTensorEmpty (fun i => (E i).pull k) := rfl

end Empty

section Unit

variable (X I) [Finite I]

def prodTensorUnitPerm :
    FramePerm (prodTensor (fun _ : I => triv X Unit)) (triv X Unit) where
  e := Equiv.ofUnique (I → Unit) Unit
  frame p x y := by
    let := Fintype.ofFinite I
    rw [prodTensor_frame, Tensor.mat_apply]
    exact (Finset.prod_const_one (s := Finset.univ)).symm

def prodTensorUnit : prodTensor (fun _ : I => triv X Unit) ≃ᵥ triv X Unit :=
  (prodTensorUnitPerm X I).iso

theorem prodTensorUnit_pull (k : AG.Hom Y X) :
    (prodTensorUnit X I).pull k = prodTensorUnit Y I := rfl

end Unit

section Sigma

variable [Finite I] {J : I → Type} [∀ i, Finite (J i)]

def prodTensorSigmaPerm (E : Sigma J → VB X) :
    FramePerm (prodTensor E) (prodTensor (fun i => prodTensor (fun j => E ⟨i,j⟩))) where
  e := Equiv.piCurry (fun i j => (E ⟨i,j⟩).ι)
  frame p x y := by
    let := Fintype.ofFinite I
    let := fun i => Fintype.ofFinite (J i)
    simp only [prodTensor_frame, Tensor.mat_apply, Fintype.prod_sigma]
    rfl

def prodTensorSigma (E : Sigma J → VB X) :
    prodTensor E ≃ᵥ prodTensor (fun i => prodTensor (fun j => E ⟨i,j⟩)) :=
  (prodTensorSigmaPerm E).iso

theorem prodTensorSigma_natural {E F : Sigma J → VB X} (f : ∀ k, E k ⟶ᵥ F k) :
    (prodTensorSigma F).hom.comp (Hom.prodTensor f) =
    (Hom.prodTensor (fun i => Hom.prodTensor (fun j => f ⟨i,j⟩))).comp (prodTensorSigma E).hom := by
  apply FramePerm.square
  intro x y
  let := Fintype.ofFinite I
  let := fun i => Fintype.ofFinite (J i)
  simp only [Hom.prodTensor_mat, Tensor.mat_apply, Fintype.prod_sigma]
  rfl

theorem prodTensorSigma_pull (E : Sigma J → VB X) (k : AG.Hom Y X) :
    (prodTensorSigma E).pull k = prodTensorSigma (fun i => (E i).pull k) := rfl

end Sigma

section Line

private theorem sum_frame (L : I → Line X) (s : Finset I) (p : Point X) :
    ((∑ i ∈ s, L i).frame p).val = ∏ i ∈ s, ((L i).frame p).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => simp [h, ih]

variable [Fintype I]

def prodTensorLinePerm (L : I → Line X) :
    FramePerm (prodTensor (fun i => (L i).vb)) (∑ i, L i).vb where
  e := Equiv.ofUnique (I → Unit) Unit
  frame p x y := by
    rw [prodTensor_frame, Tensor.mat_apply]
    exact sum_frame ..

def prodTensorLine (L : I → Line X) :
    prodTensor (fun i => (L i).vb) ≃ᵥ (∑ i, L i).vb :=
  (prodTensorLinePerm L).iso

theorem prodTensorLine_mat {L M : I → Line X} (f : ∀ i, (L i).vb ⟶ᵥ (M i).vb) :
    ((prodTensorLine M).hom.comp ((Hom.prodTensor f).comp (prodTensorLine L).inv)).mat () () =
      ∏ i, (f i).mat () () := by
  rw [prodTensorLine, prodTensorLine, FramePerm.conjugate_mat, Hom.prodTensor_mat]
  rfl

end Line

/-! ## Comparison with binary tensor products -/

def prodTensorBoolPerm (E : Bool → VB X) :
    FramePerm (prodTensor E) ((E false).tensor (E true)) where
  e :=
    { toFun := fun x => ⟨x false, x true⟩
      invFun := fun y => Bool.rec y.1 y.2
      left_inv := fun _ => funext fun i => by cases i <;> rfl
      right_inv := fun _ => rfl }
  frame p x y := by
    rw [prodTensor_frame, Tensor.mat_apply, Fintype.prod_bool, mul_comm]
    rfl

def prodTensorBool (E : Bool → VB X) :
    prodTensor E ≃ᵥ (E false).tensor (E true) :=
  (prodTensorBoolPerm E).iso

variable [Finite I]

open scoped Classical in
def prodTensorSplitPerm (i : I) (E : I → VB X) :
    FramePerm (prodTensor E)
      ((E i).tensor (prodTensor (fun j : {j // j ≠ i} => E j))) where
  e := Equiv.piSplitAt i (fun j => (E j).ι)
  frame p x y := by
    let := Fintype.ofFinite I
    rw [prodTensor_frame, Tensor.mat_apply]
    change _ * (((prodTensor (fun j : {j // j ≠ i} => E j)).frame p).val _ _) = _
    rw [prodTensor_frame, Tensor.mat_apply]
    exact (Fintype.prod_eq_mul_prod_subtype_ne (fun j => ((E j).frame p).val (x j) (y j)) i).symm

def prodTensorSplit (i : I) (E : I → VB X) :
    prodTensor E ≃ᵥ (E i).tensor (prodTensor (fun j : {j // j ≠ i} => E j)) :=
  (prodTensorSplitPerm i E).iso

theorem prodTensorBool_pull (E : Bool → VB X) (k : AG.Hom Y X) :
    (prodTensorBool E).pull k = prodTensorBool (fun i => (E i).pull k) := rfl

theorem prodTensorSplit_pull (x : I) (E : I → VB X) (k : AG.Hom Y X) :
    (prodTensorSplit x E).pull k = prodTensorSplit x (fun i => (E i).pull k) := rfl

end OAI.NumberTheory.BSD.AG.VB
