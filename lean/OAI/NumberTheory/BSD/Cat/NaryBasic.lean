module
public import OAI.NumberTheory.BSD.Cat.Nary
public import OAI.NumberTheory.BSD.Cat.TensorBasic
public import OAI.NumberTheory.BSD.Cat.SMC.Naturality

/-!
# Naturality and functoriality of n-ary tensors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage
open Obj BSD.Cat
variable {C : Stage} [C.Tensor]
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}


namespace Obj
variable {α : Type*} {X Y : α → C.Obj} {t u : Form α}

def Hom.realize (f : ∀ i, X i ⟶ₒ Y i) (t : Form α) : realize X t ⟶ₒ realize Y t :=
  Form.map (C := C.smc) (X := X) (Y := Y) f t

theorem realizePath_sq (p : Form.Path t u) (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (realizePath X p).hom (realizePath Y p).hom
      (Hom.realize f t) (Hom.realize f u) :=
  ⟨(p.sq (C := C.smc) (X := X) (Y := Y) f).w⟩

theorem rewire_sq (t u : Form α) (h : t.bag = u.bag) (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (rewire X t u h).hom (rewire Y t u h).hom
      (Hom.realize f t) (Hom.realize f u) :=
  realizePath_sq (Form.path t u h) f

end Obj

namespace Obj

theorem tensorEquiv_sq (e : ι ≃ κ) {X X' : κ → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorEquiv e X).hom (tensorEquiv e X').hom
      (Hom.tensor (fun i : ι => f (e i)))
      (Hom.tensor f) :=
  ⟨(SMC.Obj.tensorEquiv_sq (C := C.smc) e (X := X) (X' := X') f).w⟩

theorem tensorEmpty_sq [IsEmpty ι] {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorEmpty X).hom (tensorEmpty X').hom
      (Hom.tensor f)
      C.unit.id :=
  ⟨(SMC.Obj.tensorEmpty_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorOne_sq [Unique ι] {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorOne X).hom (tensorOne X').hom
      (Hom.tensor f)
      (f default) :=
  ⟨(SMC.Obj.tensorOne_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorUnit_sq (C : Stage) [C.Tensor] (ι : Type*) [Finite ι] :
    Sq (tensorUnit C ι).hom (tensorUnit C ι).hom
      (Hom.tensor (fun _ : ι => C.unit.id))
      C.unit.id :=
  ⟨(SMC.Obj.tensorUnit_sq C.smc ι).w⟩

theorem tensorSum_sq {X X' : ι ⊕ κ → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorSum X).hom (tensorSum X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : ι => f (.inl i)) ⊗ₕ Hom.tensor (fun j : κ => f (.inr j))) :=
  ⟨(SMC.Obj.tensorSum_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorProd_sq {X X' : ι × κ → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorProd X).hom (tensorProd X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : ι => Hom.tensor (fun j : κ => f (i,j)))) :=
  ⟨(SMC.Obj.tensorProd_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorSigma_sq {X X' : Sigma β → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorSigma X).hom (tensorSigma X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : ι => Hom.tensor (fun j : β i => f ⟨i,j⟩))) :=
  ⟨(SMC.Obj.tensorSigma_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorTens_sq {X Y X' Y' : ι → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) (g : ∀ i, Y i ⟶ₒ Y' i) :
    Sq (tensorTens X Y).hom (tensorTens X' Y').hom
      (Hom.tensor (fun i : ι => f i ⊗ₕ g i))
      (Hom.tensor f ⊗ₕ Hom.tensor g) :=
  ⟨(SMC.Obj.tensorTens_sq (C := C.smc) (X := X) (X' := X')
    (Y := Y) (Y' := Y') f g).w⟩

theorem tensorOption_sq {X X' : Option ι → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorOption X).hom (tensorOption X').hom
      (Hom.tensor f)
      (f none ⊗ₕ Hom.tensor (fun i : ι => f (some i))) :=
  ⟨(SMC.Obj.tensorOption_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorBool_sq {X X' : Bool → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorBool X).hom (tensorBool X').hom
      (Hom.tensor f)
      (f false ⊗ₕ f true) :=
  ⟨(SMC.Obj.tensorBool_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorFinTwo_sq {X X' : Fin 2 → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorFinTwo X).hom (tensorFinTwo X').hom
      (Hom.tensor f)
      (f 0 ⊗ₕ f 1) :=
  ⟨(SMC.Obj.tensorFinTwo_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorFinSucc_sq {X X' : Fin (n+1) → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorFinSucc X).hom (tensorFinSucc X').hom
      (Hom.tensor f)
      (f 0 ⊗ₕ Hom.tensor (fun i : Fin n => f i.succ)) :=
  ⟨(SMC.Obj.tensorFinSucc_sq (C := C.smc) (X := X) (X' := X') f).w⟩

theorem tensorSplit_sq (i₀ : ι) {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorSplit i₀ X).hom (tensorSplit i₀ X').hom
      (Hom.tensor f)
      (f i₀ ⊗ₕ Hom.tensor (fun i : {i // i ≠ i₀} => f i.val)) :=
  ⟨(SMC.Obj.tensorSplit_sq (C := C.smc) i₀ (X := X) (X' := X') f).w⟩

theorem tensorSubtype_sq (p : ι → Prop) {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (tensorSubtype p X).hom (tensorSubtype p X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : {i // p i} => f i.val) ⊗ₕ Hom.tensor (fun i : {i // ¬p i} => f i.val)) :=
  ⟨(SMC.Obj.tensorSubtype_sq (C := C.smc) p (X := X) (X' := X') f).w⟩

end Obj

section

variable {X Y Z : Fin n → C.Obj}
namespace Obj

@[simp] theorem fold_id (X : Fin n → C.Obj) :
    Hom.fold (fun i => (X i).id) = (fold X).id :=
  SMC.Obj.fold_id (C := C.smc) X

theorem Hom.fold_comp (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.fold (fun i => g i ∘ₒ f i) = Hom.fold g ∘ₒ Hom.fold f :=
  SMC.Obj.Hom.fold_comp (C := C.smc) (X := X) (Y := Y) (Z := Z) g f

@[simp] theorem Iso.fold_hom (e : ∀ i, X i ≅ₒ Y i) :
    (Iso.fold e).hom = Hom.fold (fun i => (e i).hom) := rfl

@[simp] theorem Hom.fold_comp_fold (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.fold g ∘ₒ Hom.fold f = Hom.fold (fun i => g i ∘ₒ f i) :=
  (fold_comp g f).symm

@[simp] theorem Hom.fold_fold_apply (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i)
    (x : Obj.fold X) :
    Hom.fold g (Hom.fold f x) = Hom.fold (fun i => g i ∘ₒ f i) x :=
  DFunLike.congr_fun (fold_comp_fold g f) x

@[simp] theorem Iso.fold_apply (e : ∀ i, X i ≅ₒ Y i) (x : Obj.fold X) :
    Iso.fold e x = Hom.fold (fun i => (e i).hom) x := rfl

@[simp] theorem Iso.fold_refl (X : Fin n → C.Obj) :
    Iso.fold (fun i => Iso.refl (X i)) = Iso.refl (Obj.fold X) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (fold_id X))

theorem Iso.fold_trans (e : ∀ i, X i ≅ₒ Y i) (d : ∀ i, Y i ≅ₒ Z i) :
    Iso.fold (fun i => (e i).trans (d i)) = (Iso.fold e).trans (Iso.fold d) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (Hom.fold_comp
    (fun i => (d i).hom) (fun i => (e i).hom)))

@[simp] theorem Iso.fold_symm (e : ∀ i, X i ≅ₒ Y i) :
    (Iso.fold e).symm = Iso.fold (fun i => (e i).symm) := by
  ext x
  apply (Iso.fold e).injective
  rw [apply_symm_apply]
  have h (i) : (e i).hom ∘ₒ (e i).symm.hom = (Y i).id :=
    Hom.ext (e i).apply_symm_apply
  simp [h]

end Obj

theorem Sq.fold {A B : Fin n → C.Obj}
    {l : ∀ i, A i ⟶ₒ X i} {r : ∀ i, B i ⟶ₒ Y i}
    {t : ∀ i, A i ⟶ₒ B i} {b : ∀ i, X i ⟶ₒ Y i}
    (h : ∀ i, Sq (l i) (r i) (t i) (b i)) :
    Sq (Hom.fold l) (Hom.fold r) (Hom.fold t) (Hom.fold b) :=
  ⟨by simp [fun i => (h i).w]⟩

end

section

variable {X Y Z : Fin n → C.Obj}
namespace Obj

@[simp] theorem pack_id (X : Fin n → C.Obj) :
    Hom.pack (fun i => (X i).id) = (pack X).id :=
  SMC.Obj.pack_id (C := C.smc) X

theorem Hom.pack_comp (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.pack (fun i => g i ∘ₒ f i) = Hom.pack g ∘ₒ Hom.pack f :=
  SMC.Obj.Hom.pack_comp (C := C.smc) (X := X) (Y := Y) (Z := Z) g f

@[simp] theorem Iso.pack_hom (e : ∀ i, X i ≅ₒ Y i) :
    (Iso.pack e).hom = Hom.pack (fun i => (e i).hom) := rfl

@[simp] theorem Hom.pack_comp_pack (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.pack g ∘ₒ Hom.pack f = Hom.pack (fun i => g i ∘ₒ f i) :=
  (pack_comp g f).symm

@[simp] theorem Hom.pack_pack_apply (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i)
    (x : Obj.pack X) :
    Hom.pack g (Hom.pack f x) = Hom.pack (fun i => g i ∘ₒ f i) x :=
  DFunLike.congr_fun (pack_comp_pack g f) x

@[simp] theorem Iso.pack_apply (e : ∀ i, X i ≅ₒ Y i) (x : Obj.pack X) :
    Iso.pack e x = Hom.pack (fun i => (e i).hom) x := rfl

@[simp] theorem Iso.pack_refl (X : Fin n → C.Obj) :
    Iso.pack (fun i => Iso.refl (X i)) = Iso.refl (Obj.pack X) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (pack_id X))

theorem Iso.pack_trans (e : ∀ i, X i ≅ₒ Y i) (d : ∀ i, Y i ≅ₒ Z i) :
    Iso.pack (fun i => (e i).trans (d i)) = (Iso.pack e).trans (Iso.pack d) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (Hom.pack_comp
    (fun i => (d i).hom) (fun i => (e i).hom)))

@[simp] theorem Iso.pack_symm (e : ∀ i, X i ≅ₒ Y i) :
    (Iso.pack e).symm = Iso.pack (fun i => (e i).symm) := by
  ext x
  apply (Iso.pack e).injective
  rw [apply_symm_apply]
  have h (i) : (e i).hom ∘ₒ (e i).symm.hom = (Y i).id :=
    Hom.ext (e i).apply_symm_apply
  simp [h]

end Obj

theorem Sq.pack {A B : Fin n → C.Obj}
    {l : ∀ i, A i ⟶ₒ X i} {r : ∀ i, B i ⟶ₒ Y i}
    {t : ∀ i, A i ⟶ₒ B i} {b : ∀ i, X i ⟶ₒ Y i}
    (h : ∀ i, Sq (l i) (r i) (t i) (b i)) :
    Sq (Hom.pack l) (Hom.pack r) (Hom.pack t) (Hom.pack b) :=
  ⟨by simp [fun i => (h i).w]⟩

end

section

variable {X Y Z : ι → C.Obj}
namespace Obj

@[simp] theorem tensor_id (X : ι → C.Obj) :
    Hom.tensor (fun i => (X i).id) = (tensor X).id :=
  SMC.Obj.tensor_id (C := C.smc) X

theorem Hom.tensor_comp (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.tensor (fun i => g i ∘ₒ f i) = Hom.tensor g ∘ₒ Hom.tensor f :=
  SMC.Obj.Hom.tensor_comp (C := C.smc) (X := X) (Y := Y) (Z := Z) g f

@[simp] theorem Iso.tensor_hom (e : ∀ i, X i ≅ₒ Y i) :
    (Iso.tensor e).hom = Hom.tensor (fun i => (e i).hom) := rfl

@[simp] theorem Hom.tensor_comp_tensor (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.tensor g ∘ₒ Hom.tensor f = Hom.tensor (fun i => g i ∘ₒ f i) :=
  (tensor_comp g f).symm

@[simp] theorem Hom.tensor_tensor_apply (g : ∀ i, Y i ⟶ₒ Z i) (f : ∀ i, X i ⟶ₒ Y i)
    (x : Obj.tensor X) :
    Hom.tensor g (Hom.tensor f x) = Hom.tensor (fun i => g i ∘ₒ f i) x :=
  DFunLike.congr_fun (tensor_comp_tensor g f) x

@[simp] theorem Iso.tensor_apply (e : ∀ i, X i ≅ₒ Y i) (x : Obj.tensor X) :
    Iso.tensor e x = Hom.tensor (fun i => (e i).hom) x := rfl

@[simp] theorem Iso.tensor_refl (X : ι → C.Obj) :
    Iso.tensor (fun i => Iso.refl (X i)) = Iso.refl (Obj.tensor X) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (tensor_id X))

theorem Iso.tensor_trans (e : ∀ i, X i ≅ₒ Y i) (d : ∀ i, Y i ≅ₒ Z i) :
    Iso.tensor (fun i => (e i).trans (d i)) = (Iso.tensor e).trans (Iso.tensor d) :=
  Iso.ext (without_expected_type DFunLike.congr_fun (Hom.tensor_comp
    (fun i => (d i).hom) (fun i => (e i).hom)))

@[simp] theorem Iso.tensor_symm (e : ∀ i, X i ≅ₒ Y i) :
    (Iso.tensor e).symm = Iso.tensor (fun i => (e i).symm) := by
  ext x
  apply (Iso.tensor e).injective
  rw [apply_symm_apply]
  have h (i) : (e i).hom ∘ₒ (e i).symm.hom = (Y i).id :=
    Hom.ext (e i).apply_symm_apply
  simp [h]

end Obj

theorem Sq.tensor {A B : ι → C.Obj}
    {l : ∀ i, A i ⟶ₒ X i} {r : ∀ i, B i ⟶ₒ Y i}
    {t : ∀ i, A i ⟶ₒ B i} {b : ∀ i, X i ⟶ₒ Y i}
    (h : ∀ i, Sq (l i) (r i) (t i) (b i)) :
    Sq (Hom.tensor l) (Hom.tensor r) (Hom.tensor t) (Hom.tensor b) :=
  ⟨by simp [fun i => (h i).w]⟩

end

namespace Obj

theorem packFoldIso_sq {X Y : Fin n → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (packFoldIso X).hom (packFoldIso Y).hom (Hom.fold f) (Hom.pack f) :=
  ⟨(SMC.Obj.packFoldIso_sq (C := C.smc) (X := X) (Y := Y) f).w⟩

theorem packZero_sq {X Y : Fin 0 → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (packZero X).hom (packZero Y).hom (Hom.pack f) C.unit.id :=
  ⟨(SMC.Obj.packZero_sq (C := C.smc) (X := X) (Y := Y) f).w⟩

theorem packSucc_sq {X Y : Fin (n+1) → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (packSucc X).hom (packSucc Y).hom (Hom.pack f)
      (f 0 ⊗ₕ Hom.pack (fun i => f i.succ)) :=
  ⟨(SMC.Obj.packSucc_sq (C := C.smc) (X := X) (Y := Y) f).w⟩

end Obj
end OAI.NumberTheory.ShaFiniteness.Stage
