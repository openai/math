module

public import OAI.NumberTheory.BSD.C03.TensorMaps
public import OAI.NumberTheory.BSD.C03.ProjAttr
public import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
# Finite tensors of bundles

Named rewiring operations, with underlying object and fiber maps matching the Stage syntax.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Function OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.AC

namespace Bundle

variable {A : AC} [A.Tensor]
  {ι : Type*} [Finite ι] {κ : Type*} [Finite κ] {β : ι → Type*} [∀ i, Finite (β i)]
  {n : ℕ}

section

variable (X : Fin n → A.Bundle)

@[acproj] theorem pack_obj : (pack X).obj = Obj.pack (fun i => (X i).obj) := rfl

@[acproj] theorem pack_fiber : (pack X).fiber = Obj.pack (fun i => (X i).fiber) := rfl

@[acproj] theorem pack_link :
    (pack X).link = AddFun.Link.pack (fun i => (X i).link) := rfl

variable {X} {Y Z : Fin n → A.Bundle}

def Hom.pack (f : ∀ i, X i ⟶ᵦ Y i) : pack X ⟶ᵦ pack Y where
  obj := Obj.Hom.pack (fun i => (f i).obj)
  fiber := Obj.Hom.pack (fun i => (f i).fiber)
  comm := AddFun.Link.relHom.pack (fun i => (f i).comm)

def Iso.pack (e : ∀ i, X i ≅ᵦ Y i) : pack X ≅ᵦ pack Y where
  obj := Obj.Iso.pack (fun i => (e i).obj)
  fiber := Obj.Iso.pack (fun i => (e i).fiber)
  comm := AddFun.Link.relIso.pack (fun i => (e i).comm)

@[simp] theorem Hom.pack_obj (f : ∀ i, X i ⟶ᵦ Y i) :
    (Hom.pack f).obj = Obj.Hom.pack (fun i => (f i).obj) := rfl

@[simp] theorem Hom.pack_fiber (f : ∀ i, X i ⟶ᵦ Y i) :
    (Hom.pack f).fiber = Obj.Hom.pack (fun i => (f i).fiber) := rfl

@[simp] theorem Iso.pack_obj (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.pack e).obj = Obj.Iso.pack (fun i => (e i).obj) := rfl

@[simp] theorem Iso.pack_fiber (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.pack e).fiber = Obj.Iso.pack (fun i => (e i).fiber) := rfl

@[simp] theorem Iso.pack_hom (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.pack e).hom = Hom.pack (fun i => (e i).hom) := rfl

@[simp] theorem pack_id (X : Fin n → A.Bundle) :
    Hom.pack (fun i => (X i).id) = (pack X).id :=
  Hom.ext (Obj.pack_id _)

theorem Hom.pack_comp (g : ∀ i, Y i ⟶ᵦ Z i) (f : ∀ i, X i ⟶ᵦ Y i) :
    Hom.pack (fun i => g i ∘ᵦ f i) = Hom.pack g ∘ᵦ Hom.pack f :=
  Hom.ext (Obj.Hom.pack_comp _ _)

@[simp] theorem Hom.pack_comp_pack (g : ∀ i, Y i ⟶ᵦ Z i) (f : ∀ i, X i ⟶ᵦ Y i) :
    Hom.pack g ∘ᵦ Hom.pack f = Hom.pack (fun i => g i ∘ᵦ f i) :=
  (Hom.pack_comp g f).symm

@[simp] theorem Iso.pack_refl (X : Fin n → A.Bundle) :
    Iso.pack (fun i => Iso.refl (X i)) = Iso.refl (Bundle.pack X) :=
  Iso.ext (Obj.Iso.pack_refl _)

theorem Iso.pack_trans (e : ∀ i, X i ≅ᵦ Y i) (d : ∀ i, Y i ≅ᵦ Z i) :
    Iso.pack (fun i => (e i).trans (d i)) = (Iso.pack e).trans (Iso.pack d) :=
  Iso.ext (Obj.Iso.pack_trans _ _)

@[simp] theorem Iso.pack_symm (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.pack e).symm = Iso.pack (fun i => (e i).symm) :=
  Iso.ext (Obj.Iso.pack_symm _)

theorem gen_pack (X Y : Fin n → A.Bundle) (f : ∀ i, (X i).obj ⟶ₒ (Y i).obj) :
    (pack X).gen (pack Y) (Obj.Hom.pack f) =
      Obj.Hom.pack (fun i => (X i).gen (Y i) (f i)) :=
  (Hom.pack fun i => (X i).ofObj (Y i) (f i)).gen_obj

theorem Integral.pack {f : ∀ i, (X i).fiber ⟶ₒ (Y i).fiber}
    (h : ∀ i, (X i).Integral (Y i) (f i)) :
    (Bundle.pack X).Integral (Bundle.pack Y) (Obj.Hom.pack f) :=
  (Hom.pack fun i => (h i).lift).integral

end

section

variable (X : ι → A.Bundle)

@[acproj] theorem tensor_obj : (tensor X).obj = Obj.tensor (fun i => (X i).obj) := rfl

@[acproj] theorem tensor_fiber : (tensor X).fiber = Obj.tensor (fun i => (X i).fiber) := rfl

@[acproj] theorem tensor_link :
    (tensor X).link = AddFun.Link.tensor (fun i => (X i).link) := rfl

variable {X} {Y Z : ι → A.Bundle}

def Hom.tensor (f : ∀ i, X i ⟶ᵦ Y i) : tensor X ⟶ᵦ tensor Y where
  obj := Obj.Hom.tensor (fun i => (f i).obj)
  fiber := Obj.Hom.tensor (fun i => (f i).fiber)
  comm := without_expected_type AddFun.Link.relHom.tensor (fun i => (f i).comm)

def Iso.tensor (e : ∀ i, X i ≅ᵦ Y i) : tensor X ≅ᵦ tensor Y where
  obj := Obj.Iso.tensor (fun i => (e i).obj)
  fiber := Obj.Iso.tensor (fun i => (e i).fiber)
  comm := without_expected_type AddFun.Link.relIso.tensor (fun i => (e i).comm)

@[simp] theorem Hom.tensor_obj (f : ∀ i, X i ⟶ᵦ Y i) :
    (Hom.tensor f).obj = Obj.Hom.tensor (fun i => (f i).obj) := rfl

@[simp] theorem Hom.tensor_fiber (f : ∀ i, X i ⟶ᵦ Y i) :
    (Hom.tensor f).fiber = Obj.Hom.tensor (fun i => (f i).fiber) := rfl

@[simp] theorem Iso.tensor_obj (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.tensor e).obj = Obj.Iso.tensor (fun i => (e i).obj) := rfl

@[simp] theorem Iso.tensor_fiber (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.tensor e).fiber = Obj.Iso.tensor (fun i => (e i).fiber) := rfl

@[simp] theorem Iso.tensor_hom (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.tensor e).hom = Hom.tensor (fun i => (e i).hom) := rfl

@[simp] theorem tensor_id (X : ι → A.Bundle) :
    Hom.tensor (fun i => (X i).id) = (tensor X).id :=
  Hom.ext (Obj.tensor_id (fun i => (X i).obj))

theorem Hom.tensor_comp (g : ∀ i, Y i ⟶ᵦ Z i) (f : ∀ i, X i ⟶ᵦ Y i) :
    Hom.tensor (fun i => g i ∘ᵦ f i) = Hom.tensor g ∘ᵦ Hom.tensor f :=
  Hom.ext (Obj.Hom.tensor_comp (fun i => (g i).obj) (fun i => (f i).obj))

@[simp] theorem Hom.tensor_comp_tensor (g : ∀ i, Y i ⟶ᵦ Z i) (f : ∀ i, X i ⟶ᵦ Y i) :
    Hom.tensor g ∘ᵦ Hom.tensor f = Hom.tensor (fun i => g i ∘ᵦ f i) :=
  (Hom.tensor_comp g f).symm

@[simp] theorem Iso.tensor_refl (X : ι → A.Bundle) :
    Iso.tensor (fun i => Iso.refl (X i)) = Iso.refl (Bundle.tensor X) :=
  Iso.ext (Obj.Iso.tensor_refl _)

theorem Iso.tensor_trans (e : ∀ i, X i ≅ᵦ Y i) (d : ∀ i, Y i ≅ᵦ Z i) :
    Iso.tensor (fun i => (e i).trans (d i)) = (Iso.tensor e).trans (Iso.tensor d) :=
  Iso.ext (Obj.Iso.tensor_trans _ _)

@[simp] theorem Iso.tensor_symm (e : ∀ i, X i ≅ᵦ Y i) :
    (Iso.tensor e).symm = Iso.tensor (fun i => (e i).symm) :=
  Iso.ext (Obj.Iso.tensor_symm _)

theorem gen_tensor (X Y : ι → A.Bundle) (f : ∀ i, (X i).obj ⟶ₒ (Y i).obj) :
    (tensor X).gen (tensor Y) (Obj.Hom.tensor f) =
      Obj.Hom.tensor (fun i => (X i).gen (Y i) (f i)) :=
  (Hom.tensor fun i => (X i).ofObj (Y i) (f i)).gen_obj

theorem Integral.tensor {f : ∀ i, (X i).fiber ⟶ₒ (Y i).fiber}
    (h : ∀ i, (X i).Integral (Y i) (f i)) :
    (Bundle.tensor X).Integral (Bundle.tensor Y) (Obj.Hom.tensor f) :=
  (Hom.tensor fun i => (h i).lift).integral

end

def packZero (X : Fin 0 → A.Bundle) : pack X ≅ᵦ A.unit where
  obj := Obj.packZero (fun i => (X i).obj)
  fiber := Obj.packZero (fun i => (X i).fiber)
  comm := AddFun.Link.rel_packZero (fun i => (X i).link)

@[simp] theorem packZero_obj (X : Fin 0 → A.Bundle) :
    (packZero X).obj = Obj.packZero (fun i => (X i).obj) := rfl

@[simp] theorem packZero_fiber (X : Fin 0 → A.Bundle) :
    (packZero X).fiber = Obj.packZero (fun i => (X i).fiber) := rfl

theorem packZero_nat {X X' : Fin 0 → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (packZero X').hom ∘ᵦ Hom.pack f =
      A.unit.id ∘ᵦ (packZero X).hom :=
  Hom.ext (Obj.packZero_sq (fun i => (f i).obj)).w

def packSucc (X : Fin (n+1) → A.Bundle) :
    pack X ≅ᵦ X 0 ⊗ᵦ pack (fun i => X i.succ) where
  obj := Obj.packSucc (fun i => (X i).obj)
  fiber := Obj.packSucc (fun i => (X i).fiber)
  comm := AddFun.Link.rel_packSucc (fun i => (X i).link)

@[simp] theorem packSucc_obj (X : Fin (n+1) → A.Bundle) :
    (packSucc X).obj = Obj.packSucc (fun i => (X i).obj) := rfl

@[simp] theorem packSucc_fiber (X : Fin (n+1) → A.Bundle) :
    (packSucc X).fiber = Obj.packSucc (fun i => (X i).fiber) := rfl

theorem packSucc_nat {X X' : Fin (n+1) → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (packSucc X').hom ∘ᵦ Hom.pack f =
      f 0 ⊗ₕᵦ Hom.pack (fun i => f i.succ) ∘ᵦ (packSucc X).hom :=
  Hom.ext (Obj.packSucc_sq (fun i => (f i).obj)).w

def tensorEquiv (e : ι ≃ κ) (X : κ → A.Bundle) :
    tensor (fun i : ι => X (e i)) ≅ᵦ tensor X where
  obj := Obj.tensorEquiv e (fun i => (X i).obj)
  fiber := Obj.tensorEquiv e (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorEquiv e (fun i => (X i).link)

@[simp] theorem tensorEquiv_obj (e : ι ≃ κ) (X : κ → A.Bundle) :
    (tensorEquiv e X).obj = Obj.tensorEquiv e (fun i => (X i).obj) := rfl

@[simp] theorem tensorEquiv_fiber (e : ι ≃ κ) (X : κ → A.Bundle) :
    (tensorEquiv e X).fiber = Obj.tensorEquiv e (fun i => (X i).fiber) := rfl

theorem tensorEquiv_nat (e : ι ≃ κ) {X X' : κ → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorEquiv e X').hom ∘ᵦ Hom.tensor (fun i : ι => f (e i)) =
      Hom.tensor f ∘ᵦ (tensorEquiv e X).hom :=
  Hom.ext (Obj.tensorEquiv_sq e (fun i => (f i).obj)).w

def tensorEmpty [IsEmpty ι] (X : ι → A.Bundle) :
    tensor X ≅ᵦ A.unit where
  obj := Obj.tensorEmpty (fun i => (X i).obj)
  fiber := Obj.tensorEmpty (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorEmpty (fun i => (X i).link)

@[simp] theorem tensorEmpty_obj [IsEmpty ι] (X : ι → A.Bundle) :
    (tensorEmpty X).obj = Obj.tensorEmpty (fun i => (X i).obj) := rfl

@[simp] theorem tensorEmpty_fiber [IsEmpty ι] (X : ι → A.Bundle) :
    (tensorEmpty X).fiber = Obj.tensorEmpty (fun i => (X i).fiber) := rfl

theorem tensorEmpty_nat [IsEmpty ι] {X X' : ι → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorEmpty X').hom ∘ᵦ Hom.tensor f =
      A.unit.id ∘ᵦ (tensorEmpty X).hom :=
  Hom.ext (Obj.tensorEmpty_sq (fun i => (f i).obj)).w

def tensorOne [Unique ι] (X : ι → A.Bundle) :
    tensor X ≅ᵦ X default where
  obj := Obj.tensorOne (fun i => (X i).obj)
  fiber := Obj.tensorOne (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorOne (fun i => (X i).link)

@[simp] theorem tensorOne_obj [Unique ι] (X : ι → A.Bundle) :
    (tensorOne X).obj = Obj.tensorOne (fun i => (X i).obj) := rfl

@[simp] theorem tensorOne_fiber [Unique ι] (X : ι → A.Bundle) :
    (tensorOne X).fiber = Obj.tensorOne (fun i => (X i).fiber) := rfl

theorem tensorOne_nat [Unique ι] {X X' : ι → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorOne X').hom ∘ᵦ Hom.tensor f =
      f default ∘ᵦ (tensorOne X).hom :=
  Hom.ext (Obj.tensorOne_sq (fun i => (f i).obj)).w

def tensorUnit (A : AC) [A.Tensor] (ι : Type*) [Finite ι] :
    tensor (fun _ : ι => A.unit) ≅ᵦ A.unit where
  obj := Obj.tensorUnit A.C ι
  fiber := Obj.tensorUnit A.G ι
  comm := AddFun.Link.rel_tensorUnit A.η ι

@[simp] theorem tensorUnit_obj (A : AC) [A.Tensor] (ι : Type*) [Finite ι] :
    (tensorUnit A ι).obj = Obj.tensorUnit A.C ι := rfl

@[simp] theorem tensorUnit_fiber (A : AC) [A.Tensor] (ι : Type*) [Finite ι] :
    (tensorUnit A ι).fiber = Obj.tensorUnit A.G ι := rfl

def tensorSum (X : ι ⊕ κ → A.Bundle) :
    tensor X ≅ᵦ tensor (fun i : ι => X (.inl i)) ⊗ᵦ tensor (fun j : κ => X (.inr j)) where
  obj := Obj.tensorSum (fun i => (X i).obj)
  fiber := Obj.tensorSum (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorSum (fun i => (X i).link)

@[simp] theorem tensorSum_obj (X : ι ⊕ κ → A.Bundle) :
    (tensorSum X).obj = Obj.tensorSum (fun i => (X i).obj) := rfl

@[simp] theorem tensorSum_fiber (X : ι ⊕ κ → A.Bundle) :
    (tensorSum X).fiber = Obj.tensorSum (fun i => (X i).fiber) := rfl

theorem tensorSum_nat {X X' : ι ⊕ κ → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorSum X').hom ∘ᵦ Hom.tensor f =
      Hom.tensor (fun i : ι => f (.inl i)) ⊗ₕᵦ Hom.tensor (fun j : κ => f (.inr j)) ∘ᵦ
        (tensorSum X).hom :=
  Hom.ext (Obj.tensorSum_sq (fun i => (f i).obj)).w

def tensorProd (X : ι × κ → A.Bundle) :
    tensor X ≅ᵦ tensor (fun i : ι => tensor (fun j : κ => X (i,j))) where
  obj := Obj.tensorProd (fun i => (X i).obj)
  fiber := Obj.tensorProd (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorProd (fun i => (X i).link)

@[simp] theorem tensorProd_obj (X : ι × κ → A.Bundle) :
    (tensorProd X).obj = Obj.tensorProd (fun i => (X i).obj) := rfl

@[simp] theorem tensorProd_fiber (X : ι × κ → A.Bundle) :
    (tensorProd X).fiber = Obj.tensorProd (fun i => (X i).fiber) := rfl

theorem tensorProd_nat {X X' : ι × κ → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorProd X').hom ∘ᵦ Hom.tensor f =
      Hom.tensor (fun i : ι => Hom.tensor (fun j : κ => f (i,j))) ∘ᵦ (tensorProd X).hom :=
  Hom.ext (Obj.tensorProd_sq (fun i => (f i).obj)).w

def tensorSigma (X : Sigma β → A.Bundle) :
    tensor X ≅ᵦ tensor (fun i : ι => tensor (fun j : β i => X ⟨i,j⟩)) where
  obj := Obj.tensorSigma (fun i => (X i).obj)
  fiber := Obj.tensorSigma (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorSigma (fun i => (X i).link)

@[simp] theorem tensorSigma_obj (X : Sigma β → A.Bundle) :
    (tensorSigma X).obj = Obj.tensorSigma (fun i => (X i).obj) := rfl

@[simp] theorem tensorSigma_fiber (X : Sigma β → A.Bundle) :
    (tensorSigma X).fiber = Obj.tensorSigma (fun i => (X i).fiber) := rfl

theorem tensorSigma_nat {X X' : Sigma β → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorSigma X').hom ∘ᵦ Hom.tensor f =
      Hom.tensor (fun i : ι => Hom.tensor (fun j : β i => f ⟨i,j⟩)) ∘ᵦ (tensorSigma X).hom :=
  Hom.ext (Obj.tensorSigma_sq (fun i => (f i).obj)).w

def tensorTens (X Y : ι → A.Bundle) :
    tensor (fun i : ι => X i ⊗ᵦ Y i) ≅ᵦ tensor X ⊗ᵦ tensor Y where
  obj := Obj.tensorTens (fun i => (X i).obj) (fun i => (Y i).obj)
  fiber := Obj.tensorTens (fun i => (X i).fiber) (fun i => (Y i).fiber)
  comm := AddFun.Link.rel_tensorTens (fun i => (X i).link) (fun i => (Y i).link)

@[simp] theorem tensorTens_obj (X Y : ι → A.Bundle) :
    (tensorTens X Y).obj = Obj.tensorTens (fun i => (X i).obj) (fun i => (Y i).obj) := rfl

@[simp] theorem tensorTens_fiber (X Y : ι → A.Bundle) :
    (tensorTens X Y).fiber = Obj.tensorTens (fun i => (X i).fiber) (fun i => (Y i).fiber) := rfl

theorem tensorTens_nat {X Y X' Y' : ι → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) (g : ∀ i, Y i ⟶ᵦ Y' i) :
    (tensorTens X' Y').hom ∘ᵦ Hom.tensor (fun i : ι => f i ⊗ₕᵦ g i) =
      Hom.tensor f ⊗ₕᵦ Hom.tensor g ∘ᵦ (tensorTens X Y).hom :=
  Hom.ext (Obj.tensorTens_sq (fun i => (f i).obj) (fun i => (g i).obj)).w

def tensorOption (X : Option ι → A.Bundle) :
    tensor X ≅ᵦ X none ⊗ᵦ tensor (fun i : ι => X (some i)) where
  obj := Obj.tensorOption (fun i => (X i).obj)
  fiber := Obj.tensorOption (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorOption (fun i => (X i).link)

@[simp] theorem tensorOption_obj (X : Option ι → A.Bundle) :
    (tensorOption X).obj = Obj.tensorOption (fun i => (X i).obj) := rfl

@[simp] theorem tensorOption_fiber (X : Option ι → A.Bundle) :
    (tensorOption X).fiber = Obj.tensorOption (fun i => (X i).fiber) := rfl

theorem tensorOption_nat {X X' : Option ι → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorOption X').hom ∘ᵦ Hom.tensor f =
      f none ⊗ₕᵦ Hom.tensor (fun i : ι => f (some i)) ∘ᵦ (tensorOption X).hom :=
  Hom.ext (Obj.tensorOption_sq (fun i => (f i).obj)).w

def tensorBool (X : Bool → A.Bundle) :
    tensor X ≅ᵦ X false ⊗ᵦ X true where
  obj := Obj.tensorBool (fun i => (X i).obj)
  fiber := Obj.tensorBool (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorBool (fun i => (X i).link)

@[simp] theorem tensorBool_obj (X : Bool → A.Bundle) :
    (tensorBool X).obj = Obj.tensorBool (fun i => (X i).obj) := rfl

@[simp] theorem tensorBool_fiber (X : Bool → A.Bundle) :
    (tensorBool X).fiber = Obj.tensorBool (fun i => (X i).fiber) := rfl

theorem tensorBool_nat {X X' : Bool → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorBool X').hom ∘ᵦ Hom.tensor f =
      f false ⊗ₕᵦ f true ∘ᵦ (tensorBool X).hom :=
  Hom.ext (Obj.tensorBool_sq (fun i => (f i).obj)).w

def tensorFinTwo (X : Fin 2 → A.Bundle) :
    tensor X ≅ᵦ X 0 ⊗ᵦ X 1 where
  obj := Obj.tensorFinTwo (fun i => (X i).obj)
  fiber := Obj.tensorFinTwo (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorFinTwo (fun i => (X i).link)

@[simp] theorem tensorFinTwo_obj (X : Fin 2 → A.Bundle) :
    (tensorFinTwo X).obj = Obj.tensorFinTwo (fun i => (X i).obj) := rfl

@[simp] theorem tensorFinTwo_fiber (X : Fin 2 → A.Bundle) :
    (tensorFinTwo X).fiber = Obj.tensorFinTwo (fun i => (X i).fiber) := rfl

theorem tensorFinTwo_nat {X X' : Fin 2 → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorFinTwo X').hom ∘ᵦ Hom.tensor f =
      f 0 ⊗ₕᵦ f 1 ∘ᵦ (tensorFinTwo X).hom :=
  Hom.ext (Obj.tensorFinTwo_sq (fun i => (f i).obj)).w

def tensorFinSucc (X : Fin (n+1) → A.Bundle) :
    tensor X ≅ᵦ X 0 ⊗ᵦ tensor (fun i : Fin n => X i.succ) where
  obj := Obj.tensorFinSucc (fun i => (X i).obj)
  fiber := Obj.tensorFinSucc (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorFinSucc (fun i => (X i).link)

@[simp] theorem tensorFinSucc_obj (X : Fin (n+1) → A.Bundle) :
    (tensorFinSucc X).obj = Obj.tensorFinSucc (fun i => (X i).obj) := rfl

@[simp] theorem tensorFinSucc_fiber (X : Fin (n+1) → A.Bundle) :
    (tensorFinSucc X).fiber = Obj.tensorFinSucc (fun i => (X i).fiber) := rfl

theorem tensorFinSucc_nat {X X' : Fin (n+1) → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorFinSucc X').hom ∘ᵦ Hom.tensor f =
      f 0 ⊗ₕᵦ Hom.tensor (fun i : Fin n => f i.succ) ∘ᵦ (tensorFinSucc X).hom :=
  Hom.ext (Obj.tensorFinSucc_sq (fun i => (f i).obj)).w

def tensorSplit (i₀ : ι) (X : ι → A.Bundle) :
    tensor X ≅ᵦ X i₀ ⊗ᵦ tensor (fun i : {i // i ≠ i₀} => X i.val) where
  obj := Obj.tensorSplit i₀ (fun i => (X i).obj)
  fiber := Obj.tensorSplit i₀ (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorSplit i₀ (fun i => (X i).link)

@[simp] theorem tensorSplit_obj (i₀ : ι) (X : ι → A.Bundle) :
    (tensorSplit i₀ X).obj = Obj.tensorSplit i₀ (fun i => (X i).obj) := rfl

@[simp] theorem tensorSplit_fiber (i₀ : ι) (X : ι → A.Bundle) :
    (tensorSplit i₀ X).fiber = Obj.tensorSplit i₀ (fun i => (X i).fiber) := rfl

theorem tensorSplit_nat (i₀ : ι) {X X' : ι → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorSplit i₀ X').hom ∘ᵦ Hom.tensor f =
      f i₀ ⊗ₕᵦ Hom.tensor (fun i : {i // i ≠ i₀} => f i.val) ∘ᵦ (tensorSplit i₀ X).hom :=
  Hom.ext (Obj.tensorSplit_sq i₀ (fun i => (f i).obj)).w

def tensorSubtype (p : ι → Prop) (X : ι → A.Bundle) :
    tensor X ≅ᵦ
      tensor (fun i : {i // p i} => X i.val) ⊗ᵦ tensor (fun i : {i // ¬p i} => X i.val) where
  obj := Obj.tensorSubtype p (fun i => (X i).obj)
  fiber := Obj.tensorSubtype p (fun i => (X i).fiber)
  comm := AddFun.Link.rel_tensorSubtype p (fun i => (X i).link)

@[simp] theorem tensorSubtype_obj (p : ι → Prop) (X : ι → A.Bundle) :
    (tensorSubtype p X).obj = Obj.tensorSubtype p (fun i => (X i).obj) := rfl

@[simp] theorem tensorSubtype_fiber (p : ι → Prop) (X : ι → A.Bundle) :
    (tensorSubtype p X).fiber = Obj.tensorSubtype p (fun i => (X i).fiber) := rfl

theorem tensorSubtype_nat (p : ι → Prop) {X X' : ι → A.Bundle}
    (f : ∀ i, X i ⟶ᵦ X' i) :
    (tensorSubtype p X').hom ∘ᵦ Hom.tensor f =
      Hom.tensor (fun i : {i // p i} => f i.val) ⊗ₕᵦ Hom.tensor (fun i : {i // ¬p i} => f i.val) ∘ᵦ
        (tensorSubtype p X).hom :=
  Hom.ext (Obj.tensorSubtype_sq p (fun i => (f i).obj)).w

section
variable {X : ι → A.Bundle} {Y : κ → A.Bundle}

def Hom.tensorEquiv (e : ι ≃ κ) (f : ∀ i, X i ⟶ᵦ Y (e i)) :
    Bundle.tensor X ⟶ᵦ Bundle.tensor Y :=
  (Bundle.tensorEquiv e Y).hom ∘ᵦ Hom.tensor f

def Iso.tensorEquiv (e : ι ≃ κ) (f : ∀ i, X i ≅ᵦ Y (e i)) :
    Bundle.tensor X ≅ᵦ Bundle.tensor Y :=
  (Iso.tensor f).trans (Bundle.tensorEquiv e Y)

theorem Iso.tensorEquiv_hom (e : ι ≃ κ) (f : ∀ i, X i ≅ᵦ Y (e i)) :
    (Iso.tensorEquiv e f).hom = Hom.tensorEquiv e (fun i => (f i).hom) := rfl

@[simp] theorem Hom.tensorEquiv_obj (e : ι ≃ κ) (f : ∀ i, X i ⟶ᵦ Y (e i)) :
    (Hom.tensorEquiv e f).obj =
      Obj.Hom.tensorEquiv (X := fun i => (X i).obj) (Y := fun i => (Y i).obj)
        e (fun i => (f i).obj) := rfl

@[simp] theorem Hom.tensorEquiv_fiber (e : ι ≃ κ) (f : ∀ i, X i ⟶ᵦ Y (e i)) :
    (Hom.tensorEquiv e f).fiber =
      Obj.Hom.tensorEquiv (X := fun i => (X i).fiber) (Y := fun i => (Y i).fiber)
        e (fun i => (f i).fiber) := rfl

@[simp] theorem Iso.tensorEquiv_obj (e : ι ≃ κ) (f : ∀ i, X i ≅ᵦ Y (e i)) :
    (Iso.tensorEquiv e f).obj =
      Obj.Iso.tensorEquiv (X := fun i => (X i).obj) (Y := fun i => (Y i).obj)
        e (fun i => (f i).obj) := rfl

@[simp] theorem Iso.tensorEquiv_fiber (e : ι ≃ κ) (f : ∀ i, X i ≅ᵦ Y (e i)) :
    (Iso.tensorEquiv e f).fiber =
      Obj.Iso.tensorEquiv (X := fun i => (X i).fiber) (Y := fun i => (Y i).fiber)
        e (fun i => (f i).fiber) := rfl

end

end Bundle
end OAI.NumberTheory.BSD.AC
