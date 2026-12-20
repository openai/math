module
public import OAI.NumberTheory.BSD.Cat.SMC.Sq
public import OAI.NumberTheory.BSD.Cat.SMC.Nary

/-!
# N-ary functoriality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat
namespace SMC
open Obj
variable {C : SMC} [C.Tensor]
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}


section Fin
variable {X Y Z : Fin n → C.Obj}

namespace Obj

@[simp] theorem fold_id (X : Fin n → C.Obj) : Hom.fold (fun i => (X i).id) = (fold X).id := by
  induction n with
  | zero => exact Hom.fold_zero _
  | succ n ih =>
    rw [Hom.fold_succ, ih, id_tens_id]
    rfl

theorem Hom.fold_comp (g : ∀ i, Y i ⟶ˢ Z i) (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.fold (fun i => g i ∘ˢ f i) = Hom.fold g ∘ˢ Hom.fold f := by
  induction n with
  | zero =>
    rw [fold_zero, fold_zero, fold_zero]
    exact (id_comp C.unit.id).symm
  | succ n ih =>
    rw [fold_succ, fold_succ g, fold_succ f, ih]
    exact tens_comp _ _ _ _

@[simp] theorem pack_id (X : Fin n → C.Obj) : Hom.pack (fun i => (X i).id) = (pack X).id := by
  simp [Hom.pack]

theorem Hom.pack_comp (g : ∀ i, Y i ⟶ˢ Z i) (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.pack (fun i => g i ∘ˢ f i) = Hom.pack g ∘ˢ Hom.pack f := by
  simp [Hom.pack, Hom.fold_comp]

theorem packFoldIso_sq (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (packFoldIso X).hom (packFoldIso Y).hom (Hom.fold f) (Hom.pack f) :=
  ⟨by simp [Hom.pack]⟩

theorem packZero_sq {X Y : Fin 0 → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (packZero X).hom (packZero Y).hom (Hom.pack f) C.unit.id := by
  have h := (packFoldIso_sq f).vinv
  rw [Hom.fold_zero] at h
  exact h

theorem packSucc_sq {X Y : Fin (n+1) → C.Obj} (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (packSucc X).hom (packSucc Y).hom (Hom.pack f)
      (f 0 ⊗ʰ Hom.pack (fun i => f i.succ)) := by
  have h := (packFoldIso_sq f).vinv
  rw [Hom.fold_succ] at h
  exact h.vert ((Sq.vid (f 0)).tens (packFoldIso_sq _))

end Obj
end Fin

section
variable {X Y Z : Fin n → C.Obj}

namespace Obj

def Iso.fold (e : ∀ i, X i ≅ˢ Y i) : Obj.fold X ≅ˢ Obj.fold Y where
  hom := Hom.fold fun i => (e i).hom
  inv := Hom.fold fun i => (e i).inv
  inv_hom := by rw [← Hom.fold_comp]; simp
  hom_inv := by rw [← Hom.fold_comp]; simp

@[simp] theorem Iso.fold_hom (e : ∀ i, X i ≅ˢ Y i) :
    (Iso.fold e).hom = Hom.fold (fun i => (e i).hom) := rfl

@[simp] theorem Iso.fold_inv (e : ∀ i, X i ≅ˢ Y i) :
    (Iso.fold e).inv = Hom.fold (fun i => (e i).inv) := rfl

@[simp] theorem Hom.fold_comp_fold (g : ∀ i, Y i ⟶ˢ Z i) (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.fold g ∘ˢ Hom.fold f = Hom.fold (fun i => g i ∘ˢ f i) :=
  (fold_comp g f).symm

end Obj

theorem Sq.fold {A B : Fin n → C.Obj}
    {l : ∀ i, A i ⟶ˢ X i} {r : ∀ i, B i ⟶ˢ Y i}
    {t : ∀ i, A i ⟶ˢ B i} {b : ∀ i, X i ⟶ˢ Y i}
    (h : ∀ i, Sq (l i) (r i) (t i) (b i)) :
    Sq (Hom.fold l) (Hom.fold r) (Hom.fold t) (Hom.fold b) :=
  ⟨by simp [fun i => (h i).w]⟩

end

section
variable {X Y Z : Fin n → C.Obj}

namespace Obj

def Iso.pack (e : ∀ i, X i ≅ˢ Y i) : Obj.pack X ≅ˢ Obj.pack Y where
  hom := Hom.pack fun i => (e i).hom
  inv := Hom.pack fun i => (e i).inv
  inv_hom := by rw [← Hom.pack_comp]; simp
  hom_inv := by rw [← Hom.pack_comp]; simp

@[simp] theorem Iso.pack_hom (e : ∀ i, X i ≅ˢ Y i) :
    (Iso.pack e).hom = Hom.pack (fun i => (e i).hom) := rfl

@[simp] theorem Iso.pack_inv (e : ∀ i, X i ≅ˢ Y i) :
    (Iso.pack e).inv = Hom.pack (fun i => (e i).inv) := rfl

@[simp] theorem Hom.pack_comp_pack (g : ∀ i, Y i ⟶ˢ Z i) (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.pack g ∘ˢ Hom.pack f = Hom.pack (fun i => g i ∘ˢ f i) :=
  (pack_comp g f).symm

end Obj

theorem Sq.pack {A B : Fin n → C.Obj}
    {l : ∀ i, A i ⟶ˢ X i} {r : ∀ i, B i ⟶ˢ Y i}
    {t : ∀ i, A i ⟶ˢ B i} {b : ∀ i, X i ⟶ˢ Y i}
    (h : ∀ i, Sq (l i) (r i) (t i) (b i)) :
    Sq (Hom.pack l) (Hom.pack r) (Hom.pack t) (Hom.pack b) :=
  ⟨by simp [fun i => (h i).w]⟩

end

@[simp] theorem Obj.tensor_id (X : ι → C.Obj) :
    Hom.tensor (fun i => (X i).id) = (tensor X).id :=
  pack_id _

theorem Obj.Hom.tensor_comp {X Y Z : ι → C.Obj}
    (g : ∀ i, Y i ⟶ˢ Z i) (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.tensor (fun i => g i ∘ˢ f i) = Hom.tensor g ∘ˢ Hom.tensor f :=
  Hom.pack_comp _ _

section
variable {X Y Z : ι → C.Obj}

namespace Obj

def Iso.tensor (e : ∀ i, X i ≅ˢ Y i) : Obj.tensor X ≅ˢ Obj.tensor Y where
  hom := Hom.tensor fun i => (e i).hom
  inv := Hom.tensor fun i => (e i).inv
  inv_hom := by rw [← Hom.tensor_comp]; simp
  hom_inv := by rw [← Hom.tensor_comp]; simp

@[simp] theorem Iso.tensor_hom (e : ∀ i, X i ≅ˢ Y i) :
    (Iso.tensor e).hom = Hom.tensor (fun i => (e i).hom) := rfl

@[simp] theorem Iso.tensor_inv (e : ∀ i, X i ≅ˢ Y i) :
    (Iso.tensor e).inv = Hom.tensor (fun i => (e i).inv) := rfl

@[simp] theorem Hom.tensor_comp_tensor (g : ∀ i, Y i ⟶ˢ Z i) (f : ∀ i, X i ⟶ˢ Y i) :
    Hom.tensor g ∘ˢ Hom.tensor f = Hom.tensor (fun i => g i ∘ˢ f i) :=
  (tensor_comp g f).symm

end Obj

theorem Sq.tensor {A B : ι → C.Obj}
    {l : ∀ i, A i ⟶ˢ X i} {r : ∀ i, B i ⟶ˢ Y i}
    {t : ∀ i, A i ⟶ˢ B i} {b : ∀ i, X i ⟶ˢ Y i}
    (h : ∀ i, Sq (l i) (r i) (t i) (b i)) :
    Sq (Hom.tensor l) (Hom.tensor r) (Hom.tensor t) (Hom.tensor b) :=
  ⟨by simp [fun i => (h i).w]⟩

end

namespace Obj

variable {X : ι → C.Obj} {Y : κ → C.Obj}

def Hom.tensorEquiv (e : ι ≃ κ) (f : ∀ i, X i ⟶ˢ Y (e i)) :
    Obj.tensor X ⟶ˢ Obj.tensor Y :=
  (Obj.tensorEquiv e Y).hom ∘ˢ Hom.tensor f

def Iso.tensorEquiv (e : ι ≃ κ) (f : ∀ i, X i ≅ˢ Y (e i)) :
    Obj.tensor X ≅ˢ Obj.tensor Y :=
  (Iso.tensor f).trans (Obj.tensorEquiv e Y)

end Obj

end SMC
end OAI.NumberTheory.BSD.Cat
