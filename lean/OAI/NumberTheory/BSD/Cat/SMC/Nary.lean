module
public import Mathlib.Basic.Finite.Sum
public import OAI.NumberTheory.BSD.Cat.SMC.Form
public import Mathlib.Data.Fintype.BigOperators

/-!
# Frequently used wirings (generic)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat

namespace Form
variable (ι : Type*) [Finite ι] (κ : Type*) [Finite κ]
variable (β : ι → Type*) [∀ i, Finite (β i)] (n : ℕ)

def tensorEquiv (e : ι ≃ κ) :
    Path (α := κ)
      (tensor (fun i : ι => var (e i)))
      (tensor (fun i : κ => var i)) :=
  path _ _ (by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simp only [bag_tensor]
    exact Equiv.sum_comp e (fun i => (var i).bag))

def tensorEmpty [IsEmpty ι] :
    Path (α := ι)
      (tensor (fun i : ι => var i))
      unit :=
  path _ _ (by
    let := Fintype.ofFinite ι
    simp)

def tensorOne [Unique ι] :
    Path (α := ι)
      (tensor (fun i : ι => var i))
      (var default) :=
  path _ _ (by
    simp)

def tensorUnit :
    Path (α := Empty)
      (tensor (fun _ : ι => unit))
      unit :=
  path _ _ (by
    let := Fintype.ofFinite ι
    simp)

def tensorSum :
    Path (α := ι ⊕ κ)
      (tensor (fun i : ι ⊕ κ => var i))
      (tens (tensor (fun i : ι => var (.inl i))) (tensor (fun j : κ => var (.inr j)))) :=
  path _ _ (by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simp only [bag_tensor, bag_tens, Fintype.sum_sum_type])

def tensorProd :
    Path (α := ι × κ)
      (tensor (fun i : ι × κ => var i))
      (tensor (fun i : ι => tensor (fun j : κ => var (i,j)))) :=
  path _ _ (by
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    simp only [bag_tensor, Fintype.sum_prod_type])

def tensorSigma :
    Path (α := Sigma β)
      (tensor (fun i : Sigma β => var i))
      (tensor (fun i : ι => tensor (fun j : β i => var ⟨i,j⟩))) :=
  path _ _ (by
    let := Fintype.ofFinite ι
    let : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite _
    simp only [bag_tensor, Fintype.sum_sigma])

def tensorTens :
    Path (α := ι ⊕ ι)
      (tensor (fun i : ι => tens (var (.inl i)) (var (.inr i))))
      (tens (tensor (fun i : ι => var (.inl i))) (tensor (fun i : ι => var (.inr i)))) :=
  path _ _ (by
    let := Fintype.ofFinite ι
    simp only [bag_tensor, bag_tens, Finset.sum_add_distrib])

def tensorOption :
    Path (α := Option ι)
      (tensor (fun i : Option ι => var i))
      (tens (var none) (tensor (fun i : ι => var (some i)))) :=
  path _ _ (by
    let := Fintype.ofFinite ι
    simp only [bag_tensor, bag_tens, Fintype.sum_option])

def tensorBool :
    Path (α := Bool)
      (tensor (fun i : Bool => var i))
      (tens (var false) (var true)) :=
  path _ _ (by
    simp [add_comm])

def tensorFinTwo :
    Path (α := Fin 2)
      (tensor (fun i : Fin 2 => var i))
      (tens (var 0) (var 1)) :=
  path _ _ (by
    simp only [bag_tensor, bag_tens, Fin.sum_univ_two])

def tensorFinSucc :
    Path (α := Fin (n+1))
      (tensor (fun i : Fin (n+1) => var i))
      (tens (var 0) (tensor (fun i : Fin n => var i.succ))) :=
  path _ _ (by
    simp only [bag_tensor, bag_tens, Fin.sum_univ_succ])

def tensorSplit (i₀ : ι) :
    Path (α := ι)
      (tensor (fun i : ι => var i))
      (tens (var i₀) (tensor (fun i : {i // i ≠ i₀} => var i.val))) :=
  path _ _ (by
    classical
    let := Fintype.ofFinite ι
    simp only [bag_tens, bag_tensor]
    exact Fintype.sum_eq_add_sum_subtype_ne _ _)

def tensorSubtype (p : ι → Prop) :
    Path (α := ι)
      (tensor (fun i : ι => var i))
      (tens (tensor (fun i : {i // p i} => var i.val)) (tensor (fun i : {i // ¬p i} => var i.val))) :=
  path _ _ (by
    classical
    let := Fintype.ofFinite ι
    simp only [bag_tens, bag_tensor]
    exact (Fintype.sum_subtype_add_sum_subtype p _).symm)

end Form

namespace SMC.Obj
variable {C : SMC} [C.Tensor]
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

def tensorEquiv (e : ι ≃ κ) (X : κ → C.Obj) :
    tensor (fun i : ι => X (e i)) ≅ˢ tensor X :=
  (Form.tensorEquiv ι κ e).eval X

def tensorEmpty [IsEmpty ι] (X : ι → C.Obj) :
    tensor X ≅ˢ C.unit :=
  (Form.tensorEmpty ι).eval X

def tensorOne [Unique ι] (X : ι → C.Obj) :
    tensor X ≅ˢ X default :=
  (Form.tensorOne ι).eval X

def tensorUnit (C : SMC) [C.Tensor] (ι : Type*) [Finite ι] :
    tensor (fun _ : ι => C.unit) ≅ˢ C.unit :=
  (Form.tensorUnit ι).eval Empty.elim

def tensorSum (X : ι ⊕ κ → C.Obj) :
    tensor X ≅ˢ tensor (fun i : ι => X (.inl i)) ⊗ˢ tensor (fun j : κ => X (.inr j)) :=
  (Form.tensorSum ι κ).eval X

def tensorProd (X : ι × κ → C.Obj) :
    tensor X ≅ˢ tensor (fun i : ι => tensor (fun j : κ => X (i,j))) :=
  (Form.tensorProd ι κ).eval X

def tensorSigma (X : Sigma β → C.Obj) :
    tensor X ≅ˢ tensor (fun i : ι => tensor (fun j : β i => X ⟨i,j⟩)) :=
  (Form.tensorSigma ι β).eval X

def tensorTens (X Y : ι → C.Obj) :
    tensor (fun i : ι => X i ⊗ˢ Y i) ≅ˢ tensor X ⊗ˢ tensor Y :=
  (Form.tensorTens ι).eval (Sum.elim X Y)

def tensorOption (X : Option ι → C.Obj) :
    tensor X ≅ˢ X none ⊗ˢ tensor (fun i : ι => X (some i)) :=
  (Form.tensorOption ι).eval X

def tensorBool (X : Bool → C.Obj) :
    tensor X ≅ˢ X false ⊗ˢ X true :=
  Form.tensorBool.eval X

def tensorFinTwo (X : Fin 2 → C.Obj) :
    tensor X ≅ˢ X 0 ⊗ˢ X 1 :=
  Form.tensorFinTwo.eval X

def tensorFinSucc (X : Fin (n+1) → C.Obj) :
    tensor X ≅ˢ X 0 ⊗ˢ tensor (fun i : Fin n => X i.succ) :=
  (Form.tensorFinSucc n).eval X

def tensorSplit (i₀ : ι) (X : ι → C.Obj) :
    tensor X ≅ˢ X i₀ ⊗ˢ tensor (fun i : {i // i ≠ i₀} => X i.val) :=
  (Form.tensorSplit ι i₀).eval X

def tensorSubtype (p : ι → Prop) (X : ι → C.Obj) :
    tensor X ≅ˢ tensor (fun i : {i // p i} => X i.val) ⊗ˢ tensor (fun i : {i // ¬p i} => X i.val) :=
  (Form.tensorSubtype ι p).eval X

end SMC.Obj
end OAI.NumberTheory.BSD.Cat
