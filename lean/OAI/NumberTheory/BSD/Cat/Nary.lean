module
public import OAI.NumberTheory.BSD.Cat.SMC.Nary
public import OAI.NumberTheory.BSD.Cat.SMC.Stage

/-!
# N-ary wirings in a tensor stage

* `Form α` (namespace `OAI.NumberTheory.BSD.Cat`): formal tensor expressions, incl. n-ary,
  with leaves tagged by `α`. `Path t u` syntax for structural isos.
  Exists when both sides use the same tags with same multiplicity (`bag`).
* `Obj.rewire X t u h` for an assignment `X : α → C.Obj`: structural iso
  given bag equality. For coherence give wires distinct tags.
* Named isos for frequently used patterns in this file.

Downstream: naturality, exactness, coherence, pure points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open BSD.Cat

variable {C : Stage} [C.Tensor]
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

variable {α : Type*} {t u : Form α}

@[implicit_reducible] def realize (X : α → C.Obj) (t : Form α) : C.Obj :=
  t.eval fun i => (X i).sObj

def realizePath (X : α → C.Obj) (p : Form.Path t u) : realize X t ≅ₒ realize X u :=
  Iso.ofSMC (p.eval fun i => (X i).sObj)

def rewire (X : α → C.Obj) (t u : Form α) (h : t.bag = u.bag) :
    realize X t ≅ₒ realize X u :=
  realizePath X (Form.path t u h)

def packZero (X : Fin 0 → C.Obj) : pack X ≅ₒ C.unit :=
  (packFoldIso X).symm

def packSucc (X : Fin (n+1) → C.Obj) :
    pack X ≅ₒ X 0 ⊗ₒ pack (fun i => X i.succ) :=
  (packFoldIso X).symm.trans ((Iso.refl (X 0)).tens (packFoldIso fun i => X i.succ))

def tensorEquiv (e : ι ≃ κ) (X : κ → C.Obj) :
    tensor (fun i : ι => X (e i)) ≅ₒ tensor X :=
  realizePath X (Form.tensorEquiv ι κ e)

def tensorEmpty [IsEmpty ι] (X : ι → C.Obj) :
    tensor X ≅ₒ C.unit :=
  realizePath X (Form.tensorEmpty ι)

def tensorOne [Unique ι] (X : ι → C.Obj) :
    tensor X ≅ₒ X default :=
  realizePath X (Form.tensorOne ι)

def tensorUnit (C : Stage) [C.Tensor] (ι : Type*) [Finite ι] :
    tensor (fun _ : ι => C.unit) ≅ₒ C.unit :=
  realizePath Empty.elim (Form.tensorUnit ι)

def tensorSum (X : ι ⊕ κ → C.Obj) :
    tensor X ≅ₒ tensor (fun i : ι => X (.inl i)) ⊗ₒ tensor (fun j : κ => X (.inr j)) :=
  realizePath X (Form.tensorSum ι κ)

def tensorProd (X : ι × κ → C.Obj) :
    tensor X ≅ₒ tensor (fun i : ι => tensor (fun j : κ => X (i,j))) :=
  realizePath X (Form.tensorProd ι κ)

def tensorSigma (X : Sigma β → C.Obj) :
    tensor X ≅ₒ tensor (fun i : ι => tensor (fun j : β i => X ⟨i,j⟩)) :=
  realizePath X (Form.tensorSigma ι β)

def tensorTens (X Y : ι → C.Obj) :
    tensor (fun i : ι => X i ⊗ₒ Y i) ≅ₒ tensor X ⊗ₒ tensor Y :=
  realizePath (Sum.elim X Y) (Form.tensorTens ι)

def tensorOption (X : Option ι → C.Obj) :
    tensor X ≅ₒ X none ⊗ₒ tensor (fun i : ι => X (some i)) :=
  realizePath X (Form.tensorOption ι)

def tensorBool (X : Bool → C.Obj) :
    tensor X ≅ₒ X false ⊗ₒ X true :=
  realizePath X Form.tensorBool

def tensorFinTwo (X : Fin 2 → C.Obj) :
    tensor X ≅ₒ X 0 ⊗ₒ X 1 :=
  realizePath X Form.tensorFinTwo

def tensorFinSucc (X : Fin (n+1) → C.Obj) :
    tensor X ≅ₒ X 0 ⊗ₒ tensor (fun i : Fin n => X i.succ) :=
  realizePath X (Form.tensorFinSucc n)

def tensorSplit (i₀ : ι) (X : ι → C.Obj) :
    tensor X ≅ₒ X i₀ ⊗ₒ tensor (fun i : {i // i ≠ i₀} => X i.val) :=
  realizePath X (Form.tensorSplit ι i₀)

def tensorSubtype (p : ι → Prop) (X : ι → C.Obj) :
    tensor X ≅ₒ tensor (fun i : {i // p i} => X i.val) ⊗ₒ tensor (fun i : {i // ¬p i} => X i.val) :=
  realizePath X (Form.tensorSubtype ι p)

variable {X : ι → C.Obj} {Y : κ → C.Obj}

def Hom.tensorEquiv (e : ι ≃ κ) (f : ∀ i, X i ⟶ₒ Y (e i)) :
    Obj.tensor X ⟶ₒ Obj.tensor Y :=
  (Obj.tensorEquiv e Y).hom ∘ₒ Hom.tensor f

def Iso.tensorEquiv (e : ι ≃ κ) (f : ∀ i, X i ≅ₒ Y (e i)) :
    Obj.tensor X ≅ₒ Obj.tensor Y :=
  (Iso.tensor f).trans (Obj.tensorEquiv e Y)

theorem Iso.tensorEquiv_hom (e : ι ≃ κ) (f : ∀ i, X i ≅ₒ Y (e i)) :
    (Iso.tensorEquiv e f).hom = Hom.tensorEquiv e (fun i => (f i).hom) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
