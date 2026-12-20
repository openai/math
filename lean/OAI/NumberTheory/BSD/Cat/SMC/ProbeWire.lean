module
public import OAI.NumberTheory.BSD.Cat.SMC.Probe
public import OAI.NumberTheory.BSD.Cat.SMC.Nary

/-!
# Probes and wiring paths

A family of points can be combined according to any Form. Wirings send
such points to the corresponding points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC.Probe
open Obj
variable {C : SMC} [C.Tensor] (P : Probe C)
variable {α : Type*} {t u : Form α}
  {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
  {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

section
variable {X : α → C.Obj} (x : ∀ a, P.Pt (X a))

def form (t : Form α) : P.Pt (t.eval X) :=
  Form.rec x P.unit (fun _ _ => P.tens) (fun _ => P.pack) t

theorem act_path (p : Form.Path t u) :
    P.act (p.eval X).hom (P.form x t) = P.form x u := by
  induction p with
  | refl => exact P.act_id _
  | symm p ih => exact P.act_inv_of _ ih
  | trans p q ih jh =>
    exact (P.act_comp (q.eval X).hom (p.eval X).hom _).trans (by rw [ih,jh])
  | @tens t _ u _ p q ih jh =>
    exact (P.act_tens (p.eval X).hom (q.eval X).hom (P.form x t) (P.form x u)).trans
      (by rw [ih,jh]; rfl)
  | assoc t u v => exact P.act_assoc (P.form x t) (P.form x u) (P.form x v)
  | braid t u => exact P.act_braid (P.form x t) (P.form x u)
  | unitLeft t => exact P.act_unitLeft (P.form x t)
  | unitRight t => exact P.act_unitRight (P.form x t)
  | packZero t => exact P.act_packZero (fun i => P.form x (t i))
  | packSucc t => exact P.act_packSucc (fun i => P.form x (t i))

theorem act_path_inv (p : Form.Path t u) :
    P.act (p.eval X).inv (P.form x u) = P.form x t :=
  P.act_inv_of _ (P.act_path x p)

end

open scoped Classical

theorem act_tensorEquiv_comp (e : ι ≃ κ) (X : κ → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorEquiv e X).hom (P.tensor (fun i : ι => x (e i))) =
    P.tensor x :=
  P.act_path x (Form.tensorEquiv ι κ e)

@[simp] theorem act_tensorEquiv_inv (e : ι ≃ κ) (X : κ → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorEquiv e X).inv (P.tensor x) =
    P.tensor (fun i : ι => x (e i)) :=
  P.act_inv_of _ (P.act_tensorEquiv_comp e X x)

@[simp] theorem act_tensorEquiv (e : ι ≃ κ) (X : κ → C.Obj)
    (x : ∀ i, P.Pt (X (e i))) :
    P.act (tensorEquiv e X).hom (P.tensor x) =
    P.tensor (e.piCongrLeft (fun i => P.Pt (X i)) x) := by
  have h := P.act_tensorEquiv_comp e X (e.piCongrLeft (fun i => P.Pt (X i)) x)
  simpa only [Equiv.piCongrLeft_apply_apply] using h

@[simp] theorem act_tensorEmpty [IsEmpty ι] (X : ι → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorEmpty X).hom (P.tensor x) =
    P.unit :=
  P.act_path x (Form.tensorEmpty ι)

@[simp] theorem act_tensorEmpty_inv [IsEmpty ι] (X : ι → C.Obj) :
    P.act (tensorEmpty X).inv P.unit =
    P.tensor (fun i => isEmptyElim i) :=
  P.act_inv_of _ (P.act_tensorEmpty X _)

@[simp] theorem act_tensorOne [Unique ι] (X : ι → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorOne X).hom (P.tensor x) =
    x default :=
  P.act_path x (Form.tensorOne ι)

@[simp] theorem act_tensorOne_inv [Unique ι] (X : ι → C.Obj)
    (x : P.Pt (X default)) :
    P.act (tensorOne X).inv x =
    P.tensor (fun i => (show default = i from Subsingleton.elim _ _) ▸ x) := by
  apply P.act_inv_of
  simp

@[simp] theorem act_tensorUnit (ι : Type*) [Finite ι] :
    P.act (tensorUnit C ι).hom (P.tensor (fun _ : ι => P.unit)) =
    P.unit :=
  P.act_path (X := Empty.elim) (fun i => Empty.elim i) (Form.tensorUnit ι)

@[simp] theorem act_tensorUnit_inv (ι : Type*) [Finite ι] :
    P.act (tensorUnit C ι).inv P.unit =
    P.tensor (fun _ : ι => P.unit) :=
  P.act_inv_of _ (P.act_tensorUnit ι)

@[simp] theorem act_tensorSum (X : ι ⊕ κ → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorSum X).hom (P.tensor x) =
    P.tens (P.tensor (fun i : ι => x (.inl i))) (P.tensor (fun j : κ => x (.inr j))) :=
  P.act_path x (Form.tensorSum ι κ)

@[simp] theorem act_tensorSum_inv (X : ι ⊕ κ → C.Obj)
    (x : ∀ i, P.Pt (X (.inl i)))
    (y : ∀ i, P.Pt (X (.inr i))) :
    P.act (tensorSum X).inv (P.tens (P.tensor x) (P.tensor y)) =
    P.tensor (Sum.rec x y) :=
  P.act_inv_of _ (P.act_tensorSum X (Sum.rec x y))

@[simp] theorem act_tensorProd (X : ι × κ → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorProd X).hom (P.tensor x) =
    P.tensor (fun i : ι => P.tensor (fun j : κ => x (i,j))) :=
  P.act_path x (Form.tensorProd ι κ)

@[simp] theorem act_tensorProd_inv (X : ι × κ → C.Obj)
    (x : ∀ i j, P.Pt (X (i,j))) :
    P.act (tensorProd X).inv (P.tensor (fun i => P.tensor (x i))) =
    P.tensor (X := X) (fun z => x z.1 z.2) :=
  P.act_inv_of _ (P.act_tensorProd X (fun z => x z.1 z.2))

@[simp] theorem act_tensorSigma (X : Sigma β → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorSigma X).hom (P.tensor x) =
    P.tensor (fun i : ι => P.tensor (fun j : β i => x ⟨i,j⟩)) :=
  P.act_path x (Form.tensorSigma ι β)

@[simp] theorem act_tensorSigma_inv (X : Sigma β → C.Obj)
    (x : ∀ i j, P.Pt (X ⟨i,j⟩)) :
    P.act (tensorSigma X).inv (P.tensor (fun i => P.tensor (x i))) =
    P.tensor (X := X) (fun z => x z.1 z.2) :=
  P.act_inv_of _ (P.act_tensorSigma X (fun z => x z.1 z.2))

@[simp] theorem act_tensorTens (X Y : ι → C.Obj)
    (x : ∀ i, P.Pt (X i))
    (y : ∀ i, P.Pt (Y i)) :
    P.act (tensorTens X Y).hom (P.tensor (fun i : ι => P.tens (x i) (y i))) =
    P.tens (P.tensor x) (P.tensor y) :=
  P.act_path (X := Sum.elim X Y)
    (Sum.rec (motive := fun j => P.Pt (Sum.elim X Y j)) x y) (Form.tensorTens ι)

@[simp] theorem act_tensorTens_inv (X Y : ι → C.Obj)
    (x : ∀ i, P.Pt (X i))
    (y : ∀ i, P.Pt (Y i)) :
    P.act (tensorTens X Y).inv (P.tens (P.tensor x) (P.tensor y)) =
    P.tensor (fun i : ι => P.tens (x i) (y i)) :=
  P.act_inv_of _ (P.act_tensorTens X Y x y)

@[simp] theorem act_tensorOption (X : Option ι → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorOption X).hom (P.tensor x) =
    P.tens (x none) (P.tensor (fun i : ι => x (some i))) :=
  P.act_path x (Form.tensorOption ι)

@[simp] theorem act_tensorOption_inv (X : Option ι → C.Obj)
    (x : P.Pt (X none))
    (y : ∀ i, P.Pt (X (some i))) :
    P.act (tensorOption X).inv (P.tens x (P.tensor y)) =
    P.tensor (Option.rec x y) :=
  P.act_inv_of _ (P.act_tensorOption X (Option.rec x y))

@[simp] theorem act_tensorBool (X : Bool → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorBool X).hom (P.tensor x) =
    P.tens (x false) (x true) :=
  P.act_path x (Form.tensorBool)

@[simp] theorem act_tensorBool_inv (X : Bool → C.Obj)
    (x : P.Pt (X false))
    (y : P.Pt (X true)) :
    P.act (tensorBool X).inv (P.tens x y) =
    P.tensor (Bool.rec x y) :=
  P.act_inv_of _ (P.act_tensorBool X (Bool.rec x y))

@[simp] theorem act_tensorFinTwo (X : Fin 2 → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorFinTwo X).hom (P.tensor x) =
    P.tens (x 0) (x 1) :=
  P.act_path x (Form.tensorFinTwo)

@[simp] theorem act_tensorFinTwo_inv (X : Fin 2 → C.Obj)
    (x : P.Pt (X 0))
    (y : P.Pt (X 1)) :
    P.act (tensorFinTwo X).inv (P.tens x y) =
    P.tensor (Fin.cons x (Fin.cons y (fun i => Fin.elim0 i))) := by
  apply P.act_inv_of
  simp

@[simp] theorem act_tensorFinSucc (X : Fin (n+1) → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorFinSucc X).hom (P.tensor x) =
    P.tens (x 0) (P.tensor (fun i : Fin n => x i.succ)) :=
  P.act_path x (Form.tensorFinSucc n)

@[simp] theorem act_tensorFinSucc_inv (X : Fin (n+1) → C.Obj)
    (x : P.Pt (X 0))
    (y : ∀ i : Fin n, P.Pt (X i.succ)) :
    P.act (tensorFinSucc X).inv (P.tens x (P.tensor y)) =
    P.tensor (Fin.cons x y) := by
  apply P.act_inv_of
  simp

@[simp] theorem act_tensorSplit (i₀ : ι) (X : ι → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorSplit i₀ X).hom (P.tensor x) =
    P.tens (x i₀) (P.tensor (fun i : {i // i ≠ i₀} => x i.val)) :=
  P.act_path x (Form.tensorSplit ι i₀)

@[simp] theorem act_tensorSplit_inv (i₀ : ι) (X : ι → C.Obj)
    (x : P.Pt (X i₀))
    (y : ∀ i : {i // i ≠ i₀}, P.Pt (X i.val)) :
    P.act (tensorSplit i₀ X).inv (P.tens x (P.tensor y)) =
    P.tensor (fun i => if h : i = i₀ then h.symm ▸ x else y ⟨i,h⟩) := by
  apply P.act_inv_of
  simp [show ∀ i : {i // i ≠ i₀}, i.val ≠ i₀ from fun i => i.property]

@[simp] theorem act_tensorSubtype (p : ι → Prop) (X : ι → C.Obj)
    (x : ∀ i, P.Pt (X i)) :
    P.act (tensorSubtype p X).hom (P.tensor x) =
    P.tens (P.tensor (fun i : {i // p i} => x i.val)) (P.tensor (fun i : {i // ¬p i} => x i.val)) :=
  P.act_path x (Form.tensorSubtype ι p)

@[simp] theorem act_tensorSubtype_inv (p : ι → Prop) (X : ι → C.Obj)
    (x : ∀ i : {i // p i}, P.Pt (X i.val))
    (y : ∀ i : {i // ¬p i}, P.Pt (X i.val)) :
    P.act (tensorSubtype p X).inv (P.tens (P.tensor x) (P.tensor y)) =
    P.tensor (fun i => if h : p i then x ⟨i,h⟩ else y ⟨i,h⟩) := by
  apply P.act_inv_of
  simp [show ∀ i : {i // p i}, p i.val from fun i => i.property,
    show ∀ i : {i // ¬p i}, ¬p i.val from fun i => i.property]

end OAI.NumberTheory.BSD.Cat.SMC.Probe
