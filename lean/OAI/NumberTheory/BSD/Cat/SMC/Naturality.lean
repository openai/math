module
public import OAI.NumberTheory.BSD.Cat.SMC.Basic

/-!
# Structural isos: naturality
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat
open SMC SMC.Obj
variable {C : SMC} [C.Tensor]

namespace Form
variable {α : Type*} {t u : Form α} {X Y : α → C.Obj}

def map (f : ∀ i, X i ⟶ˢ Y i) (t : Form α) : t.eval X ⟶ˢ t.eval Y :=
  Form.rec (motive := fun t => t.eval X ⟶ˢ t.eval Y)
    f C.unit.id
    (fun _ _ g h => g ⊗ʰ h)
    (fun _ m => Hom.pack m) t

theorem Path.sq (p : Path t u) (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (p.eval X).hom (p.eval Y).hom (t.map f) (u.map f) := by
  induction p with
  | refl t => exact .vid (t.map f)
  | symm _ ih => exact ih.vinv
  | trans _ _ ih ih' => exact ih.vert ih'
  | tens _ _ ih ih' => exact ih.tens ih'
  | assoc t u v => exact assoc_sq (t.map f) (u.map f) (v.map f)
  | braid t u => exact braid_sq (t.map f) (u.map f)
  | unitLeft t => exact unitLeft_sq (t.map f)
  | unitRight t => exact unitRight_sq (t.map f)
  | packZero t => exact packZero_sq (fun i => (t i).map f)
  | packSucc t => exact packSucc_sq (fun i => (t i).map f)

end Form

namespace SMC.Obj
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

theorem tensorEquiv_sq (e : ι ≃ κ) {X X' : κ → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorEquiv e X).hom (tensorEquiv e X').hom
      (Hom.tensor (fun i : ι => f (e i)))
      (Hom.tensor f) :=
  (Form.tensorEquiv ι κ e).sq f

theorem tensorEmpty_sq [IsEmpty ι] {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorEmpty X).hom (tensorEmpty X').hom
      (Hom.tensor f)
      C.unit.id :=
  (Form.tensorEmpty ι).sq f

theorem tensorOne_sq [Unique ι] {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorOne X).hom (tensorOne X').hom
      (Hom.tensor f)
      (f default) :=
  (Form.tensorOne ι).sq f

theorem tensorUnit_sq (C : SMC) [C.Tensor] (ι : Type*) [Finite ι] :
    Sq (tensorUnit C ι).hom (tensorUnit C ι).hom
      (Hom.tensor (fun _ : ι => C.unit.id))
      C.unit.id :=
  (Form.tensorUnit ι).sq (X := Empty.elim) (Y := Empty.elim) (fun i => i.elim)

theorem tensorSum_sq {X X' : ι ⊕ κ → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorSum X).hom (tensorSum X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : ι => f (.inl i)) ⊗ʰ Hom.tensor (fun j : κ => f (.inr j))) :=
  (Form.tensorSum ι κ).sq f

theorem tensorProd_sq {X X' : ι × κ → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorProd X).hom (tensorProd X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : ι => Hom.tensor (fun j : κ => f (i,j)))) :=
  (Form.tensorProd ι κ).sq f

theorem tensorSigma_sq {X X' : Sigma β → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorSigma X).hom (tensorSigma X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : ι => Hom.tensor (fun j : β i => f ⟨i,j⟩))) :=
  (Form.tensorSigma ι β).sq f

theorem tensorTens_sq {X Y X' Y' : ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) (g : ∀ i, Y i ⟶ˢ Y' i) :
    Sq (tensorTens X Y).hom (tensorTens X' Y').hom
      (Hom.tensor (fun i : ι => f i ⊗ʰ g i))
      (Hom.tensor f ⊗ʰ Hom.tensor g) :=
  let h : ∀ i, Sum.elim X Y i ⟶ˢ Sum.elim X' Y' i := fun
    | .inl i => f i
    | .inr i => g i
  (Form.tensorTens ι).sq h

theorem tensorOption_sq {X X' : Option ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorOption X).hom (tensorOption X').hom
      (Hom.tensor f)
      (f none ⊗ʰ Hom.tensor (fun i : ι => f (some i))) :=
  (Form.tensorOption ι).sq f

theorem tensorBool_sq {X X' : Bool → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorBool X).hom (tensorBool X').hom
      (Hom.tensor f)
      (f false ⊗ʰ f true) :=
  (Form.tensorBool).sq f

theorem tensorFinTwo_sq {X X' : Fin 2 → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorFinTwo X).hom (tensorFinTwo X').hom
      (Hom.tensor f)
      (f 0 ⊗ʰ f 1) :=
  (Form.tensorFinTwo).sq f

theorem tensorFinSucc_sq {X X' : Fin (n+1) → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorFinSucc X).hom (tensorFinSucc X').hom
      (Hom.tensor f)
      (f 0 ⊗ʰ Hom.tensor (fun i : Fin n => f i.succ)) :=
  (Form.tensorFinSucc n).sq f

theorem tensorSplit_sq (i₀ : ι) {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorSplit i₀ X).hom (tensorSplit i₀ X').hom
      (Hom.tensor f)
      (f i₀ ⊗ʰ Hom.tensor (fun i : {i // i ≠ i₀} => f i.val)) :=
  (Form.tensorSplit ι i₀).sq f

theorem tensorSubtype_sq (p : ι → Prop) {X X' : ι → C.Obj}
    (f : ∀ i, X i ⟶ˢ X' i) :
    Sq (tensorSubtype p X).hom (tensorSubtype p X').hom
      (Hom.tensor f)
      (Hom.tensor (fun i : {i // p i} => f i.val) ⊗ʰ Hom.tensor (fun i : {i // ¬p i} => f i.val)) :=
  (Form.tensorSubtype ι p).sq f

end SMC.Obj
end OAI.NumberTheory.BSD.Cat
