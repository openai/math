module

public import OAI.NumberTheory.BSD.Cat.Ultra.Monoidal
public import OAI.NumberTheory.BSD.Cat.Nary

/-!
# Transport respects wirings

Given links for the variables, we have links for any formal tensor
expression (Form). These links carry any formal structural isomorphism
(Path).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
open BSD.Cat Obj

variable {I : Type*} {C : I → Stage} {D : Stage}
  [∀ i, (C i).Tensor] [D.Tensor]
  {P : Transport C D} [P.Monoidal]

section
variable {α : Type*}
  {X : α → ∀ i, (C i).Obj} {x : α → D.Obj}
  (k : ∀ j, P.Link (X j) (x j))

/-- Link induced on a formal tensor expression. -/
def form (t : Form α) :
    P.Link (fun i => realize (fun j => X j i) t) (realize x t) :=
  Form.rec (motive := fun t =>
      P.Link (fun i => realize (fun j => X j i) t) (realize x t))
    k P.unitLink
    (fun _ _ => tens)
    (fun _ => pack)
    t

open scoped SMC in
private theorem symmBridge {B : Stage} {Y Z : B.Obj} (e : Y.sObj ≅ˢ Z.sObj) :
    Iso.ofSMC e.symm = (Iso.ofSMC e).symm := by
  rw [← Iso.toSMC_ofSMC e]
  rfl

@[xfer]
theorem rel_realizePath {t u : Form α} (p : t.Path u) :
    (form k t).relIso (form k u)
      (fun i => realizePath (fun j => X j i) p)
      (realizePath x p) := by
  induction p with
  | refl t => exact (form k t).rel_refl
  | symm p ih =>
    change relIso _ _ (fun i => .ofSMC (p.eval _).symm) (.ofSMC (p.eval _).symm)
    simp only [symmBridge]
    exact ih.symm
  | trans _ _ h g => exact h.trans g
  | tens _ _ h g => exact h.tens g
  | assoc t u v => exact rel_assoc (form k t) (form k u) (form k v)
  | braid t u => exact rel_braid (form k t) (form k u)
  | unitLeft t => exact rel_unitLeft (form k t)
  | unitRight t => exact rel_unitRight (form k t)
  | packZero t => exact (rel_packFoldIso (fun j => form k (t j))).symm
  | packSucc t =>
    exact (rel_packFoldIso (fun j => form k (t j))).symm.trans
      ((rel_refl (form k (t 0))).tens (rel_packFoldIso (fun j => form k (t j.succ))))

@[xfer]
theorem rel_rewire (t u : Form α) (h : t.bag = u.bag) :
    (form k t).relIso (form k u)
      (fun i => rewire (fun j => X j i) t u h)
      (rewire x t u h) :=
  rel_realizePath k (Form.path t u h)

end

variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

@[xfer]
theorem rel_tensorEquiv (e : ι ≃ κ)
    {X : κ → ∀ i, (C i).Obj} {x : κ → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor fun j => k (e j)).relIso (tensor k)
      (fun i => tensorEquiv e (fun j => X j i)) (tensorEquiv e x) :=
  rel_realizePath k (Form.tensorEquiv ι κ e)

@[xfer]
theorem rel_tensorEmpty [IsEmpty ι]
    {X : ι → ∀ i, (C i).Obj} {x : ι → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso P.unitLink
      (fun i => tensorEmpty (fun j => X j i)) (tensorEmpty x) :=
  rel_realizePath k (Form.tensorEmpty ι)

@[xfer]
theorem rel_tensorOne [Unique ι]
    {X : ι → ∀ i, (C i).Obj} {x : ι → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (k default)
      (fun i => tensorOne (fun j => X j i)) (tensorOne x) :=
  rel_realizePath k (Form.tensorOne ι)

@[xfer]
theorem rel_tensorSum
    {X : ι ⊕ κ → ∀ i, (C i).Obj} {x : ι ⊕ κ → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tens (tensor fun j => k (.inl j)) (tensor fun j => k (.inr j)))
      (fun i => tensorSum (fun j => X j i)) (tensorSum x) :=
  rel_realizePath k (Form.tensorSum ι κ)

@[xfer]
theorem rel_tensorProd
    {X : ι × κ → ∀ i, (C i).Obj} {x : ι × κ → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tensor fun j => tensor fun l => k (j, l))
      (fun i => tensorProd (fun j => X j i)) (tensorProd x) :=
  rel_realizePath k (Form.tensorProd ι κ)

@[xfer]
theorem rel_tensorSigma
    {X : Sigma β → ∀ i, (C i).Obj} {x : Sigma β → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tensor fun j => tensor fun l => k ⟨j, l⟩)
      (fun i => tensorSigma (fun j => X j i)) (tensorSigma x) :=
  rel_realizePath k (Form.tensorSigma ι β)

@[xfer]
theorem rel_tensorOption
    {X : Option ι → ∀ i, (C i).Obj} {x : Option ι → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tens (k none) (tensor fun j => k (some j)))
      (fun i => tensorOption (fun j => X j i)) (tensorOption x) :=
  rel_realizePath k (Form.tensorOption ι)

@[xfer]
theorem rel_tensorBool
    {X : Bool → ∀ i, (C i).Obj} {x : Bool → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tens (k false) (k true))
      (fun i => tensorBool (fun j => X j i)) (tensorBool x) :=
  rel_realizePath k Form.tensorBool

@[xfer]
theorem rel_tensorFinTwo
    {X : Fin 2 → ∀ i, (C i).Obj} {x : Fin 2 → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tens (k 0) (k 1))
      (fun i => tensorFinTwo (fun j => X j i)) (tensorFinTwo x) :=
  rel_realizePath k Form.tensorFinTwo

@[xfer]
theorem rel_tensorFinSucc
    {X : Fin (n + 1) → ∀ i, (C i).Obj} {x : Fin (n + 1) → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tens (k 0) (tensor fun j => k (Fin.succ j)))
      (fun i => tensorFinSucc (fun j => X j i)) (tensorFinSucc x) :=
  rel_realizePath k (Form.tensorFinSucc n)

@[xfer]
theorem rel_tensorSplit (j : ι)
    {X : ι → ∀ i, (C i).Obj} {x : ι → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso (tens (k j) (tensor fun a : {a // a ≠ j} => k a.val))
      (fun i => tensorSplit j (fun j => X j i)) (tensorSplit j x) :=
  rel_realizePath k (Form.tensorSplit ι j)

@[xfer]
theorem rel_tensorSubtype (p : ι → Prop)
    {X : ι → ∀ i, (C i).Obj} {x : ι → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (tensor k).relIso
      (tens (tensor fun a : {a // p a} => k a.val) (tensor fun a : {a // ¬p a} => k a.val))
      (fun i => tensorSubtype p (fun j => X j i)) (tensorSubtype p x) :=
  rel_realizePath k (Form.tensorSubtype ι p)

variable (P ι) in
@[xfer]
theorem rel_tensorUnit :
    (tensor fun _ : ι => P.unitLink).relIso P.unitLink
      (fun i => tensorUnit (C i) ι) (tensorUnit D ι) :=
  rel_realizePath (P := P) (X := fun j _ => Empty.elim j) (x := Empty.elim)
    (fun j => j.elim) (Form.tensorUnit ι)

@[xfer]
theorem rel_packZero
    {X : Fin 0 → ∀ i, (C i).Obj} {x : Fin 0 → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (pack k).relIso P.unitLink
      (fun i => packZero (fun j => X j i)) (packZero x) :=
  (rel_packFoldIso k).symm

@[xfer]
theorem rel_packSucc
    {X : Fin (n + 1) → ∀ i, (C i).Obj} {x : Fin (n + 1) → D.Obj}
    (k : ∀ j, P.Link (X j) (x j)) :
    (pack k).relIso (tens (k 0) (pack fun j => k (Fin.succ j)))
      (fun i => packSucc (fun j => X j i)) (packSucc x) :=
  (rel_packFoldIso k).symm.trans
    ((k 0).rel_refl.tens (rel_packFoldIso (fun j => k j.succ)))

variable {X : ι → ∀ i, (C i).Obj} {x : ι → D.Obj}

@[xfer]
theorem rel_tensorTens
    {Y : ι → ∀ i, (C i).Obj} {y : ι → D.Obj}
    (k : ∀ j, P.Link (X j) (x j))
    (l : ∀ j, P.Link (Y j) (y j)) :
    (tensor fun j => tens (k j) (l j)).relIso (tens (tensor k) (tensor l))
      (fun i => tensorTens (fun j => X j i) (fun j => Y j i)) (tensorTens x y) := by
  let M j i := Sum.elim (fun a => X a i) (fun a => Y a i) j
  let m := Sum.elim x y
  let a : ∀ j, P.Link (M j) (m j) := Sum.rec k l
  have hk : k = fun j => a (.inl j) := rfl
  have hl : l = fun j => a (.inr j) := rfl
  rw [hk, hl]
  exact rel_realizePath a (Form.tensorTens ι)

variable {Y : κ → ∀ i, (C i).Obj} {y : κ → D.Obj}
  {k : ∀ j, P.Link (X j) (x j)} {l : ∀ j, P.Link (Y j) (y j)}

@[xfer]
theorem rel_tensorEquiv_hom (e : ι ≃ κ)
    {f : ∀ j i, X j i ⟶ₒ Y (e j) i} {g : ∀ j, x j ⟶ₒ y (e j)}
    (h : ∀ j, (k j).relHom (l (e j)) (f j) (g j)) :
    (tensor k).relHom (tensor l)
      (fun i => Hom.tensorEquiv e (fun j => f j i)) (Hom.tensorEquiv e g) :=
  (rel_tensorEquiv e l).hom.comp (rel_tensor h)

@[xfer]
theorem rel_tensorEquiv_iso (e : ι ≃ κ)
    {f : ∀ j i, X j i ≅ₒ Y (e j) i} {g : ∀ j, x j ≅ₒ y (e j)}
    (h : ∀ j, (k j).relIso (l (e j)) (f j) (g j)) :
    (tensor k).relIso (tensor l)
      (fun i => Iso.tensorEquiv e (fun j => f j i)) (Iso.tensorEquiv e g) :=
  (rel_tensor_iso h).trans (rel_tensorEquiv e l)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Link
