module
public import OAI.NumberTheory.BSD.Cat.NaryBasic
public import OAI.NumberTheory.BSD.Cat.SMC.Zip

/-!
# N-ary tensor compatibility of monoidal functors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun
open Obj BSD.Cat

variable {C D : Stage} [C.Tensor] [D.Tensor]
variable (F : AddFun C D) [F.Monoidal]
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

theorem smc_foldIso_hom (X : Fin n → C.Obj) :
    (F.toSMC.foldIso X).hom = (F.foldIso X).hom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun f => (F.obj (X 0)).id ⊗ₕ f ∘ₒ
      (F.tensIso _ (fold fun i => X i.succ)).hom) (ih fun i => X i.succ)

theorem smc_packIso_hom (X : Fin n → C.Obj) :
    (F.toSMC.packIso X).hom = (F.packIso X).hom :=
  congrArg (fun f => (packFoldIso fun i => F.obj (X i)).hom ∘ₒ f ∘ₒ
    F.map (packFoldIso X).symm.hom) (F.smc_foldIso_hom X)

theorem smc_tensorIso_hom (X : ι → C.Obj) :
    (F.toSMC.tensorIso X).hom = (F.tensorIso X).hom :=
  F.smc_packIso_hom _

theorem toSMC_foldIso (X : Fin n → C.Obj) :
    F.toSMC.foldIso X = (F.foldIso X).toSMC :=
  SMC.Obj.Iso.ext (F.smc_foldIso_hom X)

theorem toSMC_packIso (X : Fin n → C.Obj) :
    F.toSMC.packIso X = (F.packIso X).toSMC :=
  SMC.Obj.Iso.ext (F.smc_packIso_hom X)

theorem toSMC_tensorIso (X : ι → C.Obj) :
    F.toSMC.tensorIso X = (F.tensorIso X).toSMC :=
  SMC.Obj.Iso.ext (F.smc_tensorIso_hom X)

def Link.fold {F : AddFun C D} [F.Monoidal]
    {X : Fin n → C.Obj} {x : Fin n → D.Obj} (a : ∀ i, F.Link (X i) (x i)) :
    F.Link (Obj.fold X) (Obj.fold x) :=
  ⟨(F.foldIso X).trans (Iso.fold fun i => (a i).iso)⟩

section
variable {X Y : Fin n → C.Obj} {x y : Fin n → D.Obj}

theorem foldIso_sq (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (F.foldIso X).hom (F.foldIso Y).hom (F.map (Hom.fold f))
      (Hom.fold (fun i => F.map (f i))) := by
  rw [← smc_foldIso_hom, ← smc_foldIso_hom]
  exact ⟨(F.toSMC.foldIso_sq (X := X) (Y := Y) f).w⟩

theorem foldIso_nat (f : ∀ i, X i ⟶ₒ Y i) :
    (F.foldIso Y).hom ∘ₒ F.map (Hom.fold f) =
    Hom.fold (fun i => F.map (f i)) ∘ₒ (F.foldIso X).hom :=
  (F.foldIso_sq f).w

namespace Link
variable {F} {a : ∀ i, F.Link (X i) (x i)} {b : ∀ i, F.Link (Y i) (y i)}

theorem fold_iso_hom (a : ∀ i, F.Link (X i) (x i)) :
    (Link.fold a).iso.hom = Hom.fold (fun i => (a i).iso.hom) ∘ₒ (F.foldIso X).hom :=
  rfl

theorem zipFold_eq (a : ∀ i, F.Link (X i) (x i)) :
    F.toSMC.zipFold (X := X) (x := x) (fun i => (a i).iso.hom) = (Link.fold a).iso.hom := by
  rw [fold_iso_hom, ← smc_foldIso_hom]
  rfl

@[xfer] theorem relHom.fold
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, x i ⟶ₒ y i}
    (h : ∀ i, (a i).relHom (b i) (f i) (g i)) :
    (Link.fold a).relHom (Link.fold b) (Hom.fold f) (Hom.fold g) :=
  (relHom_iff_sq ..).mpr ((F.foldIso_sq f).vert (Sq.fold fun i => (h i).sq))

@[xfer] theorem relIso.fold
    {f : ∀ i, X i ≅ₒ Y i} {g : ∀ i, x i ≅ₒ y i}
    (h : ∀ i, (a i).relIso (b i) (f i) (g i)) :
    (Link.fold a).relIso (Link.fold b) (Iso.fold f) (Iso.fold g) := by
  rw [relIso, Iso.fold_hom, Iso.fold_hom]
  exact relHom.fold h

variable (a b)

@[simp] theorem map_fold (f : ∀ i, X i ⟶ₒ Y i) :
    (Link.fold a).map (Link.fold b) (Hom.fold f) =
    Hom.fold (fun i => (a i).map (b i) (f i)) :=
  relHom.fold (a := a) (b := b) (fun _ => rfl)

end Link
end

section
variable {X Y : Fin n → C.Obj} {x y : Fin n → D.Obj}

theorem packIso_sq (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (F.packIso X).hom (F.packIso Y).hom (F.map (Hom.pack f))
      (Hom.pack (fun i => F.map (f i))) := by
  rw [← smc_packIso_hom, ← smc_packIso_hom]
  exact ⟨(F.toSMC.packIso_sq (X := X) (Y := Y) f).w⟩

theorem packIso_nat (f : ∀ i, X i ⟶ₒ Y i) :
    (F.packIso Y).hom ∘ₒ F.map (Hom.pack f) =
    Hom.pack (fun i => F.map (f i)) ∘ₒ (F.packIso X).hom :=
  (F.packIso_sq f).w

namespace Link
variable {F} {a : ∀ i, F.Link (X i) (x i)} {b : ∀ i, F.Link (Y i) (y i)}

theorem pack_iso_hom (a : ∀ i, F.Link (X i) (x i)) :
    (Link.pack a).iso.hom = Hom.pack (fun i => (a i).iso.hom) ∘ₒ (F.packIso X).hom :=
  rfl

theorem zipPack_eq (a : ∀ i, F.Link (X i) (x i)) :
    F.toSMC.zipPack (X := X) (x := x) (fun i => (a i).iso.hom) = (Link.pack a).iso.hom := by
  rw [pack_iso_hom, ← smc_packIso_hom]
  rfl

@[xfer] theorem relHom.pack
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, x i ⟶ₒ y i}
    (h : ∀ i, (a i).relHom (b i) (f i) (g i)) :
    (Link.pack a).relHom (Link.pack b) (Hom.pack f) (Hom.pack g) :=
  (relHom_iff_sq ..).mpr ((F.packIso_sq f).vert (Sq.pack fun i => (h i).sq))

@[xfer] theorem relIso.pack
    {f : ∀ i, X i ≅ₒ Y i} {g : ∀ i, x i ≅ₒ y i}
    (h : ∀ i, (a i).relIso (b i) (f i) (g i)) :
    (Link.pack a).relIso (Link.pack b) (Iso.pack f) (Iso.pack g) := by
  rw [relIso, Iso.pack_hom, Iso.pack_hom]
  exact relHom.pack h

variable (a b)

@[simp] theorem map_pack (f : ∀ i, X i ⟶ₒ Y i) :
    (Link.pack a).map (Link.pack b) (Hom.pack f) =
    Hom.pack (fun i => (a i).map (b i) (f i)) :=
  relHom.pack (a := a) (b := b) (fun _ => rfl)

end Link
end

section
variable {X Y : ι → C.Obj} {x y : ι → D.Obj}

theorem tensorIso_sq (f : ∀ i, X i ⟶ₒ Y i) :
    Sq (F.tensorIso X).hom (F.tensorIso Y).hom (F.map (Hom.tensor f))
      (Hom.tensor (fun i => F.map (f i))) := by
  rw [← smc_tensorIso_hom, ← smc_tensorIso_hom]
  exact ⟨(F.toSMC.tensorIso_sq (X := X) (Y := Y) f).w⟩

theorem tensorIso_nat (f : ∀ i, X i ⟶ₒ Y i) :
    (F.tensorIso Y).hom ∘ₒ F.map (Hom.tensor f) =
    Hom.tensor (fun i => F.map (f i)) ∘ₒ (F.tensorIso X).hom :=
  (F.tensorIso_sq f).w

namespace Link
variable {F} {a : ∀ i, F.Link (X i) (x i)} {b : ∀ i, F.Link (Y i) (y i)}

theorem tensor_iso_hom (a : ∀ i, F.Link (X i) (x i)) :
    (Link.tensor a).iso.hom = Hom.tensor (fun i => (a i).iso.hom) ∘ₒ (F.tensorIso X).hom :=
  rfl

theorem zipTensor_eq (a : ∀ i, F.Link (X i) (x i)) :
    F.toSMC.zipTensor (X := X) (x := x) (fun i => (a i).iso.hom) = (Link.tensor a).iso.hom := by
  rw [tensor_iso_hom, ← smc_tensorIso_hom]
  rfl

@[xfer] theorem relHom.tensor
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, x i ⟶ₒ y i}
    (h : ∀ i, (a i).relHom (b i) (f i) (g i)) :
    (Link.tensor a).relHom (Link.tensor b) (Hom.tensor f) (Hom.tensor g) :=
  (relHom_iff_sq ..).mpr ((F.tensorIso_sq f).vert (Sq.tensor fun i => (h i).sq))

@[xfer] theorem relIso.tensor
    {f : ∀ i, X i ≅ₒ Y i} {g : ∀ i, x i ≅ₒ y i}
    (h : ∀ i, (a i).relIso (b i) (f i) (g i)) :
    (Link.tensor a).relIso (Link.tensor b) (Iso.tensor f) (Iso.tensor g) := by
  rw [relIso, Iso.tensor_hom, Iso.tensor_hom]
  exact relHom.tensor h

variable (a b)

@[simp] theorem map_tensor (f : ∀ i, X i ⟶ₒ Y i) :
    (Link.tensor a).map (Link.tensor b) (Hom.tensor f) =
    Hom.tensor (fun i => (a i).map (b i) (f i)) :=
  relHom.tensor (a := a) (b := b) (fun _ => rfl)

end Link
end

namespace Link
variable {F}

attribute [xfer] fold pack tensor

omit [C.Tensor] [D.Tensor] [F.Monoidal] in
theorem relIso_of_smc {X Y : C.Obj} {x y : D.Obj} {a : F.Link X x} {b : F.Link Y y}
    {d : X ≅ₒ Y} {e : x ≅ₒ y}
    (h : F.toSMC.RelHom (X := X) (Y := Y) (x := x) (y := y) a.iso.hom b.iso.hom d.hom e.hom) :
    a.relIso b d e :=
  (relHom_iff_sq ..).mpr ⟨h.w⟩

@[xfer] theorem rel_packFoldIso {X : Fin n → C.Obj} {x : Fin n → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    (fold a).relIso (pack a) (packFoldIso X) (packFoldIso x) := by
  apply relIso_of_smc
  rw [← zipFold_eq, ← zipPack_eq]
  exact F.toSMC.rel_packFoldIso _

@[xfer] theorem rel_packZero {X : Fin 0 → C.Obj} {x : Fin 0 → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    (pack a).relIso F.unitLink (packZero X) (packZero x) := by
  apply relIso_of_smc
  rw [← zipPack_eq]
  exact F.toSMC.rel_packZero _

theorem zip_eq {X Y : C.Obj} {x y : D.Obj} (a : F.Link X x) (b : F.Link Y y) :
    F.toSMC.zip (X := X) (Y := Y) (x := x) (y := y) a.iso.hom b.iso.hom =
      (a.tens b).iso.hom :=
  rfl

@[xfer] theorem rel_packSucc {X : Fin (n+1) → C.Obj} {x : Fin (n+1) → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    (pack a).relIso ((a 0).tens (pack fun i => a i.succ)) (packSucc X) (packSucc x) := by
  apply relIso_of_smc
  rw [← zipPack_eq, ← zip_eq, ← zipPack_eq]
  exact F.toSMC.rel_packSucc _

section
variable {α : Type*} {t u : Form α} {X : α → C.Obj} {x : α → D.Obj}

def realize (a : ∀ i, F.Link (X i) (x i)) (t : Form α) :
    F.Link (Obj.realize X t) (Obj.realize x t) :=
  Form.rec (motive := fun t => F.Link (Obj.realize X t) (Obj.realize x t))
    a F.unitLink
    (fun _ _ => Link.tens)
    (fun _ => Link.pack)
    t

theorem zipEval_eq (a : ∀ i, F.Link (X i) (x i)) (t : Form α) :
    F.toSMC.zipEval (X := X) (x := x) (fun i => (a i).iso.hom) t =
      (realize a t).iso.hom := by
  induction t with
  | var | unit => rfl
  | tens t u ht hu =>
    exact (congrArg₂ F.toSMC.zip ht hu).trans (zip_eq (realize a t) (realize a u))
  | pack t h =>
    exact (congrArg F.toSMC.zipPack (funext h)).trans (zipPack_eq (fun i => realize a (t i)))

@[xfer] theorem rel_realizePath (p : Form.Path t u) (a : ∀ i, F.Link (X i) (x i)) :
    (realize a t).relIso (realize a u) (realizePath X p) (realizePath x p) := by
  apply relIso_of_smc
  rw [← zipEval_eq, ← zipEval_eq]
  exact F.toSMC.rel_path p _

@[xfer] theorem rel_rewire (t u : Form α) (h : t.bag = u.bag)
    (a : ∀ i, F.Link (X i) (x i)) :
    (realize a t).relIso (realize a u) (rewire X t u h) (rewire x t u h) :=
  rel_realizePath (Form.path t u h) a

@[xfer] theorem relHom.realize {Y : α → C.Obj} {y : α → D.Obj}
    {a : ∀ i, F.Link (X i) (x i)} {b : ∀ i, F.Link (Y i) (y i)}
    {f : ∀ i, X i ⟶ₒ Y i} {g : ∀ i, x i ⟶ₒ y i}
    (h : ∀ i, (a i).relHom (b i) (f i) (g i)) (t : Form α) :
    (Link.realize a t).relHom (Link.realize b t) (Hom.realize f t) (Hom.realize g t) := by
  induction t with
  | var i => exact h i
  | unit =>
    apply (relHom_iff_sq ..).mpr
    change Sq _ _ (F.map C.unit.id) D.unit.id
    rw [F.map_id]
    exact .hid _
  | tens _ _ ih ih' => exact ih.tens ih'
  | pack _ ih => exact relHom.pack ih

end

attribute [xfer] realize

@[xfer] theorem rel_tensorEquiv (e : ι ≃ κ) {X : κ → C.Obj}
    {x : κ → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor (fun i : ι => a (e i)))
      (Link.tensor a)
      (tensorEquiv e X) (tensorEquiv e x) :=
  rel_realizePath (Form.tensorEquiv ι κ e) a

@[xfer] theorem rel_tensorEmpty [IsEmpty ι] {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      F.unitLink
      (tensorEmpty X) (tensorEmpty x) :=
  rel_realizePath (Form.tensorEmpty ι) a

@[xfer] theorem rel_tensorOne [Unique ι] {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (a default)
      (tensorOne X) (tensorOne x) :=
  rel_realizePath (Form.tensorOne ι) a

@[xfer] theorem rel_tensorUnit (F : AddFun C D) [F.Monoidal] (ι : Type*) [Finite ι] :
    relIso
      (Link.tensor (fun _ : ι => F.unitLink))
      F.unitLink
      (tensorUnit C ι) (tensorUnit D ι) :=
  let h : ∀ i : Empty, F.Link (Empty.elim i) (Empty.elim i) := fun i => i.elim
  rel_realizePath (Form.tensorUnit ι) h

@[xfer] theorem rel_tensorSum {X : ι ⊕ κ → C.Obj}
    {x : ι ⊕ κ → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (Link.tensor (fun i : ι => a (.inl i))) (Link.tensor (fun j : κ => a (.inr j))))
      (tensorSum X) (tensorSum x) :=
  rel_realizePath (Form.tensorSum ι κ) a

@[xfer] theorem rel_tensorProd {X : ι × κ → C.Obj}
    {x : ι × κ → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tensor (fun i : ι => Link.tensor (fun j : κ => a (i,j))))
      (tensorProd X) (tensorProd x) :=
  rel_realizePath (Form.tensorProd ι κ) a

@[xfer] theorem rel_tensorSigma {X : Sigma β → C.Obj}
    {x : Sigma β → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tensor (fun i : ι => Link.tensor (fun j : β i => a ⟨i,j⟩)))
      (tensorSigma X) (tensorSigma x) :=
  rel_realizePath (Form.tensorSigma ι β) a

@[xfer] theorem rel_tensorTens {X Y : ι → C.Obj}
    {x y : ι → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) (b : ∀ i, F.Link (Y i) (y i)) :
    relIso
      (Link.tensor (fun i : ι => Link.tens (a i) (b i)))
      (Link.tens (Link.tensor a) (Link.tensor b))
      (tensorTens X Y) (tensorTens x y) :=
  let h : ∀ i, F.Link (Sum.elim X Y i) (Sum.elim x y i) := fun
    | .inl i => a i
    | .inr i => b i
  rel_realizePath (Form.tensorTens ι) h

@[xfer] theorem rel_tensorOption {X : Option ι → C.Obj}
    {x : Option ι → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (a none) (Link.tensor (fun i : ι => a (some i))))
      (tensorOption X) (tensorOption x) :=
  rel_realizePath (Form.tensorOption ι) a

@[xfer] theorem rel_tensorBool {X : Bool → C.Obj}
    {x : Bool → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (a false) (a true))
      (tensorBool X) (tensorBool x) :=
  rel_realizePath (Form.tensorBool) a

@[xfer] theorem rel_tensorFinTwo {X : Fin 2 → C.Obj}
    {x : Fin 2 → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (a 0) (a 1))
      (tensorFinTwo X) (tensorFinTwo x) :=
  rel_realizePath (Form.tensorFinTwo) a

@[xfer] theorem rel_tensorFinSucc {X : Fin (n+1) → C.Obj}
    {x : Fin (n+1) → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (a 0) (Link.tensor (fun i : Fin n => a i.succ)))
      (tensorFinSucc X) (tensorFinSucc x) :=
  rel_realizePath (Form.tensorFinSucc n) a

@[xfer] theorem rel_tensorSplit (i₀ : ι) {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (a i₀) (Link.tensor (fun i : {i // i ≠ i₀} => a i.val)))
      (tensorSplit i₀ X) (tensorSplit i₀ x) :=
  rel_realizePath (Form.tensorSplit ι i₀) a

@[xfer] theorem rel_tensorSubtype (p : ι → Prop) {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.Link (X i) (x i)) :
    relIso
      (Link.tensor a)
      (Link.tens (Link.tensor (fun i : {i // p i} => a i.val)) (Link.tensor (fun i : {i // ¬p i} => a i.val)))
      (tensorSubtype p X) (tensorSubtype p x) :=
  rel_realizePath (Form.tensorSubtype ι p) a

variable {X : ι → C.Obj} {x : ι → D.Obj} {Y : κ → C.Obj} {y : κ → D.Obj}
variable {a : ∀ i, F.Link (X i) (x i)} {b : ∀ i, F.Link (Y i) (y i)}

@[xfer] theorem relHom.tensorEquiv (e : ι ≃ κ)
    {f : ∀ i, X i ⟶ₒ Y (e i)} {g : ∀ i, x i ⟶ₒ y (e i)}
    (h : ∀ i, (a i).relHom (b (e i)) (f i) (g i)) :
    (Link.tensor a).relHom (Link.tensor b) (Hom.tensorEquiv e f) (Hom.tensorEquiv e g) := by
  apply (relHom_iff_sq ..).mpr
  rw [Hom.tensorEquiv, Hom.tensorEquiv, F.map_comp]
  exact (relHom.tensor h).sq.horiz (relHom.sq (rel_tensorEquiv e b))

@[xfer] theorem relIso.tensorEquiv (e : ι ≃ κ)
    {f : ∀ i, X i ≅ₒ Y (e i)} {g : ∀ i, x i ≅ₒ y (e i)}
    (h : ∀ i, (a i).relIso (b (e i)) (f i) (g i)) :
    (Link.tensor a).relIso (Link.tensor b) (Iso.tensorEquiv e f) (Iso.tensorEquiv e g) := by
  rw [relIso, Iso.tensorEquiv_hom, Iso.tensorEquiv_hom]
  exact relHom.tensorEquiv e h

end Link
end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open BSD.Cat
open scoped SMC
variable {C : Stage}

/-- For path induction in Stage. -/
theorem Iso.ofSMC_symm {X Y : C.Obj} (e : X.sObj ≅ˢ Y.sObj) :
    Iso.ofSMC e.symm = (Iso.ofSMC e).symm := by
  ext y
  apply (Iso.ofSMC e).injective
  rw [Iso.apply_symm_apply]
  exact DFunLike.congr_fun
    (show (Iso.ofSMC e).hom ∘ₒ (Iso.ofSMC e.symm).hom = Y.id from e.hom_inv) y

theorem realizePath_symm [C.Tensor] {α : Type*} {t u : Form α} (X : α → C.Obj)
    (p : Form.Path t u) :
    realizePath X p.symm = (realizePath X p).symm :=
  Iso.ofSMC_symm _

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
