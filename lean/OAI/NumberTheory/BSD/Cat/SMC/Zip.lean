module
public import OAI.NumberTheory.BSD.Cat.SMC.Naturality

/-!
# Tensor coherence of monoidal functors

`zip` combines comparison arrows; `RelHom` says arrows are compatible via comparisons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Cat.SMC.Fun
open Obj

variable {C : SMC} {D : SMC} (F : Fun C D)
variable {X Y Z X' Y' : C.Obj} {x y z x' y' : D.Obj}

abbrev RelHom (l : F.obj X ⟶ˢ x) (r : F.obj Y ⟶ˢ y) (f : X ⟶ˢ Y) (g : x ⟶ˢ y) :=
  Sq l r (F.map f) g

abbrev RelIso (l : F.obj X ⟶ˢ x) (r : F.obj Y ⟶ˢ y) (f : X ≅ˢ Y) (g : x ≅ˢ y) :=
  F.RelHom l r f.hom g.hom

theorem rel_id (l : F.obj X ⟶ˢ x) : F.RelHom l l X.id x.id :=
  ⟨by rw [F.map_id, Hom.id_comp, Hom.comp_id]⟩

section
variable {F} {l : F.obj X ⟶ˢ x} {m : F.obj Y ⟶ˢ y} {r : F.obj Z ⟶ˢ z}

theorem RelHom.comp {f : X ⟶ˢ Y} {f' : Y ⟶ˢ Z} {g : x ⟶ˢ y} {g' : y ⟶ˢ z}
    (h' : F.RelHom m r f' g') (h : F.RelHom l m f g) :
    F.RelHom l r (f' ∘ˢ f) (g' ∘ˢ g) := by
  unfold RelHom
  rw [F.map_comp]
  exact h.horiz h'

theorem RelIso.symm {f : X ≅ˢ Y} {g : x ≅ˢ y} (h : F.RelIso l m f g) :
    F.RelIso m l f.symm g.symm :=
  Sq.hinv (t := F.mapIso f) (b := g) h

theorem RelIso.trans {f : X ≅ˢ Y} {f' : Y ≅ˢ Z} {g : x ≅ˢ y} {g' : y ≅ˢ z}
    (h : F.RelIso l m f g) (h' : F.RelIso m r f' g') :
    F.RelIso l r (f.trans f') (g.trans g') :=
  RelHom.comp h' h

end

variable [C.Tensor] [D.Tensor] [F.Monoidal]

def zip (a : F.obj X ⟶ˢ x) (b : F.obj Y ⟶ˢ y) :
    F.obj (X ⊗ˢ Y) ⟶ˢ x ⊗ˢ y :=
  a ⊗ʰ b ∘ˢ (F.tensIso X Y).hom

def zipUnit : F.obj C.unit ⟶ˢ D.unit := F.unitIso.hom

@[simp] theorem zip_id (X Y : C.Obj) :
    F.zip (F.obj X).id (F.obj Y).id = (F.tensIso X Y).hom := by simp [zip]

theorem RelHom.tens {F : Fun C D} [F.Monoidal]
    {a : F.obj X ⟶ˢ x} {b : F.obj Y ⟶ˢ y} {a' : F.obj X' ⟶ˢ x'} {b' : F.obj Y' ⟶ˢ y'}
    {f : X ⟶ˢ X'} {g : Y ⟶ˢ Y'} {f' : x ⟶ˢ x'} {g' : y ⟶ˢ y'}
    (h : F.RelHom a a' f f') (k : F.RelHom b b' g g') :
    F.RelHom (F.zip a b) (F.zip a' b') (f ⊗ʰ g) (f' ⊗ʰ g') :=
  (F.tensIso_sq f g).vert (Sq.tens h k)

theorem RelIso.tens {F : Fun C D} [F.Monoidal]
    {a : F.obj X ⟶ˢ x} {b : F.obj Y ⟶ˢ y} {a' : F.obj X' ⟶ˢ x'} {b' : F.obj Y' ⟶ˢ y'}
    {f : X ≅ˢ X'} {g : Y ≅ˢ Y'} {f' : x ≅ˢ x'} {g' : y ≅ˢ y'}
    (h : F.RelIso a a' f f') (k : F.RelIso b b' g g') :
    F.RelIso (F.zip a b) (F.zip a' b') (f.tens g) (f'.tens g') :=
  RelHom.tens h k

section
variable (a : F.obj X ⟶ˢ x) (b : F.obj Y ⟶ˢ y) (c : F.obj Z ⟶ˢ z)

theorem rel_assoc :
    F.RelIso (F.zip (F.zip a b) c) (F.zip a (F.zip b c)) (assoc X Y Z) (assoc x y z) := by
  simpa only [RelIso, RelHom, zip, Hom.tens_comp_tens_assoc, Hom.comp_id] using
    (F.tensIso_assoc X Y Z).vert (assoc_sq a b c).flip

theorem rel_braid :
    F.RelIso (F.zip a b) (F.zip b a) (braid X Y) (braid x y) :=
  (F.tensIso_braid X Y).vert (braid_sq a b).flip

theorem rel_unitLeft :
    F.RelIso (F.zip F.zipUnit a) a X.unitLeft x.unitLeft := by
  simpa only [RelIso, RelHom, zip, zipUnit,
    Hom.tens_comp_tens_assoc, Hom.id_comp, Hom.comp_id] using
    (F.tensIso_unitLeft X).vert (unitLeft_sq a).flip

theorem rel_unitRight :
    F.RelIso (F.zip a F.zipUnit) a X.unitRight x.unitRight := by
  simpa only [RelIso, RelHom, zip, zipUnit,
    Hom.tens_comp_tens_assoc, Hom.id_comp, Hom.comp_id] using
    (F.tensIso_unitRight X).vert (unitRight_sq a).flip
end

variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}


def zipFold {X : Fin n → C.Obj} {x : Fin n → D.Obj} (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.obj (fold X) ⟶ˢ fold x :=
  Hom.fold a ∘ˢ (F.foldIso X).hom

@[simp] theorem zipFold_id (X : Fin n → C.Obj) :
    F.zipFold (fun i => (F.obj (X i)).id) = (F.foldIso X).hom := by simp [zipFold]

def zipPack {X : Fin n → C.Obj} {x : Fin n → D.Obj} (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.obj (pack X) ⟶ˢ pack x :=
  Hom.pack a ∘ˢ (F.packIso X).hom

@[simp] theorem zipPack_id (X : Fin n → C.Obj) :
    F.zipPack (fun i => (F.obj (X i)).id) = (F.packIso X).hom := by simp [zipPack]

def zipTensor {X : ι → C.Obj} {x : ι → D.Obj} (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.obj (tensor X) ⟶ˢ tensor x :=
  Hom.tensor a ∘ˢ (F.tensorIso X).hom

@[simp] theorem zipTensor_id (X : ι → C.Obj) :
    F.zipTensor (fun i => (F.obj (X i)).id) = (F.tensorIso X).hom := by simp [zipTensor]

theorem zipFold_zero {X : Fin 0 → C.Obj} {x : Fin 0 → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) : F.zipFold a = F.zipUnit := by
  unfold zipFold
  rw [Hom.fold_zero]
  exact Hom.id_comp F.zipUnit

theorem zipFold_succ {X : Fin (n+1) → C.Obj} {x : Fin (n+1) → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.zipFold a = F.zip (a 0) (F.zipFold (fun i => a i.succ)) := by
  unfold zipFold
  rw [Hom.fold_succ, foldIso]
  exact (Hom.tens_comp_tens_assoc (a 0) (Hom.fold fun i => a i.succ)
    (F.obj (X 0)).id _ _).trans (by rw [Hom.comp_id]; rfl)

theorem rel_packFoldIso {X : Fin n → C.Obj} {x : Fin n → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso (F.zipFold a) (F.zipPack a) (packFoldIso X) (packFoldIso x) := by
  have h : (F.mapIso (packFoldIso X).symm).hom ∘ˢ F.map (packFoldIso X).hom =
      (F.obj (fold X)).id :=
    (F.mapIso (packFoldIso X)).inv_hom
  constructor
  simp [zipPack, zipFold, packIso, Hom.pack, h]

theorem rel_packZero {X : Fin 0 → C.Obj} {x : Fin 0 → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso (F.zipPack a) F.zipUnit (packZero X) (packZero x) := by
  have h := (F.rel_packFoldIso a).symm
  rw [zipFold_zero] at h
  exact h

theorem rel_packSucc {X : Fin (n+1) → C.Obj} {x : Fin (n+1) → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso (F.zipPack a) (F.zip (a 0) (F.zipPack (fun i => a i.succ)))
      (packSucc X) (packSucc x) := by
  have h := (F.rel_packFoldIso a).symm
  rw [zipFold_succ] at h
  exact h.trans (RelIso.tens (f := .refl _) (f' := .refl _) (F.rel_id (a 0))
    (F.rel_packFoldIso _))

section
variable {F} {X Y : Fin n → C.Obj} {x y : Fin n → D.Obj}
  {a : ∀ i, F.obj (X i) ⟶ˢ x i} {b : ∀ i, F.obj (Y i) ⟶ˢ y i}

theorem RelHom.fold {f : ∀ i, X i ⟶ˢ Y i} {g : ∀ i, x i ⟶ˢ y i}
    (h : ∀ i, F.RelHom (a i) (b i) (f i) (g i)) :
    F.RelHom (F.zipFold a) (F.zipFold b) (Hom.fold f) (Hom.fold g) := by
  induction n with
  | zero =>
    rw [Hom.fold_zero, Hom.fold_zero, zipFold_zero, zipFold_zero]
    exact F.rel_id _
  | succ n ih =>
    rw [Hom.fold_succ, Hom.fold_succ, zipFold_succ, zipFold_succ]
    exact RelHom.tens (h 0) (ih (fun i => h i.succ))

theorem RelIso.fold {f : ∀ i, X i ≅ˢ Y i} {g : ∀ i, x i ≅ˢ y i}
    (h : ∀ i, F.RelIso (a i) (b i) (f i) (g i)) :
    F.RelIso (F.zipFold a) (F.zipFold b) (Iso.fold f) (Iso.fold g) :=
  RelHom.fold h

variable (F)
theorem foldIso_sq (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (F.foldIso X).hom (F.foldIso Y).hom (F.map (Hom.fold f))
      (Hom.fold (fun i => F.map (f i))) := by
  rw [← zipFold_id, ← zipFold_id]
  exact RelHom.fold (fun i => Sq.vid (F.map (f i)))
end

section
variable {F} {X Y : Fin n → C.Obj} {x y : Fin n → D.Obj}
  {a : ∀ i, F.obj (X i) ⟶ˢ x i} {b : ∀ i, F.obj (Y i) ⟶ˢ y i}

theorem RelHom.pack {f : ∀ i, X i ⟶ˢ Y i} {g : ∀ i, x i ⟶ˢ y i}
    (h : ∀ i, F.RelHom (a i) (b i) (f i) (g i)) :
    F.RelHom (F.zipPack a) (F.zipPack b) (Hom.pack f) (Hom.pack g) :=
  RelHom.comp (F.rel_packFoldIso b)
    (RelHom.comp (RelHom.fold h) (F.rel_packFoldIso a).symm)

theorem RelIso.pack {f : ∀ i, X i ≅ˢ Y i} {g : ∀ i, x i ≅ˢ y i}
    (h : ∀ i, F.RelIso (a i) (b i) (f i) (g i)) :
    F.RelIso (F.zipPack a) (F.zipPack b) (Iso.pack f) (Iso.pack g) :=
  RelHom.pack h

variable (F)
theorem packIso_sq (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (F.packIso X).hom (F.packIso Y).hom (F.map (Hom.pack f))
      (Hom.pack (fun i => F.map (f i))) := by
  rw [← zipPack_id, ← zipPack_id]
  exact RelHom.pack (fun i => Sq.vid (F.map (f i)))
end

section
variable {F} {X Y : ι → C.Obj} {x y : ι → D.Obj}
  {a : ∀ i, F.obj (X i) ⟶ˢ x i} {b : ∀ i, F.obj (Y i) ⟶ˢ y i}

theorem RelHom.tensor {f : ∀ i, X i ⟶ˢ Y i} {g : ∀ i, x i ⟶ˢ y i}
    (h : ∀ i, F.RelHom (a i) (b i) (f i) (g i)) :
    F.RelHom (F.zipTensor a) (F.zipTensor b) (Hom.tensor f) (Hom.tensor g) :=
  RelHom.pack (fun i => h (enumFin ι i))

theorem RelIso.tensor {f : ∀ i, X i ≅ˢ Y i} {g : ∀ i, x i ≅ˢ y i}
    (h : ∀ i, F.RelIso (a i) (b i) (f i) (g i)) :
    F.RelIso (F.zipTensor a) (F.zipTensor b) (Iso.tensor f) (Iso.tensor g) :=
  RelHom.tensor h

variable (F)
theorem tensorIso_sq (f : ∀ i, X i ⟶ˢ Y i) :
    Sq (F.tensorIso X).hom (F.tensorIso Y).hom (F.map (Hom.tensor f))
      (Hom.tensor (fun i => F.map (f i))) := by
  rw [← zipTensor_id, ← zipTensor_id]
  exact RelHom.tensor (fun i => Sq.vid (F.map (f i)))
end

section Eval
variable {α : Type*} {t u : Form α} {X : α → C.Obj} {x : α → D.Obj}

def zipEval (a : ∀ i, F.obj (X i) ⟶ˢ x i) (t : Form α) :
    F.obj (t.eval X) ⟶ˢ t.eval x :=
  Form.rec (motive := fun t => F.obj (t.eval X) ⟶ˢ t.eval x)
    a F.zipUnit
    (fun _ _ => F.zip)
    (fun _ => F.zipPack)
    t

theorem rel_path (p : Form.Path t u) (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso (F.zipEval a t) (F.zipEval a u) (p.eval X) (p.eval x) := by
  induction p with
  | refl t => exact F.rel_id (F.zipEval a t)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | tens _ _ ih ih' => exact ih.tens ih'
  | assoc t u v => exact F.rel_assoc (F.zipEval a t) (F.zipEval a u) (F.zipEval a v)
  | braid t u => exact F.rel_braid (F.zipEval a t) (F.zipEval a u)
  | unitLeft t => exact F.rel_unitLeft (F.zipEval a t)
  | unitRight t => exact F.rel_unitRight (F.zipEval a t)
  | packZero t => exact F.rel_packZero (fun i => F.zipEval a (t i))
  | packSucc t => exact F.rel_packSucc (fun i => F.zipEval a (t i))

def zipEvalIso (a : ∀ i, F.obj (X i) ≅ˢ x i) (t : Form α) :
    F.obj (t.eval X) ≅ˢ t.eval x :=
  Form.rec (motive := fun t => F.obj (t.eval X) ≅ˢ t.eval x)
    a F.unitIso
    (fun _ _ d e => (F.tensIso _ _).trans (d.tens e))
    (fun _ d => (F.packIso _).trans (Iso.pack d))
    t

theorem zipEvalIso_hom (a : ∀ i, F.obj (X i) ≅ˢ x i) (t : Form α) :
    (F.zipEvalIso a t).hom = F.zipEval (fun i => (a i).hom) t := by
  induction t with
  | var | unit => rfl
  | tens _ _ ht hu => exact congrArg₂ F.zip ht hu
  | pack _ ih => exact congrArg F.zipPack (funext ih)
end Eval

theorem rel_tensorEquiv (e : ι ≃ κ) {X : κ → C.Obj}
    {x : κ → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor (fun i : ι => a (e i)))
      (F.zipTensor a)
      (tensorEquiv e X) (tensorEquiv e x) :=
  F.rel_path (Form.tensorEquiv ι κ e) a

theorem rel_tensorEmpty [IsEmpty ι] {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      F.zipUnit
      (tensorEmpty X) (tensorEmpty x) :=
  F.rel_path (Form.tensorEmpty ι) a

theorem rel_tensorOne [Unique ι] {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (a default)
      (tensorOne X) (tensorOne x) :=
  F.rel_path (Form.tensorOne ι) a

theorem rel_tensorUnit (ι : Type*) [Finite ι] :
    F.RelIso
      (F.zipTensor (fun _ : ι => F.zipUnit))
      F.zipUnit
      (tensorUnit C ι) (tensorUnit D ι) :=
  let h : ∀ i : Empty, F.obj (Empty.elim i) ⟶ˢ Empty.elim i := fun i => i.elim
  F.rel_path (Form.tensorUnit ι) h

theorem rel_tensorSum {X : ι ⊕ κ → C.Obj}
    {x : ι ⊕ κ → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (F.zipTensor (fun i : ι => a (.inl i))) (F.zipTensor (fun j : κ => a (.inr j))))
      (tensorSum X) (tensorSum x) :=
  F.rel_path (Form.tensorSum ι κ) a

theorem rel_tensorProd {X : ι × κ → C.Obj}
    {x : ι × κ → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zipTensor (fun i : ι => F.zipTensor (fun j : κ => a (i,j))))
      (tensorProd X) (tensorProd x) :=
  F.rel_path (Form.tensorProd ι κ) a

theorem rel_tensorSigma {X : Sigma β → C.Obj}
    {x : Sigma β → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zipTensor (fun i : ι => F.zipTensor (fun j : β i => a ⟨i,j⟩)))
      (tensorSigma X) (tensorSigma x) :=
  F.rel_path (Form.tensorSigma ι β) a

theorem rel_tensorTens {X Y : ι → C.Obj}
    {x y : ι → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) (b : ∀ i, F.obj (Y i) ⟶ˢ y i) :
    F.RelIso
      (F.zipTensor (fun i : ι => F.zip (a i) (b i)))
      (F.zip (F.zipTensor a) (F.zipTensor b))
      (tensorTens X Y) (tensorTens x y) :=
  let h : ∀ i, F.obj (Sum.elim X Y i) ⟶ˢ Sum.elim x y i := fun
    | .inl i => a i
    | .inr i => b i
  F.rel_path (Form.tensorTens ι) h

theorem rel_tensorOption {X : Option ι → C.Obj}
    {x : Option ι → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (a none) (F.zipTensor (fun i : ι => a (some i))))
      (tensorOption X) (tensorOption x) :=
  F.rel_path (Form.tensorOption ι) a

theorem rel_tensorBool {X : Bool → C.Obj}
    {x : Bool → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (a false) (a true))
      (tensorBool X) (tensorBool x) :=
  F.rel_path (Form.tensorBool) a

theorem rel_tensorFinTwo {X : Fin 2 → C.Obj}
    {x : Fin 2 → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (a 0) (a 1))
      (tensorFinTwo X) (tensorFinTwo x) :=
  F.rel_path (Form.tensorFinTwo) a

theorem rel_tensorFinSucc {X : Fin (n+1) → C.Obj}
    {x : Fin (n+1) → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (a 0) (F.zipTensor (fun i : Fin n => a i.succ)))
      (tensorFinSucc X) (tensorFinSucc x) :=
  F.rel_path (Form.tensorFinSucc n) a

theorem rel_tensorSplit (i₀ : ι) {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (a i₀) (F.zipTensor (fun i : {i // i ≠ i₀} => a i.val)))
      (tensorSplit i₀ X) (tensorSplit i₀ x) :=
  F.rel_path (Form.tensorSplit ι i₀) a

theorem rel_tensorSubtype (p : ι → Prop) {X : ι → C.Obj}
    {x : ι → D.Obj}
    (a : ∀ i, F.obj (X i) ⟶ˢ x i) :
    F.RelIso
      (F.zipTensor a)
      (F.zip (F.zipTensor (fun i : {i // p i} => a i.val)) (F.zipTensor (fun i : {i // ¬p i} => a i.val)))
      (tensorSubtype p X) (tensorSubtype p x) :=
  F.rel_path (Form.tensorSubtype ι p) a

end OAI.NumberTheory.BSD.Cat.SMC.Fun
