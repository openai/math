module
public import OAI.NumberTheory.BSD.Cat.PtBasic
public import OAI.NumberTheory.BSD.Cat.SMC.ProbeWire
import OAI.NumberTheory.BSD.Cat.SMC.Coherence

/-!
# Probe computation and tensor wiring

Pure point equations for the structural isos, reindexing coherence.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj
open BSD.Cat
variable {C : Stage} [C.Tensor]
variable {ι : Type*} [Finite ι] {κ : Type*} [Finite κ]

section
variable {α : Type*} {t u : Form α} {X : α → C.Obj}

theorem realizePath_unique (X : α → C.Obj) (p q : Form.Path t u) (hn : t.bag.Nodup) :
    realizePath X p = realizePath X q :=
  congrArg Iso.ofSMC (p.eval_unique q (fun i => (X i).sObj) hn)

def TPt.realize (x : ∀ i, (X i).TPt) (t : Form α) : (Obj.realize X t).TPt :=
  C.probe.form (X := X) x t

theorem realizePath_pt (x : ∀ i, (X i).TPt) (p : Form.Path t u) :
    (realizePath X p).hom.pt (TPt.realize x t) = TPt.realize x u :=
  C.probe.act_path (X := X) x p

theorem realizePath_symm_pt (x : ∀ i, (X i).TPt) (p : Form.Path t u) :
    (realizePath X p).symm.hom.pt (TPt.realize x u) = TPt.realize x t :=
  Iso.symm_pt_of _ (realizePath_pt x p)

theorem rewire_pt (x : ∀ i, (X i).TPt) (t u : Form α) (h : t.bag = u.bag) :
    (rewire X t u h).hom.pt (TPt.realize x t) = TPt.realize x u :=
  realizePath_pt x _

theorem rewire_symm_pt (x : ∀ i, (X i).TPt) (t u : Form α) (h : t.bag = u.bag) :
    (rewire X t u h).symm.hom.pt (TPt.realize x u) = TPt.realize x t :=
  Iso.symm_pt_of _ (rewire_pt x t u h)

end

section
open scoped Classical
variable {β : ι → Type*} [∀ i, Finite (β i)] {n : ℕ}

theorem tensorEquiv_comp_pt (e : ι ≃ κ) (X : κ → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorEquiv e X).hom.pt (TPt.tensor (fun i : ι => x (e i))) =
    TPt.tensor x :=
  C.probe.act_tensorEquiv_comp e X x

@[simp] theorem tensorEquiv_symm_pt (e : ι ≃ κ) (X : κ → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorEquiv e X).symm.hom.pt (TPt.tensor x) =
    TPt.tensor (fun i : ι => x (e i)) :=
  Iso.symm_pt_of _ (tensorEquiv_comp_pt e X x)

@[simp] theorem tensorEquiv_pt (e : ι ≃ κ) (X : κ → C.Obj)
    (x : ∀ i, TPt (X (e i))) :
    (tensorEquiv e X).hom.pt (TPt.tensor x) =
    TPt.tensor (e.piCongrLeft (fun i => TPt (X i)) x) :=
  C.probe.act_tensorEquiv e X x

@[simp] theorem tensorEmpty_pt [IsEmpty ι] (X : ι → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorEmpty X).hom.pt (TPt.tensor x) =
    TPt.unit :=
  C.probe.act_tensorEmpty X x

@[simp] theorem tensorEmpty_symm_pt [IsEmpty ι] (X : ι → C.Obj) :
    (tensorEmpty X).symm.hom.pt TPt.unit =
    TPt.tensor (fun i => isEmptyElim i) :=
  Iso.symm_pt_of _ (tensorEmpty_pt X _)

@[simp] theorem tensorOne_pt [Unique ι] (X : ι → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorOne X).hom.pt (TPt.tensor x) =
    x default :=
  C.probe.act_tensorOne X x

@[simp] theorem tensorOne_symm_pt [Unique ι] (X : ι → C.Obj)
    (x : TPt (X default)) :
    (tensorOne X).symm.hom.pt x =
    TPt.tensor (fun i => (show default = i from Subsingleton.elim _ _) ▸ x) := by
  apply Iso.symm_pt_of
  simp

@[simp] theorem tensorUnit_pt (ι : Type*) [Finite ι] :
    (tensorUnit C ι).hom.pt (TPt.tensor (fun _ : ι => TPt.unit)) =
    TPt.unit :=
  C.probe.act_tensorUnit ι

@[simp] theorem tensorUnit_symm_pt (ι : Type*) [Finite ι] :
    (tensorUnit C ι).symm.hom.pt TPt.unit =
    TPt.tensor (fun _ : ι => TPt.unit) :=
  Iso.symm_pt_of _ (tensorUnit_pt ι)

@[simp] theorem tensorSum_pt (X : ι ⊕ κ → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorSum X).hom.pt (TPt.tensor x) =
    TPt.tens (TPt.tensor (fun i : ι => x (.inl i))) (TPt.tensor (fun j : κ => x (.inr j))) :=
  C.probe.act_tensorSum X x

@[simp] theorem tensorSum_symm_pt (X : ι ⊕ κ → C.Obj)
    (x : ∀ i, TPt (X (.inl i)))
    (y : ∀ i, TPt (X (.inr i))) :
    (tensorSum X).symm.hom.pt (TPt.tens (TPt.tensor x) (TPt.tensor y)) =
    TPt.tensor (Sum.rec x y) :=
  Iso.symm_pt_of _ (tensorSum_pt X (Sum.rec x y))

@[simp] theorem tensorProd_pt (X : ι × κ → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorProd X).hom.pt (TPt.tensor x) =
    TPt.tensor (fun i : ι => TPt.tensor (fun j : κ => x (i,j))) :=
  C.probe.act_tensorProd X x

@[simp] theorem tensorProd_symm_pt (X : ι × κ → C.Obj)
    (x : ∀ i j, TPt (X (i,j))) :
    (tensorProd X).symm.hom.pt (TPt.tensor (fun i => TPt.tensor (x i))) =
    TPt.tensor (X := X) (fun z => x z.1 z.2) :=
  Iso.symm_pt_of _ (tensorProd_pt X (fun z => x z.1 z.2))

@[simp] theorem tensorSigma_pt (X : Sigma β → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorSigma X).hom.pt (TPt.tensor x) =
    TPt.tensor (fun i : ι => TPt.tensor (fun j : β i => x ⟨i,j⟩)) :=
  C.probe.act_tensorSigma X x

@[simp] theorem tensorSigma_symm_pt (X : Sigma β → C.Obj)
    (x : ∀ i j, TPt (X ⟨i,j⟩)) :
    (tensorSigma X).symm.hom.pt (TPt.tensor (fun i => TPt.tensor (x i))) =
    TPt.tensor (X := X) (fun z => x z.1 z.2) :=
  Iso.symm_pt_of _ (tensorSigma_pt X (fun z => x z.1 z.2))

@[simp] theorem tensorTens_pt (X Y : ι → C.Obj)
    (x : ∀ i, TPt (X i))
    (y : ∀ i, TPt (Y i)) :
    (tensorTens X Y).hom.pt (TPt.tensor (fun i : ι => TPt.tens (x i) (y i))) =
    TPt.tens (TPt.tensor x) (TPt.tensor y) :=
  C.probe.act_tensorTens X Y x y

@[simp] theorem tensorTens_symm_pt (X Y : ι → C.Obj)
    (x : ∀ i, TPt (X i))
    (y : ∀ i, TPt (Y i)) :
    (tensorTens X Y).symm.hom.pt (TPt.tens (TPt.tensor x) (TPt.tensor y)) =
    TPt.tensor (fun i : ι => TPt.tens (x i) (y i)) :=
  Iso.symm_pt_of _ (tensorTens_pt X Y x y)

@[simp] theorem tensorOption_pt (X : Option ι → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorOption X).hom.pt (TPt.tensor x) =
    TPt.tens (x none) (TPt.tensor (fun i : ι => x (some i))) :=
  C.probe.act_tensorOption X x

@[simp] theorem tensorOption_symm_pt (X : Option ι → C.Obj)
    (x : TPt (X none))
    (y : ∀ i, TPt (X (some i))) :
    (tensorOption X).symm.hom.pt (TPt.tens x (TPt.tensor y)) =
    TPt.tensor (Option.rec x y) :=
  Iso.symm_pt_of _ (tensorOption_pt X (Option.rec x y))

@[simp] theorem tensorBool_pt (X : Bool → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorBool X).hom.pt (TPt.tensor x) =
    TPt.tens (x false) (x true) :=
  C.probe.act_tensorBool X x

@[simp] theorem tensorBool_symm_pt (X : Bool → C.Obj)
    (x : TPt (X false))
    (y : TPt (X true)) :
    (tensorBool X).symm.hom.pt (TPt.tens x y) =
    TPt.tensor (Bool.rec x y) :=
  Iso.symm_pt_of _ (tensorBool_pt X (Bool.rec x y))

@[simp] theorem tensorFinTwo_pt (X : Fin 2 → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorFinTwo X).hom.pt (TPt.tensor x) =
    TPt.tens (x 0) (x 1) :=
  C.probe.act_tensorFinTwo X x

@[simp] theorem tensorFinTwo_symm_pt (X : Fin 2 → C.Obj)
    (x : TPt (X 0))
    (y : TPt (X 1)) :
    (tensorFinTwo X).symm.hom.pt (TPt.tens x y) =
    TPt.tensor (Fin.cons x (Fin.cons y (fun i => Fin.elim0 i))) := by
  apply Iso.symm_pt_of
  simp

@[simp] theorem tensorFinSucc_pt (X : Fin (n+1) → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorFinSucc X).hom.pt (TPt.tensor x) =
    TPt.tens (x 0) (TPt.tensor (fun i : Fin n => x i.succ)) :=
  C.probe.act_tensorFinSucc X x

@[simp] theorem tensorFinSucc_symm_pt (X : Fin (n+1) → C.Obj)
    (x : TPt (X 0))
    (y : ∀ i : Fin n, TPt (X i.succ)) :
    (tensorFinSucc X).symm.hom.pt (TPt.tens x (TPt.tensor y)) =
    TPt.tensor (Fin.cons x y) := by
  apply Iso.symm_pt_of
  simp

@[simp] theorem tensorSplit_pt (i₀ : ι) (X : ι → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorSplit i₀ X).hom.pt (TPt.tensor x) =
    TPt.tens (x i₀) (TPt.tensor (fun i : {i // i ≠ i₀} => x i.val)) :=
  C.probe.act_tensorSplit i₀ X x

@[simp] theorem tensorSplit_symm_pt (i₀ : ι) (X : ι → C.Obj)
    (x : TPt (X i₀))
    (y : ∀ i : {i // i ≠ i₀}, TPt (X i.val)) :
    (tensorSplit i₀ X).symm.hom.pt (TPt.tens x (TPt.tensor y)) =
    TPt.tensor (fun i => if h : i = i₀ then h.symm ▸ x else y ⟨i,h⟩) := by
  apply Iso.symm_pt_of
  simp [show ∀ i : {i // i ≠ i₀}, i.val ≠ i₀ from fun i => i.property]

@[simp] theorem tensorSubtype_pt (p : ι → Prop) (X : ι → C.Obj)
    (x : ∀ i, TPt (X i)) :
    (tensorSubtype p X).hom.pt (TPt.tensor x) =
    TPt.tens (TPt.tensor (fun i : {i // p i} => x i.val)) (TPt.tensor (fun i : {i // ¬p i} => x i.val)) :=
  C.probe.act_tensorSubtype p X x

@[simp] theorem tensorSubtype_symm_pt (p : ι → Prop) (X : ι → C.Obj)
    (x : ∀ i : {i // p i}, TPt (X i.val))
    (y : ∀ i : {i // ¬p i}, TPt (X i.val)) :
    (tensorSubtype p X).symm.hom.pt (TPt.tens (TPt.tensor x) (TPt.tensor y)) =
    TPt.tensor (fun i => if h : p i then x ⟨i,h⟩ else y ⟨i,h⟩) := by
  apply Iso.symm_pt_of
  simp [show ∀ i : {i // p i}, p i.val from fun i => i.property,
    show ∀ i : {i // ¬p i}, ¬p i.val from fun i => i.property]

end

section Reindex
variable {σ : Type*} [Finite σ] {X : ι → C.Obj} {Y : κ → C.Obj} {Z : σ → C.Obj}

@[simp] theorem Hom.tensorEquiv_pt (e : ι ≃ κ)
    (f : ∀ i, X i ⟶ₒ Y (e i)) (x : ∀ i, (X i).TPt) :
    (Hom.tensorEquiv e f).pt (TPt.tensor x) =
    TPt.tensor (e.piCongrLeft (fun j => (Y j).TPt) (fun i => (f i).pt (x i))) := by
  rw [Hom.tensorEquiv, Hom.comp_pt, Hom.tensor_pt, Obj.tensorEquiv_pt]

@[simp] theorem Iso.tensorEquiv_pt (e : ι ≃ κ)
    (f : ∀ i, X i ≅ₒ Y (e i)) (x : ∀ i, (X i).TPt) :
    (Iso.tensorEquiv e f).hom.pt (TPt.tensor x) =
    TPt.tensor (e.piCongrLeft (fun j => (Y j).TPt) (fun i => (f i).hom.pt (x i))) := by
  rw [Iso.tensorEquiv_hom, Hom.tensorEquiv_pt]

@[simp] theorem Iso.tensorEquiv_symm_pt (e : ι ≃ κ)
    (f : ∀ i, X i ≅ₒ Y (e i)) (y : ∀ j, (Y j).TPt) :
    (Iso.tensorEquiv e f).symm.hom.pt (TPt.tensor y) =
    TPt.tensor (fun i => (f i).symm.hom.pt (y (e i))) := by
  rw [Iso.tensorEquiv, Iso.symm_trans, Iso.trans_pt, Obj.tensorEquiv_symm_pt,
    Iso.tensor_symm, Iso.tensor_hom, Hom.tensor_pt]

set_option backward.isDefEq.respectTransparency false in
theorem tensorEquiv_trans (e : ι ≃ κ) (d : κ ≃ σ) (Z : σ → C.Obj) :
    tensorEquiv (e.trans d) Z =
    (tensorEquiv e (fun i => Z (d i))).trans (tensorEquiv d Z) := by
  refine TPt.test_iso (.tensor fun _ => .all) ?_
  intro x
  erw [Iso.trans_pt, tensorEquiv_pt, tensorEquiv_pt, tensorEquiv_pt]
  refine congrArg TPt.tensor (funext fun k => ?_)
  obtain ⟨i,rfl⟩ := (e.trans d).surjective k
  rw [Equiv.piCongrLeft_apply_apply]
  dsimp only [Equiv.trans_apply]
  rw [Equiv.piCongrLeft_apply_apply,
    Equiv.piCongrLeft_apply_apply]

theorem tensorEquiv_refl (X : ι → C.Obj) :
    tensorEquiv (Equiv.refl ι) X = .refl (tensor X) := by
  refine TPt.test_iso (.tensor fun _ => .all) ?_
  intro x
  erw [Iso.refl_hom, id_pt]
  exact tensorEquiv_comp_pt (.refl _) X x

set_option backward.isDefEq.respectTransparency false in
theorem Hom.tensorEquiv_comp (d : κ ≃ σ) (g : ∀ j, Y j ⟶ₒ Z (d j))
    (e : ι ≃ κ) (f : ∀ i, X i ⟶ₒ Y (e i)) :
    Hom.tensorEquiv (e.trans d) (fun i => g (e i) ∘ₒ f i) =
    Hom.tensorEquiv d g ∘ₒ Hom.tensorEquiv e f := by
  apply Hom.tensor_pt_ext
  intro x
  rw [Hom.comp_pt, Hom.tensorEquiv_pt, Hom.tensorEquiv_pt, Hom.tensorEquiv_pt]
  refine congrArg TPt.tensor (funext fun k => ?_)
  obtain ⟨i,rfl⟩ := (e.trans d).surjective k
  rw [Equiv.piCongrLeft_apply_apply, Hom.comp_pt]
  dsimp only [Equiv.trans_apply]
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

theorem Iso.tensorEquiv_trans (e : ι ≃ κ) (f : ∀ i, X i ≅ₒ Y (e i))
    (d : κ ≃ σ) (g : ∀ j, Y j ≅ₒ Z (d j)) :
    Iso.tensorEquiv (e.trans d) (fun i => (f i).trans (g (e i))) =
    (Iso.tensorEquiv e f).trans (Iso.tensorEquiv d g) := by
  apply Iso.ext_hom
  rw [Iso.trans_hom, Iso.tensorEquiv_hom, Iso.tensorEquiv_hom, Iso.tensorEquiv_hom]
  exact Hom.tensorEquiv_comp d (fun j => (g j).hom) e (fun i => (f i).hom)

set_option backward.isDefEq.respectTransparency false in
theorem Hom.tensorEquiv_refl {Y : ι → C.Obj} (f : ∀ i, X i ⟶ₒ Y i) :
    Hom.tensorEquiv (.refl ι) f = Hom.tensor f := by
  rw [Hom.tensorEquiv, Obj.tensorEquiv_refl, Iso.refl_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem Iso.tensorEquiv_refl {Y : ι → C.Obj} (f : ∀ i, X i ≅ₒ Y i) :
    Iso.tensorEquiv (.refl ι) f = Iso.tensor f := by
  rw [Iso.tensorEquiv, Obj.tensorEquiv_refl]
  rfl

theorem Hom.tensorEquiv_congr {d e : ι ≃ κ} {f : ∀ i, X i ⟶ₒ Y (d i)}
    {g : ∀ i, X i ⟶ₒ Y (e i)} (h : ∀ i, d i = e i) (h' : ∀ i, f i ≍ g i) :
    Hom.tensorEquiv d f = Hom.tensorEquiv e g := by
  obtain rfl : d = e := Equiv.ext h
  exact congrArg _ (funext fun i => eq_of_heq (h' i))

theorem Iso.tensorEquiv_congr {d e : ι ≃ κ} {f : ∀ i, X i ≅ₒ Y (d i)}
    {g : ∀ i, X i ≅ₒ Y (e i)} (h : ∀ i, d i = e i) (h' : ∀ i, f i ≍ g i) :
    Iso.tensorEquiv d f = Iso.tensorEquiv e g := by
  obtain rfl : d = e := Equiv.ext h
  exact congrArg _ (funext fun i => eq_of_heq (h' i))

end Reindex

namespace TPt
open Function
variable {X : ι → C.Obj} {Y : C.Obj}

/-- Linearity of a tensor expression, where only the ith factor varies
and is linear. -/
theorem Linear.tensor (i : ι) {f : Y.TPt → ∀ j, (X j).TPt}
    (hi : Linear (fun y => f y i)) (h : ∀ j, j ≠ i → ∀ y y', f y j = f y' j) :
    Linear (fun y => TPt.tensor (f y)) := by
  refine ((hi.tens_right (TPt.tensor (fun j : {j // j ≠ i} => f 0 j.val))).pt_post
    (tensorSplit i X).symm.hom).congr ?_
  intro y
  apply Iso.symm_pt_of
  rw [tensorSplit_pt]
  exact congrArg (fun v => _ ⊗ᵖ TPt.tensor v) (funext fun j => h j.val j.property y 0)

theorem tensor_zero {x : ∀ i, (X i).TPt} (i : ι) (h : x i = 0) :
    tensor x = 0 := by
  apply (tensorSplit i X).pt_injective
  simp [h]

variable [DecidableEq ι]

theorem linear_tensor_update (x : ∀ i, (X i).TPt) (i : ι) :
    Linear (fun y => tensor (update x i y)) :=
  .tensor i (by simpa using Linear.id (X := X i))
    (fun j hj _ _ => by simp [hj])

/-- Test multilinear computations using independently spanning families. -/
theorem test_multi {α : ι → Type*} {p : ∀ i, α i → (X i).TPt}
    {f g : (∀ i, (X i).TPt) → Y.TPt} (hp : ∀ i, Spans (p i))
    (hf : ∀ i x, Linear (fun y => f (update x i y)))
    (hg : ∀ i x, Linear (fun y => g (update x i y)))
    (h : ∀ a : ∀ i, α i, f (fun i => p i (a i)) = g (fun i => p i (a i))) :
    ∀ x, f x = g x := by
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∀ x, (∀ i ∉ s, ∃ a, x i = p i a) → f x = g x from
    fun x => this Finset.univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose a ha using fun i => hx i (by simp)
    rw [funext ha]
    exact h a
  | @insert i s _ ih =>
    intro x hx
    rw [← update_eq_self i x]
    refine hp i (hf i x) (hg i x) (fun a => ih _ ?_) (x i)
    intro j hj
    by_cases e : j = i
    · subst j; exact ⟨a, by simp⟩
    · rw [update_of_ne e]
      exact hx j (by simp [e,hj])

end TPt
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
