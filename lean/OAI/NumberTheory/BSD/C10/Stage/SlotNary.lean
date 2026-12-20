module

public import OAI.NumberTheory.BSD.C10.Stage.Slot
public import OAI.NumberTheory.BSD.Cat.External.Wiring
public import OAI.NumberTheory.BSD.C08.Slot.Canonical

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Stage

variable {ι κ : Type*} [Finite ι] [Finite κ]

namespace Slot
variable {C : Stage} [C.Tensor] [Core C]

lemma tensor_of_via_tensorTens {X Y Z : ι → C.Obj}
    (f : ∀ i, X i ⊗ₒ Z i ≅ₒ Y i) :
    tensor (fun i => of (f i)) =
    of ((Obj.tensorTens X Z).symm.trans (Obj.Iso.tensor f)) := by
  simp [← iso_comp_left, tensor_comp]

end Slot

namespace Transport.External.Slot

variable {α : Type*} {C : α → Stage} {D : Stage} {P : Transport C D}
variable [∀ i, (C i).Tensor] [D.Tensor] [P.Monoidal]
variable {X Y Z : ι → P.External} {A : P.External}

/-- Single-factor slot. -/
def single (X : ι → P.External) (i : ι) :
    (X i).Slot (External.tensor X) :=
  of (tensorSplit i X).symm

theorem backed_single (X : ι → P.External) (i : ι) :
    (single X i).Backed (External.tensor fun j : {j // j ≠ i} => X j) :=
  backed_of _

@[simp, extproj] theorem single_fin [∀ j, Stage.Slot.Core (C j)]
    (X : ι → P.External) (i : ι) (j : α) :
    (single X i).fin j = Stage.Slot.single (fun k => (X k).fin j) i :=
  (Stage.Slot.single_eq ..).symm

@[simp, extproj] theorem single_lim [Stage.Slot.Core D]
    (X : ι → P.External) (i : ι) :
    (single X i).lim = Stage.Slot.single (fun k => (X k).lim) i :=
  (Stage.Slot.single_eq ..).symm

def tensorFac (f : ∀ i, X i ⊗ₓ Z i ≅ₓ Y i) :
    External.tensor X ⊗ₓ External.tensor Z ≅ₓ External.tensor Y :=
  (tensorTens X Z).symm.trans (Iso.tensor f)

/-- Tensor of a finite family of slots. -/
def tensor (p : ∀ i, (X i).Slot (Y i)) :
    (External.tensor X).Slot (External.tensor Y) :=
  of (tensorFac fun i => (p i).fac)

@[simp, extproj] theorem tensor_fin [∀ j, Stage.Slot.Core (C j)]
    (p : ∀ i, (X i).Slot (Y i)) (j : α) :
    (tensor p).fin j = Stage.Slot.tensor (fun i => (p i).fin j) := by
  simp only [tensor, tensorFac, extproj]
  simp only [← Stage.Slot.tensor_of_via_tensorTens, ← of_fin, of_fac]

@[simp, extproj] theorem tensor_lim [Stage.Slot.Core D]
    (p : ∀ i, (X i).Slot (Y i)) :
    (tensor p).lim = Stage.Slot.tensor (fun i => (p i).lim) := by
  simp only [tensor, tensorFac, extproj]
  simp only [← Stage.Slot.tensor_of_via_tensorTens, ← of_lim, of_fac]

def injectIso (X : ι → P.External) (e : κ ↪ ι) :
    External.tensor (fun i => X (e i)) ⊗ₓ
      External.tensor (fun j : {j // j ∉ Set.range e} => X j) ≅ₓ
      External.tensor X :=
  ((tensorEquiv (Equiv.ofInjective e e.injective) (fun j => X j.val)).tens (.refl _)).trans
    (tensorSubtype (fun j => j ∈ Set.range e) X).symm

@[simp, extproj] theorem injectIso_fin (X : ι → P.External) (e : κ ↪ ι) (j : α) :
    (injectIso X e).fin j = Stage.Slot.injectIso (fun k => (X k).fin j) e := rfl

@[simp, extproj] theorem injectIso_lim (X : ι → P.External) (e : κ ↪ ι) :
    (injectIso X e).lim = Stage.Slot.injectIso (fun k => (X k).lim) e := rfl

/-- Slot of an injectively selected subword. -/
def inject (X : ι → P.External) (e : κ ↪ ι) :
    (External.tensor fun i => X (e i)).Slot (External.tensor X) :=
  of (injectIso X e)

theorem backed_inject (X : ι → P.External) (e : κ ↪ ι) :
    (inject X e).Backed (External.tensor fun j : {j // j ∉ Set.range e} => X j) :=
  backed_of _

@[simp, extproj] theorem inject_fin [∀ j, Stage.Slot.Core (C j)]
    (X : ι → P.External) (e : κ ↪ ι) (j : α) :
    (inject X e).fin j = Stage.Slot.inject (fun k => (X k).fin j) e :=
  (Stage.Slot.inject_eq ..).symm

@[simp, extproj] theorem inject_lim [Stage.Slot.Core D]
    (X : ι → P.External) (e : κ ↪ ι) :
    (inject X e).lim = Stage.Slot.inject (fun k => (X k).lim) e :=
  (Stage.Slot.inject_eq ..).symm

variable [∀ j, Stage.Slot.Core (C j)]

theorem ext_single {p q : (External.tensor X).Slot A}
    (h : ∀ i, p.comp (single X i) = q.comp (single X i)) : p = q := by
  ext j : 1
  refine Stage.Slot.ext_single (X := fun i => (X i).fin j) ?_
  intro i
  simpa only [extproj] using congrArg (·.fin j) (h i)

@[simp] theorem tensor_comp_single (p : ∀ i, (X i).Slot (Y i)) (i : ι) :
    (tensor p).comp (single X i) = (single Y i).comp (p i) := by
  ext j : 1
  simp only [extproj, Stage.Slot.tensor_comp_single]

@[simp] theorem tensor_comp_single_assoc
    (p : ∀ i, (X i).Slot (Y i)) (i : ι) (r : A.Slot (X i)) :
    (tensor p).comp ((single X i).comp r) = (single Y i).comp ((p i).comp r) := by
  rw [← comp_assoc, tensor_comp_single, comp_assoc]

@[simp] theorem iso_tensor (e : ∀ i, X i ≅ₓ Y i) :
    iso (Iso.tensor e) = tensor (fun i => iso (e i)) := by
  ext j : 1
  simp only [extproj, Stage.Slot.iso_tensor]

theorem tensor_of (f : ∀ i, X i ⊗ₓ Z i ≅ₓ Y i) :
    tensor (fun i => of (f i)) = of (tensorFac f) := by
  ext j : 1
  simp only [extproj, tensorFac, Stage.Slot.tensor_of_via_tensorTens]

theorem backed_tensor {p : ∀ i, (X i).Slot (Y i)} (h : ∀ i, (p i).Backed (Z i)) :
    (tensor p).Backed (External.tensor Z) := by
  choose f hf using h
  rw [← funext hf, tensor_of]
  exact backed_of _

@[simp] theorem tensor_id (X : ι → P.External) :
    tensor (fun i => id (X i)) = id (External.tensor X) := by
  apply ext_single
  simp

theorem tensor_comp (p : ∀ i, (Y i).Slot (Z i)) (q : ∀ i, (X i).Slot (Y i)) :
    tensor (fun i => (p i).comp (q i)) = (tensor p).comp (tensor q) := by
  apply ext_single
  simp

@[simp] theorem inject_comp_single (X : ι → P.External) (e : κ ↪ ι) (i : κ) :
    (inject X e).comp (single _ i) = single X (e i) := by
  ext j : 1
  simp only [extproj, Stage.Slot.inject_comp_single]

@[simp] theorem inject_comp_single_assoc (X : ι → P.External) (e : κ ↪ ι) (i : κ)
    (r : A.Slot (X (e i))) :
    (inject X e).comp ((single _ i).comp r) = (single X (e i)).comp r := by
  rw [← comp_assoc, inject_comp_single]

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem inject_refl (X : ι → P.External) :
    inject X (.refl _) = id (External.tensor X) := by
  ext j : 1
  simp only [extproj, Stage.Slot.inject_refl]

set_option backward.isDefEq.respectTransparency false in
theorem inject_trans {δ : Type*} [Finite δ] (X : ι → P.External) (e : δ ↪ κ) (f : κ ↪ ι) :
    inject X (e.trans f) = (inject X f).comp (inject (fun i => X (f i)) e) := by
  ext j : 1
  simp only [extproj, Stage.Slot.inject_trans]

theorem tensor_comp_inject (p : ∀ i, (X i).Slot (Y i)) (e : κ ↪ ι) :
    (tensor p).comp (inject X e) =
    (inject Y e).comp (tensor (fun i => p (e i))) := by
  apply ext_single
  simp

theorem iso_tensorEquiv (X : ι → P.External) (e : κ ≃ ι) :
    iso (tensorEquiv e X) = inject X e.toEmbedding := by
  ext j : 1
  simp only [extproj]
  apply Stage.Slot.ext_single
  intro i
  rw [Stage.Slot.iso_tensorEquiv_comp_single]
  exact (Stage.Slot.inject_comp_single _ e.toEmbedding i).symm

variable {δ : Type*} [Finite δ]

/-- Binary partition of a tensor product. -/
def tensorPair (X : δ → P.External) (e : ι ⊕ κ ≃ δ) :
    External.tensor (fun i => X ((Function.Embedding.inl.trans e.toEmbedding) i)) ⊗ₓ
      External.tensor (fun i => X ((Function.Embedding.inr.trans e.toEmbedding) i)) ≅ₓ
    External.tensor X :=
  (tensorSum (fun i => X (e i))).symm.trans (tensorEquiv e X)

@[simp] theorem iso_tensorPair_comp_left (X : δ → P.External) (e : ι ⊕ κ ≃ δ) :
    (iso (tensorPair X e)).comp (left _ _) =
    inject X (.trans .inl e.toEmbedding) := by
  apply ext_single
  intro i
  rw [inject_comp_single, comp_assoc]
  change (iso ((tensorSum (fun i => X (e i))).symm.trans (tensorEquiv e X))).comp
    ((left _ _).comp (single _ i)) = single X (e (.inl i))
  ext j : 1
  simp only [extproj, Stage.Slot.iso_trans, Stage.Slot.comp_assoc]
  rw [Stage.Slot.iso_tensorSum_symm_comp_inl, Stage.Slot.iso_tensorEquiv_comp_single]

@[simp] theorem iso_tensorPair_comp_left_assoc (X : δ → P.External) (e : ι ⊕ κ ≃ δ)
    (p : A.Slot (External.tensor fun i => X ((Function.Embedding.inl.trans e.toEmbedding) i))) :
    (iso (tensorPair X e)).comp ((left _ _).comp p) =
    (inject X (.trans .inl e.toEmbedding)).comp p := by
  rw [← comp_assoc, iso_tensorPair_comp_left]

@[simp] theorem iso_tensorPair_comp_right (X : δ → P.External) (e : ι ⊕ κ ≃ δ) :
    (iso (tensorPair X e)).comp (right _ _) =
    inject X (.trans .inr e.toEmbedding) := by
  apply ext_single
  intro i
  rw [inject_comp_single, comp_assoc]
  change (iso ((tensorSum (fun i => X (e i))).symm.trans (tensorEquiv e X))).comp
    ((right _ _).comp (single _ i)) = single X (e (.inr i))
  ext j : 1
  simp only [extproj, Stage.Slot.iso_trans, Stage.Slot.comp_assoc]
  rw [Stage.Slot.iso_tensorSum_symm_comp_inr, Stage.Slot.iso_tensorEquiv_comp_single]

@[simp] theorem iso_tensorPair_comp_right_assoc (X : δ → P.External) (e : ι ⊕ κ ≃ δ)
    (p : A.Slot (External.tensor fun i => X ((Function.Embedding.inr.trans e.toEmbedding) i))) :
    (iso (tensorPair X e)).comp ((right _ _).comp p) =
    (inject X (.trans .inr e.toEmbedding)).comp p := by
  rw [← comp_assoc, iso_tensorPair_comp_right]

theorem apart_inject (X : δ → P.External) {e : ι ↪ δ} {f : κ ↪ δ}
    (h : Disjoint (Set.range e) (Set.range f)) :
    (inject X e).Apart (inject X f) := by
  let g : ι ⊕ κ ↪ δ := ⟨Sum.elim e f, by
    rintro (i | i) (j | j) hij
    · exact congrArg _ (e.injective hij)
    · exact False.elim (Set.disjoint_left.mp h ⟨i,hij⟩ ⟨j,rfl⟩)
    · exact False.elim (Set.disjoint_left.mp h ⟨j,hij.symm⟩ ⟨i,rfl⟩)
    · exact congrArg _ (f.injective hij)⟩
  let r := Equiv.refl (ι ⊕ κ)
  change (inject X (.trans (.trans .inl r.toEmbedding) g)).Apart
    (inject X (.trans (.trans .inr r.toEmbedding) g))
  rw [inject_trans, inject_trans X _ g]
  apply Apart.post
  exact ⟨_, iso_tensorPair_comp_left (fun i => X (g i)) r,
    iso_tensorPair_comp_right (fun i => X (g i)) r⟩

theorem apart_single_inject (X : δ → P.External) {j : δ} {e : ι ↪ δ}
    (h : j ∉ Set.range e) :
    (single X j).Apart (inject X e) := by
  let f : Unit ↪ δ := ⟨fun _ => j, fun _ _ _ => rfl⟩
  have hd : Disjoint (Set.range f) (Set.range e) := Set.disjoint_left.mpr (by
    rintro _ ⟨i,rfl⟩
    exact h)
  have := (apart_inject X hd).pre_left (single (fun i => X (f i)) ())
  rw [inject_comp_single] at this
  exact this

theorem apart_single (X : δ → P.External) {i j : δ} (h : i ≠ j) :
    (single X i).Apart (single X j) := by
  let e : Unit ↪ δ := ⟨fun _ => j, fun _ _ _ => rfl⟩
  have hi : i ∉ Set.range e := by
    rintro ⟨k,hk⟩
    exact h hk.symm
  have := (apart_single_inject X hi).pre_right (single (fun i => X (e i)) ())
  rw [inject_comp_single] at this
  exact this

end Transport.External.Slot
end OAI.NumberTheory.ShaFiniteness.Stage
