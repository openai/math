module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp

/-! # Axis support and reindexing of operations

`axes` tracks every axis in a syntactic object. For a `WOp`, it includes
the axes used in the source and target words and those of all intermediate
words, as well as all axes used in keys or fees of constituent atoms.

`f.box` is the operation bundled with its source and target. We can
use boxed equality to compare operations with non-defeq source and target;
it is convenient for reindexing since `reaxis` is not defeq functorial.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 SharedCat

variable {I J K : Type} {x y z x' y' z' : Wrd I}

namespace WOp

lemma box_injective : Function.Injective (box : WOp x y → _) := by
  intro f g h
  cases h
  rfl

lemma box_ext {f : WOp x y} {g : WOp x' y'} (hx : x = x') (hy : y = y') (h : HEq f g) :
    f.box = g.box := by
  cases hx; cases hy; cases h
  rfl

lemma atom_box_eq {a : WAtom x y} {b : WAtom x' y'} (hx : x = x') (hy : y = y')
    (hk : a.key = b.key) (hf : a.fee = b.fee) (hm : HEq a.mat b.mat) :
    (atom a).box = (atom b).box := by
  cases hx; cases hy
  rw [WAtom.ext hk hf (eq_of_heq hm)]

lemma id_box_eq (h : x = x') : (id x).box = (id x').box := by
  cases h
  rfl

lemma comp_box_eq {f : WOp x y} {g : WOp y z} {f' : WOp x' y'} {g' : WOp y' z'}
    (hf : f.box = f'.box) (hg : g.box = g'.box) :
    (f.comp g).box = (f'.comp g').box := by
  cases hf; cases hg
  rfl

end WOp

namespace WKey

def axes : WKey I → Set I
  | glob => ∅
  | edge i j _ => {i, j}
  | pin i _ _ => {i}

@[simp] lemma axes_glob : (glob : WKey I).axes = ∅ := rfl
@[simp] lemma axes_edge (i j : I) (e) : (edge i j e).axes = {i, j} := rfl
@[simp] lemma axes_pin (i : I) (v s) : (pin i v s).axes = {i} := rfl

lemma finite_axes (k : WKey I) : k.axes.Finite := by
  cases k <;> simp

@[simp] lemma axes_reaxis (k : WKey I) (σ : I → J) : (k.reaxis σ).axes = σ '' k.axes := by
  cases k <;> simp [Set.image_insert_eq]

@[simp] lemma reaxis_id (k : WKey I) : k.reaxis id = k := by cases k <;> rfl

lemma reaxis_reaxis (k : WKey I) (σ : I → J) (τ : J → K) :
    (k.reaxis σ).reaxis τ = k.reaxis (τ ∘ σ) := by cases k <;> rfl

lemma label_congr {k : WKey I} {g h : I → GQ} (he : Set.EqOn g h k.axes) :
    k.label g = k.label h := by
  cases k <;> simp_all [Set.EqOn]

lemma reaxis_congr {k : WKey I} {σ τ : I → J} (he : Set.EqOn σ τ k.axes) :
    k.reaxis σ = k.reaxis τ := by
  cases k <;> simp_all [Set.EqOn]

end WKey

namespace WAtom

def axes (a : WAtom x y) : Set I :=
  (x.axes ∪ y.axes) ∪ (a.key.axes ∪ {i | i ∈ a.fee.map Prod.fst})

variable (a : WAtom x y)

lemma src_subset : x.axes ⊆ a.axes :=
  (Set.subset_union_left (t := y.axes)).trans Set.subset_union_left
lemma tgt_subset : y.axes ⊆ a.axes :=
  (Set.subset_union_right (s := x.axes)).trans Set.subset_union_left
lemma key_subset : a.key.axes ⊆ a.axes :=
  fun _ h => .inr (.inl h)
lemma fee_mem (c : I × Pole × Leg) (hc : c ∈ a.fee) : c.1 ∈ a.axes :=
  .inr (.inr (List.mem_map_of_mem hc))

lemma finite_axes : a.axes.Finite :=
  (x.finite_axes.union y.finite_axes).union (a.key.finite_axes.union (List.finite_toSet _))

@[simp] lemma axes_reaxis (σ : I → J) :
    (a.reaxis σ).axes = σ '' a.axes := by
  simp only [axes, WW.axes_reaxis, reaxis_key, reaxis_fee, WKey.axes_reaxis, Set.image_union]
  congr 2
  ext
  simp

@[simp] lemma axes_left (w : Wrd I) : (a.left w).axes = w.axes ∪ a.axes := by
  simp only [axes, WW.axes_mul, left_key, left_fee]
  ext
  simp only [Set.mem_union]
  tauto

@[simp] lemma axes_right (w : Wrd I) : (a.right w).axes = a.axes ∪ w.axes := by
  simp only [axes, WW.axes_mul, right_key, right_fee]
  ext
  simp only [Set.mem_union]
  tauto

end WAtom

namespace WOp

def axes (f : WOp x y) : Set I :=
  WOp.rec (motive := fun _ _ _ => Set I) (fun a => a.axes) WW.axes (fun _ _ => (· ∪ ·)) f

@[simp] lemma axes_atom (a : WAtom x y) : (atom a).axes = a.axes := rfl
@[simp] lemma axes_id (x : Wrd I) : (id x).axes = x.axes := rfl
@[simp] lemma axes_comp (f : WOp x y) (g : WOp y z) :
    (f.comp g).axes = f.axes ∪ g.axes := rfl

variable (f : WOp x y)

lemma finite_axes : f.axes.Finite := by
  induction f with
  | atom a => exact a.finite_axes
  | id => exact WW.finite_axes _
  | comp _ _ ih₁ ih₂ => exact ih₁.union ih₂

lemma src_subset : x.axes ⊆ f.axes := by
  induction f with
  | atom a => exact a.src_subset
  | id => exact Set.Subset.rfl
  | comp _ _ ih _ => exact ih.trans Set.subset_union_left

lemma tgt_subset : y.axes ⊆ f.axes := by
  induction f with
  | atom a => exact a.tgt_subset
  | id => exact Set.Subset.rfl
  | comp _ _ _ ih => exact ih.trans Set.subset_union_right

lemma all_axes : f.All (fun a => a.axes ⊆ f.axes) := by
  induction f with
  | atom => exact Set.Subset.rfl
  | id => trivial
  | comp _ _ ih₁ ih₂ =>
    rw [all_comp, axes_comp]
    exact ⟨ih₁.imp (fun _ h => h.trans Set.subset_union_left),
      ih₂.imp (fun _ h => h.trans Set.subset_union_right)⟩

lemma key_subset : ∀ k ∈ f.keys, k.axes ⊆ f.axes := by
  rw [← all_keys]
  exact f.all_axes.imp fun a h => a.key_subset.trans h

lemma fee_mem : ∀ c ∈ f.fee, c.1 ∈ f.axes := by
  rw [← all_fee]
  exact f.all_axes.imp fun a h c hc => h (a.fee_mem c hc)

@[simp] lemma axes_reaxis (σ : I → J) : (f.reaxis σ).axes = σ '' f.axes := by
  induction f <;> simp_all [Set.image_union]

@[simp] lemma axes_left (w : Wrd I) : (f.left w).axes = w.axes ∪ f.axes := by
  induction f with
  | atom | id => simp
  | comp _ _ ih₁ ih₂ =>
    rw [left_comp, axes_comp, ih₁, ih₂, axes_comp]
    ext
    simp only [Set.mem_union]
    tauto

@[simp] lemma axes_right (w : Wrd I) : (f.right w).axes = f.axes ∪ w.axes := by
  induction f with
  | atom | id => simp
  | comp _ _ ih₁ ih₂ =>
    rw [right_comp, axes_comp, ih₁, ih₂, axes_comp]
    ext
    simp only [Set.mem_union]
    tauto

@[simp] lemma axes_tensor (g : WOp x' y') : (f.tensor g).axes = f.axes ∪ g.axes := by
  rw [tensor, axes_comp, axes_right, axes_left]
  exact Set.Subset.antisymm
    (Set.union_subset (Set.union_subset Set.subset_union_left
      (g.src_subset.trans Set.subset_union_right))
      (Set.union_subset (f.tgt_subset.trans Set.subset_union_left) Set.subset_union_right))
    (Set.union_subset_union Set.subset_union_left Set.subset_union_right)

lemma mat_congr {g h : I → GQ} (he : Set.EqOn g h f.axes) (p : Nat.Primes) :
    f.mat p g = f.mat p h := by
  induction f with
  | atom a => rw [mat_atom, mat_atom, WKey.label_congr (he.mono a.key_subset)]
  | id => rfl
  | comp _ _ ih₁ ih₂ =>
    rw [mat_comp, mat_comp, ih₁ (he.mono Set.subset_union_left),
      ih₂ (he.mono Set.subset_union_right)]

@[simp] lemma box_reaxis_id : (f.reaxis _root_.id).box = f.box := by
  induction f with
  | atom a =>
    rw [reaxis_atom]
    apply atom_box_eq (WW.reaxis_id _) (WW.reaxis_id _)
    · simp
    · simp
    · rfl
  | id => exact id_box_eq (WW.reaxis_id _)
  | comp _ _ ih₁ ih₂ => exact comp_box_eq ih₁ ih₂

lemma box_reaxis_reaxis (σ : I → J) (τ : J → K) :
    ((f.reaxis σ).reaxis τ).box = (f.reaxis (τ ∘ σ)).box := by
  induction f with
  | atom a =>
    simp only [reaxis_atom]
    apply atom_box_eq (WW.reaxis_reaxis ..) (WW.reaxis_reaxis ..)
    · simp [WKey.reaxis_reaxis]
    · simp
    · rfl
  | id => exact id_box_eq (WW.reaxis_reaxis ..)
  | comp _ _ ih₁ ih₂ => exact comp_box_eq ih₁ ih₂

lemma box_reaxis_congr {σ τ : I → J} (he : Set.EqOn σ τ f.axes) :
    (f.reaxis σ).box = (f.reaxis τ).box := by
  induction f with
  | atom a =>
    simp only [reaxis_atom]
    apply atom_box_eq (WW.reaxis_congr (he.mono a.src_subset))
      (WW.reaxis_congr (he.mono a.tgt_subset))
    · exact WKey.reaxis_congr (he.mono a.key_subset)
    · apply List.map_congr_left
      intro c hc
      exact Prod.ext (he (a.fee_mem c hc)) rfl
    · rfl
  | id => exact id_box_eq (WW.reaxis_congr he)
  | comp _ _ ih₁ ih₂ =>
    exact comp_box_eq (ih₁ (he.mono Set.subset_union_left)) (ih₂ (he.mono Set.subset_union_right))

end WOp

namespace WArrow

def reaxis (f : WArrow I) (σ : I → J) : WArrow J := (f.op.reaxis σ).box

@[simp] lemma src_reaxis (f : WArrow I) (σ : I → J) :
    (f.reaxis σ).src = f.src.reaxis σ := rfl
@[simp] lemma tgt_reaxis (f : WArrow I) (σ : I → J) :
    (f.reaxis σ).tgt = f.tgt.reaxis σ := rfl

@[simp] lemma reaxis_id (f : WArrow I) : f.reaxis id = f := f.op.box_reaxis_id
lemma reaxis_reaxis (f : WArrow I) (σ : I → J) (τ : J → K) :
    (f.reaxis σ).reaxis τ = f.reaxis (τ ∘ σ) := f.op.box_reaxis_reaxis σ τ

end WArrow

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
