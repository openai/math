module

public import OAI.NumberTheory.BSD.C02.Win.Window

/-!
# Wiring arrays in a frame

This file proves the coherence we need for points on homogeneous
arrays of a web, including tensor product with slot fusion. We use
the faithful label semantics to compare composites of gates.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Mosaic
open HeckeWeil.G

open HeckeWeil.AR

namespace Wire
variable {F : Frame} [Copies F] {A B C : F} {I J K : Slots}

/-- Slot-wise array. -/
abbrev arr (I : Slots) (A : F) : F := F.copy I ▣ A

/-- Slot permutation. -/
abbrev perm (e : I ≃ J) (A : F) : arr I A ⟶ᵍ arr J A :=
  F.perm I J e ⊠ᵍ F.id A

/-- Reindexing by gates and slot permutation. -/
def index (e : I ≃ J) (u : I → (A ⟶ᵍ B)) : arr I A ⟶ᵍ arr J B :=
  F.ctrl I u ≫ᵍ perm e B

/-- Pair up slot coordinates and the two factors. -/
def zip (I J : Slots) (A B : F) :
    arr I A ▣ arr J B ⟶ᵍ arr (I.prod J) (A ▣ B) :=
  F.shuffle .. ≫ᵍ F.fuse I J ⊠ᵍ F.id _

theorem forall_write {w : F.Ω} (P : F.L (F.copy I) w → Prop) :
    (∀ x, P x) ↔ ∀ i, P (F.write I w i) :=
  (F.write I w).symm.forall_congr_left

attribute [local simp] Frame.forall_pack forall_write

theorem ctrl_const (g : A ⟶ᵍ B) (I : Slots) :
    F.ctrl I (fun _ => g) = F.id _ ⊠ᵍ g := F.faithful (by simp)

theorem ctrl_id (A : F) (I : Slots) :
    F.ctrl I (fun _ => F.id A) = F.id _ := by simp [ctrl_const]

theorem ctrl_trans (g : I → (A ⟶ᵍ B)) (h : I → (B ⟶ᵍ C)) :
    F.ctrl I g ≫ᵍ F.ctrl I h = F.ctrl I (fun i => g i ≫ᵍ h i) := F.faithful (by simp)

theorem perm_ctrl (e : I ≃ J) (g : J → (A ⟶ᵍ B)) :
    perm e A ≫ᵍ F.ctrl J g = F.ctrl I (fun i => g (e i)) ≫ᵍ perm e B :=
  F.faithful (by simp [perm])

theorem fuse_ctrl (g : I.prod J → (A ⟶ᵍ B)) :
    Win.fuse I J A ≫ᵍ F.ctrl _ g =
    F.ctrl I (fun i => F.ctrl J (fun j => g (i,j))) ≫ᵍ Win.fuse I J B :=
  F.faithful (by simp [Win.fuse]; intros; exact F.eval_ctrl .. )

theorem zip_ctrl (u : I → (A ⟶ᵍ C)) (J : Slots) (B : F) :
    F.ctrl I u ⊠ᵍ F.id _ ≫ᵍ zip I J C B =
    zip I J A B ≫ᵍ F.ctrl _ (fun i => u i.1 ⊠ᵍ F.id _) :=
  F.faithful (by simp [arr,zip]; intros; erw [Copies.eval_ctrl]; simp)

theorem zip_perm (e : I ≃ K) (J : Slots) (A B : F) :
    perm e A ⊠ᵍ F.id _ ≫ᵍ zip K J A B =
    zip I J A B ≫ᵍ perm (e.prodCongr (Equiv.refl _)) _ :=
  F.faithful (by simp [arr,zip,perm]; intros; erw [Copies.eval_perm]; rfl)

theorem zip_swap (I J : Slots) (A B : F) :
    zip I J A B ≫ᵍ index (Equiv.prodComm _ _) (fun _ => F.swap A B) =
    F.swap _ _ ≫ᵍ zip J I B A :=
  F.faithful (by simp [arr,zip,index,ctrl_const,perm]; intros; erw [Copies.eval_perm]; rfl)

theorem zip_assoc (I J K : Slots) (A B C : F) :
    zip I J A B ⊠ᵍ F.id _ ≫ᵍ zip _ K _ C ≫ᵍ
      index (Equiv.prodAssoc _ _ _) (fun _ => F.assoc A B C) =
    F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ zip J K B C ≫ᵍ zip _ _ _ _ := by
  apply F.faithful
  simp [arr,zip,index,perm,ctrl_const]
  intros
  erw [Copies.eval_fuse,Copies.eval_fuse,Copies.eval_perm]
  rfl

/-- The block compatibility diagram, retaining the outer stack. -/
theorem zip_fuse (K I J : Slots) (A B : F) :
    Win.fuse K I A ⊠ᵍ F.id _ ≫ᵍ zip _ J A B =
    F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ zip I J A B ≫ᵍ Win.fuse K _ _ ≫ᵍ
      perm (Equiv.prodAssoc _ _ _).symm _ := by
  apply F.faithful
  simp [arr,zip,perm,Win.fuse]
  intros
  erw [Copies.eval_fuse,Copies.eval_fuse,Copies.eval_perm]
  rfl

def inside (J : Slots) (A B : F) :
    A ▣ arr J B ⟶ᵍ arr J (A ▣ B) :=
  (F.assoc _ _ _)⁻¹ᵍ ≫ᵍ F.swap _ _ ⊠ᵍ F.id _ ≫ᵍ F.assoc _ _ _

theorem zip_eq (I J : Slots) (A B : F) :
    zip I J A B =
    F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ inside J A B ≫ᵍ Win.fuse I J _ := by
  apply F.faithful
  simp [arr,zip,inside,Win.fuse]

/-! ### Removing a spacer -/

omit [Copies F] in
/-- Tensoring zero and fusing, when fusion retains the old label,
acts idempotently and therefore trivially (being isometric). -/
theorem drop {W : Web F} (f : A ▣ B ⟶ᵍ A)
    (hf : ∀ w a b, F.eval f w (F.pack (a,b)) = a)
    (g : B ▣ B ⟶ᵍ B)
    (x : W A) :
    f ▷ᵍ (x ⊗ᵍ 0) = x := by
  have rel : f ⊠ᵍ F.id B ≫ᵍ f = F.assoc _ _ _ ≫ᵍ F.id _ ⊠ᵍ g ≫ᵍ f :=
    F.faithful (by simp only [Frame.forall_pack, Frame.eval_seq, Frame.eval_par, Frame.eval_assoc, Frame.eval_id,hf,implies_true])
  have h := congrArg (fun p => p ▷ᵍ ((x ⊗ᵍ W.o B) ⊗ᵍ W.o B)) rel
  simp [Web.o] at h
  simpa using congrArg (fun t => dist t (f ▷ᵍ (x ⊗ᵍ 0))) h

/-! ### Tensor of arrays -/

variable {W : Web F}

def ten (x : W (arr I A)) (y : W (arr J B)) : W (arr (I.prod J) (A ▣ B)) :=
  zip I J A B ▷ᵍ (x ⊗ᵍ y)

theorem ten_zero : ten (W.o (arr I A)) (W.o (arr J B)) = 0 := by simp [ten, Web.o]

theorem ten_unit (x : W (arr I A)) :
    index (Equiv.prodPUnit _)
      (fun _ => F.unitor _) ▷ᵍ ten x (W.o (arr (.of Unit) F.unit)) = x := by
  rw [ten, ← Web.act_seq]
  refine drop _ ?_
    (zip _ _ _ _ ≫ᵍ index (Equiv.prodPUnit _) (fun _ => F.unitor _)) _
  simp [arr,zip,index,perm,ctrl_const]
  intros
  erw [Copies.eval_fuse,Copies.eval_perm]
  rfl

theorem ten_perm (e : I ≃ K) (x : W (arr I A)) (y : W (arr J B)) :
    ten (perm e A ▷ᵍ x) y =
      perm (e.prodCongr (Equiv.refl _)) _ ▷ᵍ ten x y := by
  simpa [ten] using congrArg (fun g => g ▷ᵍ (x ⊗ᵍ y)) (zip_perm e J A B)

theorem ten_ctrl (u : I → (A ⟶ᵍ C)) (x : W (arr I A)) (y : W (arr J B)) :
    ten (F.ctrl I u ▷ᵍ x) y = F.ctrl (I.prod J) (fun i => u i.1 ⊠ᵍ F.id _) ▷ᵍ ten x y := by
  simpa [ten] using congrArg (fun g => g ▷ᵍ (x ⊗ᵍ y)) (zip_ctrl u J B)

theorem ten_swap (x : W (arr I A)) (y : W (arr J B)) :
    index (Equiv.prodComm _ _) (fun _ => F.swap A B) ▷ᵍ ten x y = ten y x := by
  simpa [ten] using congrArg (fun g => g ▷ᵍ (x ⊗ᵍ y)) (zip_swap I J A B)

theorem ten_assoc (x : W (arr I A)) (y : W (arr J B)) (z : W (arr K C)) :
    index (Equiv.prodAssoc _ _ _) (fun _ => F.assoc A B C) ▷ᵍ ten (ten x y) z =
      ten x (ten y z) := by
  simpa [ten] using congrArg (fun g => g ▷ᵍ ((x ⊗ᵍ y) ⊗ᵍ z)) (zip_assoc I J K A B C)

variable [Lat W]

theorem inf_ten (x x' : W (arr I A)) (y : W (arr J B)) :
    ten (x ⊓ x') y = ten x y ⊓ ten x' y := by
  simp [ten,Lat.inf_ten,Lat.act_inf]

theorem ten_inf (x : W (arr I A)) (y y' : W (arr J B)) :
    ten x (y ⊓ y') = ten x y ⊓ ten x y' := by
  simp [ten,HeckeWeil.G.ten_inf,Lat.act_inf]

theorem ten_shift (x : W (arr I A)) (y : W (arr J B)) (s t : ℝ) :
    ten (shift x s) (shift y t) = shift (ten x y) (s+t) := by
  rw [ten,HeckeWeil.G.ten_shift,Lat.shift_ten,shift_shift,Lat.act_shift]; rfl

theorem ten_anchor (s t : ℝ) :
    ten (anchor s : W (arr I A)) (anchor t : W (arr J B)) = anchor (s+t) := by
  unfold anchor
  rw [ten_shift,ten_zero]

theorem ten_mono {x x' : W (arr I A)} {y y' : W (arr J B)}
    (hx : x ≤ x') (hy : y ≤ y') : ten x y ≤ ten x' y' :=
  le_trans (b:=ten x' y) (by rw [← inf_eq_left, ← inf_ten,inf_eq_left.mpr hx])
    (by rw [← inf_eq_left, ← ten_inf,inf_eq_left.mpr hy])

/-- Box product by intersecting cylinders. -/
def rect (x : W (arr I A)) (y : W (arr J B)) : W (arr (I.prod J) (A ▣ B)) :=
  ten x 0 ⊓ ten 0 y

theorem rect_unit (x : W (arr I A)) (hx : x ≤ anchor 1) :
    index (Equiv.prodPUnit _) (fun _ => F.unitor _) ▷ᵍ
      rect x (anchor 1 : W (arr (.of Unit) F.unit)) = x := by
  rw [rect,Lat.act_inf,ten_unit]
  rw [← anchor_zero (X:=W (arr I A)),ten_anchor,zero_add,act_anchor]
  exact inf_eq_left.mpr hx

theorem rect_perm (e : I ≃ K) (x : W (arr I A)) (y : W (arr J B)) :
    rect (perm e A ▷ᵍ x) y = perm (e.prodCongr (Equiv.refl _)) _ ▷ᵍ rect x y := by
  simp only [rect,Lat.act_inf,← ten_perm,Web.act_zero]

theorem rect_ctrl (u : I → (A ⟶ᵍ C)) (x : W (arr I A)) (y : W (arr J B)) :
    rect (F.ctrl I u ▷ᵍ x) y =
    F.ctrl (I.prod J) (fun i => u i.1 ⊠ᵍ F.id _) ▷ᵍ rect x y := by
  simp only [rect,Lat.act_inf,← ten_ctrl,Web.act_zero]

theorem rect_swap (x : W (arr I A)) (y : W (arr J B)) :
    index (Equiv.prodComm _ _) (fun _ => F.swap A B) ▷ᵍ rect x y = rect y x := by
  rw [rect,rect,Lat.act_inf,ten_swap,ten_swap,inf_comm]

theorem rect_assoc (x : W (arr I A)) (y : W (arr J B)) (z : W (arr K C)) :
    index (Equiv.prodAssoc _ _ _) (fun _ => F.assoc A B C) ▷ᵍ rect (rect x y) z =
      rect x (rect y z) := by
  unfold rect
  rw [inf_ten,ten_inf, Lat.act_inf, Lat.act_inf, ten_assoc, ten_assoc]
  rw [← ten_zero (I:=I) (J:=J) (A:=A) (B:=B),ten_assoc,ten_zero,inf_assoc]

theorem rect_inf (x x' : W (arr I A)) (y y' : W (arr J B)) :
    rect (x ⊓ x') (y ⊓ y') = rect x y ⊓ rect x' y' := by
  rw [rect,inf_ten,ten_inf,inf_inf_inf_comm]
  rfl

variable [Blocks W]

omit [Lat W] [Blocks W] in
theorem ctrl_perm_array (u : J → (A ⟶ᵍ B)) (e : I ≃ J) (x : W (arr I A)) :
    F.ctrl J u ▷ᵍ perm e A ▷ᵍ x =
      perm e B ▷ᵍ F.ctrl I (fun i => u (e i)) ▷ᵍ x := by
  rw [← Web.act_seq,perm_ctrl,Web.act_seq]

theorem ctrl_block (u : K.prod I → (A ⟶ᵍ B)) (x : K → W (arr I A)) :
    F.ctrl _ u ▷ᵍ Win.block K I x =
    Win.block K I (fun k => F.ctrl I (fun i => u (k,i)) ▷ᵍ x k) := by
  rw [Win.block,← Web.act_seq,fuse_ctrl,Web.act_seq,Blocks.ctrl_stack]; rfl

theorem block_inf (x y : K → W (arr I A)) :
    Win.block K I (fun k => x k ⊓ y k) = Win.block K I x ⊓ Win.block K I y := by
  rw [Win.block,Blocks.stack_inf,Lat.act_inf]; rfl

theorem block_zero : Win.block K I (fun _ => W.o (arr I A)) = 0 := by
  simp [Win.block,Web.o]

theorem block_anchor (t : ℝ) :
    Win.block K I (fun _ => (anchor t : W (arr I A))) = anchor t := by
  rw [Win.block]
  unfold anchor
  rw [Blocks.stack_shift,stack_zero,Lat.act_shift,Web.act_zero]

theorem ten_block (x : K → W (arr I A)) (y : W (arr J B)) :
    ten (Win.block K I x) y =
    perm (Equiv.prodAssoc _ _ _).symm _ ▷ᵍ Win.block K _ (fun k => ten (x k) y) := by
  have h := congrArg (fun g => g ▷ᵍ (stack K x ⊗ᵍ y)) (zip_fuse K I J A B)
  simp only [Web.act_seq, Web.act_par, Web.act_id, Blocks.stack_ten] at h
  rw [← ctrl_const,Blocks.ctrl_stack] at h
  exact h

theorem rect_block (x : K → W (arr I A)) (y : W (arr J B)) :
    rect (Win.block K I x) y =
    perm (Equiv.prodAssoc _ _ _).symm _ ▷ᵍ Win.block K _ (fun k => rect (x k) y) := by
  rw [rect,← block_zero (K:=K) (I:=I) (A:=A),ten_block,ten_block,
    ← Lat.act_inf,← block_inf]
  rfl

variable [Windows W]

theorem ten_mix (g : I.GLQ) (x : W (arr I A)) (y : W (arr J B)) :
    ten (mix I g x) y = mix (I.prod J) (Win.outer I J g) (ten x y) := by
  simp only [ten,zip_eq,Web.act_seq]
  rw [← Blocks.mix_ten,← Blocks.mix_act,Windows.mix_fuse]

theorem rect_mix (g : I.GLQ) (x : W (arr I A)) (y : W (arr J B)) :
    rect (mix I g x) y = mix (I.prod J) (Win.outer I J g) (rect x y) := by
  have z : mix I g (W.o (arr I A)) = 0 := by
    simpa using Blocks.mix_const I g (0 : W A)
  rw [rect, rect,Blocks.mix_inf,← ten_mix,← ten_mix,z]

end Wire
end OAI.NumberTheory.BSD.C02.Mosaic
