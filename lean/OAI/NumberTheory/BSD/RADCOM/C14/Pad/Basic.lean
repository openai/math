module
public import OAI.NumberTheory.BSD.RADCOM.C14.Pad.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic
public import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Tensor
import OAI.NumberTheory.HeckeWeil.Information.Law

/-! Pad actions and compatibility. -/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Arr

variable {W : Coh} [W.Metric] {α β γ : Type}

namespace Coh.Book.Enc
variable {B : W.Book} [Laws B] (b : B.Enc α) (c : B.Enc β)

attribute [wt] box_prod Laws.register

@[simp, wt] theorem src_arrow (f : α ≃ β) : (b.arrow c f).src = c.box.back :=
  (b.arrow_on c f).src

@[simp, wt] theorem tgt_arrow (f : α ≃ β) : (b.arrow c f).tgt = b.box.back :=
  (b.arrow_on c f).tgt

end Coh.Book.Enc

namespace C14.Pad
variable {G : Type} (S : Pad W G)

@[wt] theorem sep_eq : S.sep = S.u.box * S.aux := rfl

variable [AddCommGroup G]

@[simp] theorem shear_apply (f : α → G) (a : α × G) :
    shear f a = (a.1, a.2 + f a.1) := rfl

variable [Coh.Book.Enc.Laws S.book]
variable (b : S.book.Enc α) (c : S.book.Enc β)

variable [BackAPI]

/-! ### Typing and group laws for moves -/

@[simp, wt] theorem src_slide (r : G) : (S.slide r).src = S.sep.back := by
  unfold slide
  wt

@[simp, wt] theorem tgt_slide (r : G) : (S.slide r).tgt = S.sep.back := by
  unfold slide
  wt

omit [BackAPI] in
@[simp, wt] theorem iso_slide (r : G) : (S.slide r).Iso := by
  unfold slide
  wt

@[simp, wt] theorem src_move (f) : (S.move b f).src = (b.box * S.sep).back := by
  unfold move
  wt

@[simp, wt] theorem tgt_move (f) : (S.move b f).tgt = (b.box * S.sep).back := by
  unfold move
  wt

omit [BackAPI] in
@[simp, wt] theorem iso_move (f) : (S.move b f).Iso := by
  unfold move
  wt

@[simp] theorem slide_zero : S.slide 0 = S.sep.back.id := by
  rw [slide, show Equiv.addRight (0 : G) = Equiv.refl G by ext; simp,
    S.u.arrow_refl, sep, Ob.back_mul, Ob.id_mul]

omit [BackAPI] in
theorem slide_add (r s : G) : S.slide (r+s) = S.slide r ⊚ S.slide s := by
  have h : Equiv.addRight (r+s) = (Equiv.addRight r).trans (Equiv.addRight s) := by
    ext; simp [add_assoc]
  unfold slide
  rwₒ [h, S.u.arrow_trans S.u S.u, comp_mul_id]

@[simp] theorem move_zero : S.move b (fun _ => 0) = (b.box * S.sep).back.id := by
  have h : shear (fun _ : α => (0 : G)) = Equiv.refl _ := by ext <;> simp
  rw [move, h, (b.prod S.u).arrow_refl, sep, ← mul_assoc, Ob.back_mul (_ * _), Ob.id_mul]
  rfl

theorem move_add (f g) : S.move b (fun a => f a + g a) = S.move b f ⊚ S.move b g := by
  have h : shear (fun a => f a + g a) = (shear f).trans (shear g) := by
    ext <;> simp [add_assoc]
  unfold move
  rwₒ [h, (b.prod S.u).arrow_trans (b.prod S.u), comp_mul_id]

theorem slide_neg (r : G) : S.slide (-r) = (S.slide r).inv :=
  ((S.iso_slide r).inv_eq_of_left (by wt)
    (by rw [← slide_add, neg_add_cancel, slide_zero, src_slide])).symm

theorem move_neg (f) : S.move b (fun a => -f a) = (S.move b f).inv :=
  ((S.iso_move b f).inv_eq_of_left (by wt)
    (by rw [← move_add]; simp)).symm

omit [BackAPI] in
theorem move_const (r : G) : S.move b (fun _ => r) = b.box.back.id * S.slide r := by
  have h : shear (fun _ : α => r) = (Equiv.refl α).prodCongr (Equiv.addRight r) := by ext <;> rfl
  rw [move, slide, h, b.arrow_prod, b.arrow_refl, mul_assoc]

/-- Pull a control back along a permutation. -/
theorem pull_move (e : α ≃ β) (f : β → G) :
    (b.arrow c e * S.sep.back.id) ⊚ S.move c f =
    S.move b (f ∘ e) ⊚ (b.arrow c e * S.sep.back.id) := by
  have h : (e.prodCongr (Equiv.refl G)).trans (shear f) =
      (shear (f ∘ e)).trans (e.prodCongr (Equiv.refl G)) := by ext <;> rfl
  rwₒ [sep, Ob.back_mul, Ob.id_mul, ← mul_assoc, ← S.u.arrow_refl, ← b.arrow_prod,
    move, move, ← comp_mul_id, ← comp_mul_id, ← (b.prod S.u).arrow_trans,
    ← (b.prod S.u).arrow_trans, h]

theorem move_snd (f : β → G) :
    S.move (b.prod c) (fun z => f z.2) = b.box.back.id * S.move c f := by
  have h : (shear (fun z : α × β => f z.2)).trans (Equiv.prodAssoc _ _ _) =
      (Equiv.prodAssoc _ _ _).trans ((Equiv.refl α).prodCongr (shear f)) := by
    ext <;> rfl
  have e := congrArg (((b.prod c).prod S.u).arrow (b.prod (c.prod S.u))) h
  rw [((b.prod c).prod S.u).arrow_trans ((b.prod c).prod S.u),
    ((b.prod c).prod S.u).arrow_trans (b.prod (c.prod S.u)), b.arrow_prodAssoc] at e
  rw [comp_id, id_comp, b.arrow_prod, b.arrow_refl] at e
  · rw [move, move, e, mul_assoc]
  all_goals wt

/-! ### Shift on generic fiber -/

@[simp, wt] theorem src_shift (f) : (S.shift b f).src = W.H (b.box * S.sep) := by
  unfold shift
  wt

@[simp, wt] theorem tgt_shift (f) : (S.shift b f).tgt = W.H (b.box * S.sep) := by
  unfold shift
  wt

@[simp, wt] theorem iso_shift (f) : (S.shift b f).Iso := by
  unfold shift
  wt

@[simp] theorem shift_zero : S.shift b (fun _ => 0) = (W.H (b.box * S.sep)).id := by
  rw [shift, move_zero, W.Harr_id]

theorem shift_add (f g) : S.shift b (fun a => f a + g a) = S.shift b f ⊚ S.shift b g := by
  rwₒ [shift, shift, shift, move_add, W.Harr_comp]

theorem shift_neg (f) : S.shift b (fun a => -f a) = (S.shift b f).inv :=
  ((S.iso_shift b f).inv_eq_of_left (by wt)
    (by rw [← shift_add]; simp)).symm

variable [W.Strict]

theorem shift_const (r : G) :
    S.shift b (fun _ => r) = (W.H b.box).id * W.Harr (S.slide r) := by
  rw [shift, move_const, W.Harr_mul, W.Harr_id]

theorem shift_snd (f : β → G) :
    S.shift (b.prod c) (fun z => f z.2) = (W.H b.box).id * S.shift c f := by
  rw [shift, shift, move_snd, W.Harr_mul, W.Harr_id]

theorem pull_shift (e : α ≃ β) (f : β → G) :
    (W.Harr (b.arrow c e) * (W.H S.sep).id) ⊚ S.shift c f =
    S.shift b (f ∘ e) ⊚ (W.Harr (b.arrow c e) * (W.H S.sep).id) := by
  rwₒ [shift, shift, ← W.Harr_id, ← W.Harr_mul, ← W.Harr_comp, pull_move, W.Harr_comp]

open OAI.NumberTheory.HeckeWeil.Information

theorem shift_read (f) {r : α → β} (hr : Uniform r) :
    (S.shift b f).act ((b.read r).rr (W.H S.sep)) = (b.read r).rr (W.H S.sep) := by
  have := (b.prod S.u).finite
  have := (b.prod S.u).nonempty
  have h := hr.comp (uniform_fst α G)
  have e : (b.read r).rr (W.H S.sep) =
      (b.prod S.u).read (fun z => r z.1) * (W.H S.aux).anchor 0 := by
    rw [b.read_fst S.u hr, NFlag.rr_eq, NFlag.rr_eq, mul_assoc,
      NFlag.anchor_mul_anchor, add_zero, sep, W.H_mul]
  rwₒ [e, shift, move, W.Harr_mul, W.Harr_id, NFlag.act_mul, act_id,
    (b.prod S.u).act_read _ _ h]
  rfl

end C14.Pad
end OAI.NumberTheory.BSD.RADCOM
