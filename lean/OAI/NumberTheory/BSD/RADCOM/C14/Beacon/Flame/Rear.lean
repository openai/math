module

public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Family

/-!
# Pad action with the control on the right

Crossing rules: on X * sep * Y use a control from X or from Y.
They commute since moving Y in front of sep brings both to controls
from X * Y.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Pad
open Sheet Sheet.Arr Beacon

variable {W : Coh} [W.Metric] {G α β : Type} [AddCommGroup G]
  (S : Pad W G) (a : S.book.Enc α) (b : S.book.Enc β)

def rear (g : β → G) : W.G.Back.Arr :=
  (W.H b.box).swap (W.H S.sep) ⊚ S.shift b g ⊚ (W.H S.sep).swap (W.H b.box)

/-- Move the second box to the front pair, exposing the joint shift. -/
def cross : W.G.Back.Arr :=
  (W.H a.box).id * (W.H S.sep).swap (W.H b.box)

variable [BackAPI] [W.Strict]

section
omit [AddCommGroup G]

@[wt] theorem src_cross :
    (S.cross a b).src = W.H a.box * W.H S.sep * W.H b.box := by
  unfold cross; wt

@[wt] theorem tgt_cross :
    (S.cross a b).tgt = W.H a.box * W.H b.box * W.H S.sep := by
  unfold cross; wt

omit [BackAPI] [W.Strict] in
@[wt] theorem iso_cross : (S.cross a b).Iso := by
  unfold cross; wt

end

@[wt] theorem src_rear (g) :
    (S.rear b g).src = W.H S.sep * W.H b.box := by
  unfold rear; wt

@[wt] theorem tgt_rear (g) :
    (S.rear b g).tgt = W.H S.sep * W.H b.box := by
  unfold rear; wt

variable [Coh.Book.Enc.Laws S.book]

@[wt] theorem iso_rear (g) : (S.rear b g).Iso := by
  unfold rear; wt

theorem swap_rear (g) :
    (W.H S.sep).swap (W.H b.box) ⊚ S.rear b g =
      S.shift b g ⊚ (W.H S.sep).swap (W.H b.box) := by
  rwₒ [rear, ← comp_assoc, Ob.swap_swap, id_comp]

theorem cross_rear (g) :
    S.cross a b ⊚ (W.H a.box).id * S.rear b g =
      S.shift (a.prod b) (fun p => g p.2) ⊚ S.cross a b := by
  rwₒ [cross, ← id_mul_comp, swap_rear, id_mul_comp, shift_snd]

theorem cross_front (f) :
    S.cross a b ⊚ S.shift a f * (W.H b.box).id =
      S.shift (a.prod b) (fun p => f p.1) ⊚ S.cross a b := by
  have pull := S.pull_shift (b.prod a) (a.prod b) (Equiv.prodComm _ _) (fun p => f p.1)
  rw [b.arrow_prodComm, W.Harr_swap,
    show ((fun p => f p.1) ∘ Equiv.prodComm β α) = fun p => f p.2 from rfl,
    S.shift_snd] at pull
  have m : ((W.H a.box).swap (W.H b.box) * (W.H S.sep).id).Iso := by wt
  apply m.mono.cancel (by wt) (by wt)
  rw [← comp_assoc, cross, ← Ob.swap_mul_left, ← comp_assoc _ (S.shift _ _),
    pull, comp_assoc, ← Ob.swap_mul_left]
  exact Ob.swap_nat_on (by wt) (by wt)

theorem rear_comm (f g) :
    S.shift a f * (W.H b.box).id ⊚ (W.H a.box).id * S.rear b g =
      (W.H a.box).id * S.rear b g ⊚ S.shift a f * (W.H b.box).id := by
  apply (S.iso_cross a b).mono.cancel (by wt) (by wt)
  rw [← comp_assoc, cross_front, comp_assoc, cross_rear, ← comp_assoc, ← shift_add]
  symm
  rw [← comp_assoc, cross_rear, comp_assoc, cross_front, ← comp_assoc, ← shift_add]
  simp_rw [add_comm (g _) (f _)]

open NFlag

variable {x y z : Fl W}

theorem swap_act_rear (hx : x.host = W.H S.sep * W.H b.box) (g) :
    ((W.H S.sep).swap (W.H b.box)).act ((S.rear b g).act x) =
      (S.shift b g).act (((W.H S.sep).swap (W.H b.box)).act x) := by
  rwₒ [← act_comp, swap_rear, act_comp]

theorem d₂_rear (hx : x.host = W.H S.sep) (hy : y.host = W.H b.box) (g) :
    (x*y).d₂ ((S.rear b g).act (x*y)) = (y*x).d₂ ((S.shift b g).act (y*x)) := by
  rwₒ [← ((W.H S.sep).iso_swap (W.H b.box)).push.d₂, swap_act_rear, act_swap]

theorem rear_fixed (hy : y.host = W.H b.box)
    {g} (h : (S.shift b g).act (y.rr (W.H S.sep)) = y.rr (W.H S.sep)) :
    (S.rear b g).act (y.ll (W.H S.sep)) = y.ll (W.H S.sep) := by
  apply ((W.H S.sep).iso_swap (W.H b.box)).push.inj (by wt) (by wt)
  rwₒ [swap_act_rear, ll_eq, act_swap, ← rr_eq, h]

omit [AddCommGroup G] [Coh.Book.Enc.Laws S.book] in
theorem act_cross (hx : x.host = W.H a.box) (hy : y.host = W.H S.sep)
    (hz : z.host = W.H b.box) :
    (S.cross a b).act (x*y*z) = x*z*y := by
  rwₒ [cross, mul_assoc, act_mul, act_id, act_swap, mul_assoc]

theorem act_cross_rear (hx : x.host = W.H a.box * W.H S.sep * W.H b.box) (g) :
    (S.cross a b).act (((W.H a.box).id * S.rear b g).act x) =
      (S.shift (a.prod b) (fun p => g p.2)).act ((S.cross a b).act x) := by
  rwₒ [← act_comp, cross_rear, act_comp]

theorem act_cross_front (hx : x.host = W.H a.box * W.H S.sep)
    (hz : z.host = W.H b.box) (f) :
    (S.cross a b).act ((S.shift a f).act x * z) =
      (S.shift (a.prod b) (fun p => f p.1)).act ((S.cross a b).act (x*z)) := by
  symm
  rwₒ [← act_comp, ← cross_front, act_comp, act_mul, act_id]

theorem test_rear (hx : W.TestF (S.sep * b.box) x) (g) :
    W.TestF (S.sep * b.box) ((S.rear b g).act x) := by
  rwₒ [rear, shift, ← W.Harr_swap, ← W.Harr_swap, ← W.Harr_comp, ← W.Harr_comp]
  exact hx.aut (by wt) (by wt)

end OAI.NumberTheory.BSD.RADCOM.C14.Pad
