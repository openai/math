module

public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Motion
public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Cancel

/-!
# Cheap flags for packet-controlled shifts

Extend to extra letters or pull back by permutations; a criterion to
reduce to a simpler shift on one letter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Gadget
open Sheet OAI.NumberTheory.ShaFiniteness NFlag Arr

variable {W : Coh} [W.Metric] {p : Param} {G R α β : Type}
  [AddCommGroup G] [Fintype R]

structure Ticket (g : Gadget W p G) (Z : Sector W R) (v : W.Place) (err : ℝ)
    (A : W.C.Ob) (b : g.book.Enc α) (ctrl : R → α → G) (f : W.G.Back.NFlag) : Prop where
  reg : W.Register A
  cheap : Cheap Z v p.T err g.sep g.flag (A * b.box)
    (fun r => (W.H A).id * g.shift b (ctrl r)) f

namespace Ticket

variable {g : Gadget W p G} {Z : Sector W R} {v : W.Place} {err : ℝ} {A : W.C.Ob}
  {b : g.book.Enc α} {ctrl : R → α → G} {f : W.G.Back.NFlag}
variable [W.Strict] [BackAPI] [Coh.Book.Enc.Laws g.book]

attribute [wt_fwd] reg cheap

private theorem extend_comm (x : W.G.Back.Ob) (b : g.book.Enc α)
    (c : g.book.Enc β) (w : α → G) :
    x.id * g.shift (b.prod c) (fun z => w z.1) ⊚
        (W.H c.box).swap (x * W.H b.box) * (W.H g.sep).id =
    (W.H c.box).swap (x * W.H b.box) * (W.H g.sep).id ⊚
        (W.H c.box).id * (x.id * g.shift b w) := by
  have k := g.pull_shift (b.prod c) (c.prod b) (Equiv.prodComm ..) (fun z => w z.2)
  rw [b.arrow_prodComm, W.Harr_swap, g.shift_snd,
    show (fun z => w z.2) ∘ (Equiv.prodComm α β) = (fun z => w z.1) from rfl] at k
  rwₒ [Ob.swap_mul_right, comp_mul_id, mul_assoc x.id, ← comp_assoc, ← id_mul_comp,
    ← k, id_mul_comp, comp_assoc, comp_assoc]
  congr 1
  rwₒ [← mul_assoc, ← Ob.id_mul, mul_assoc ((W.H c.box).swap x),
    ← Ob.id_mul, ← mul_assoc (W.H c.box).id, ← Ob.id_mul,
    ← comp_mul_comp, ← comp_mul_comp, id_comp, comp_id, comp_id, id_comp]

variable [W.TensorCompat] [Coh.BackLocal]

theorem extend (h : g.Ticket Z v err A b ctrl f) (c : g.book.Enc β) :
    g.Ticket Z v err A (b.prod c) (fun r z => ctrl r z.1) (f.rr (W.H c.box)) := by
  refine ⟨h.reg, ?_⟩
  have e : f.rr (W.H c.box) =
      (W.Harr (c.box.back.swap (A * b.box).back)).act (f.ll (W.H c.box)) := by
    rwₒ [W.Harr_swap, ll_eq, act_swap, rr_eq]
  rw [e]
  refine (h.cheap.ll c.register).act (by wt) (by wt)
    (fun _ => by wt) (fun _ => by wt) (fun r => ?_)
  rw [W.Harr_swap, W.H_mul]
  exact extend_comm _ b c (ctrl r)

theorem pull (h : g.Ticket Z v err A b ctrl f) (e : Equiv.Perm α) :
    g.Ticket Z v err A b (fun r => ctrl r ∘ e)
      (((W.H A).id * W.Harr (b.arrow b e)).act f) := by
  refine ⟨h.reg, ?_⟩
  have k : (W.H A).id * W.Harr (b.arrow b e) = W.Harr (A.back.id * b.arrow b e) := by
    rw [W.Harr_mul, W.Harr_id]
  rw [k]
  refine h.cheap.act (by wt) (by wt) (fun _ => by wt) (fun _ => by wt)
    (fun r => ?_)
  rwₒ [← k, mul_assoc, ← id_mul_comp, ← g.pull_shift, id_mul_comp]

open scoped BigOperators

/-- Ticket on pair of boxes. Redeem on second box if first can absorb the
difference in controls. The ticket flag must also nearly come from
the spectator and first box alone. -/
theorem redeem (b : g.book.Enc α) (c : g.book.Enc β)
    {q : R → α × β → G} (t : R → β → G) (d : R → α × β → G)
    (eq : ∀ r z, q r z = t r z.2 + d r z)
    (h : g.Ticket Z v err A (b.prod c) q f)
    (hx : g.X ≤ (W.H g.sep).full) {δ ε : ℝ} {f₀ m : W.G.Back.NFlag}
    (test : W.TestF (A * b.box) f₀)
    (df : f.d₁ (f₀.rr (W.H c.box)) ≤ δ)
    (tm : W.TestF b.box m) (mark : g.Mark (b.prod c) (m.rr (W.H c.box)))
    (motion : ∀ r, g.motion (b.prod c) (m.rr (W.H c.box)) (d r) ≤ ε) :
    Z.price v p.T (c.box * g.sep) (fun r => g.out c (t r)) ≤
      err + (δ + ε) + 2 * W.fee p.T g.sep g.X := by
  have k := h.cheap
  rw [Coh.Book.Enc.box_prod, ← mul_assoc] at k
  have ce := c.register.mul k.sep
  let y r := (g.shift c (t r)).act (g.flag.ll (W.H c.box))
  have hu := k.sep_step.ll c.register.bundle
  have hy r : W.StepF (c.box * g.sep) (y r) := by
    unfold y Pad.shift
    exact hu.act (by wt) (by wt) ce.bundle
  have cost r : W.feeF p.T (c.box * g.sep) (y r) = W.fee p.T g.sep g.X := by
    unfold y Pad.shift
    rw [hu.feeF_act (by wt) (by wt), k.sep_step.feeF_ll c.register,
      flag, k.sep.neutral.feeF_indic hx]
  have delta : W.deltaF p.T (c.box * g.sep) y = W.fee p.T g.sep g.X := by
    have := k.even.nonempty
    simp [Coh.deltaF, cost]
  have ind r : (W.H (c.box * g.sep)).indic (g.out c (t r)) = y r := by
    unfold y flag out
    rwₒ [(push_ll _ _).indic rfl, NC.val_rect, NC.val_top, val_nc hx,
      (g.iso_shift c _).act_indic, g.tgt_shift]
  have bd (r) : g.out c (t r) ≤ (W.H (c.box * g.sep)).full := by unfold out; wt
  rw [← (k.panel ce).priceF_indic bd, funext ind, ← delta]
  have mr : (m.ll (W.H A)).rr (W.H c.box) = (W.H A).anchor 0 * m.rr (W.H c.box) := by
    rw [ll_eq, rr_eq, rr_eq, mul_assoc]
  refine k.cancel (h.reg.mul b.register) c.register hy test (tm.ll h.reg.neutral) ?_ df ?_
  · intro r
    have mf := mark.fixed (q r)
    rw [rr_eq] at mf
    rwₒ [mr, rr_eq, mul_assoc, act_mul, act_id, mf]
  · intro r
    have target :
        (g.shift (b.prod c) (fun z => t r z.2)).act (m.rr (W.H c.box) * g.flag)
        = m * y r := by
      unfold y
      rwₒ [g.shift_snd, rr_eq, ll_eq, mul_assoc, act_mul, act_id]
    have ha : 0 < ((W.H A).anchor 0).host.rk := by
      rw [host_anchor, W.rk_H]
      exact h.reg.pos
    rwₒ [mr, mul_assoc, act_mul, act_id, ll_eq, mul_assoc, ← target,
      d₁_mul_left ha, funext (eq r), motion_comp]
    exact motion r

end Ticket
end OAI.NumberTheory.BSD.RADCOM.C14.Gadget
