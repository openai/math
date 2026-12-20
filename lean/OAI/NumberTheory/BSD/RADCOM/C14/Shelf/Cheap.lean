module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Defs
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Cancel
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Register

/-! Closure properties of cheap flags. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Cheap
open Sheet NFlag Arr

variable {W : Coh} [W.Metric] {R : Type} [Fintype R]
  {Z : Sector W R} {v : W.Place} {T err : ℝ}
  {E A B : W.C.Ob} {X f g : W.G.Back.NFlag} {s t : R → W.G.Back.Arr}
  (h : Cheap Z v T err E X A s f)
include h

attribute [wt_fwd] normal tpos sep sep_step register on iso test step

theorem panel (b : W.Register B) : Z.Panel v T B :=
  ⟨⟨h.normal, h.tpos, b⟩, h.even, h.here⟩

variable [W.TensorCompat] [W.Strict] [BackAPI] [Coh.BackLocal]

omit [BackAPI] [Coh.BackLocal] in
theorem pane : Z.Panel v T (A * E) := h.panel (h.register.mul h.sep)

open scoped unitInterval

theorem mix (k : Cheap Z v T err E X A s g) (a : I) :
    Cheap Z v T err E X A s (f.mix g a) := by
  have am := sub_nonneg.mpr a.prop.2
  have fx : X.mix X a = X := by
    rw [mix_eq rfl, ← NFlag.add_smul am a.prop.1, sub_add_cancel, NFlag.one_smul]
  have eq (r) :
      (s r).act (f.mix g a * X) = ((s r).act (f * X)).mix ((s r).act (g * X)) a := by
    rwₒ [← (h.iso r).push.mix, mix_mul, fx]
  refine { h with test := h.test.mix k.test a, step := ?_, fixed := ?_, low := ?_ }
  · intro r
    rwₒ [(push_rr (W.H A) _).mix, (h.iso r).push.mix, h.fixed, k.fixed]
  · intro r
    rw [eq]
    exact (h.step r).mix (k.step r) _
  · simp only [eq]
    refine (h.pane.priceF_mix h.step k.step _).trans ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h.low am)
      (mul_le_mul_of_nonneg_left k.low a.prop.1)) ?_
    rw [← add_mul, sub_add_cancel, one_mul]

theorem act {e : W.C.Back.Arr} (he : e :ₒ A.back ⟶ B.back) (i : e.Iso)
    (on : ∀ r, t r :ₒ W.H (B * E) ⟶ W.H (B * E)) (iso : ∀ r, (t r).Iso)
    (comm : ∀ r, t r ⊚ W.Harr e * (W.H E).id = W.Harr e * (W.H E).id ⊚ s r) :
    Cheap Z v T err E X B t ((W.Harr e).act f) := by
  have b := h.register.of_back he i
  have w : e * E.back.id :ₒ (A * E).back ⟶ (B * E).back := by wt
  have eq (r) {z : W.G.Back.NFlag} (hz : z.host = W.H E) :
      (t r).act ((W.Harr e).act f * z) =
        (W.Harr (e * E.back.id)).act ((s r).act (f * z)) := by
    rwₒ [W.Harr_mul, W.Harr_id, ← act_comp, ← comm, act_comp, act_mul, act_id]
  refine { h with
    register := b, on := on, iso := iso, test := h.test.act he i b.neutral
    fixed := ?_, step := ?_, low := ?_ }
  · intro r
    have hfix := h.fixed r
    rw [rr_eq] at hfix ⊢
    rwₒ [eq, hfix, W.Harr_mul, W.Harr_id, act_mul, act_id]
  · intro r
    rw [eq r h.sep_step.host]
    exact (h.step r).act w (by wt) (b.mul h.sep).bundle
  · simp only [eq _ h.sep_step.host]
    exact (h.pane.priceF_act h.step w (by wt)).le.trans h.low

theorem ll (b : W.Register B) :
    Cheap Z v T err E X (B * A) (fun r => (W.H B).id * s r) (f.ll (W.H B)) := by
  have eq (r) {z : W.G.Back.NFlag} (hz : z.host = W.H E) :
      ((W.H B).id * s r).act (f.ll (W.H B) * z) =
        ((s r).act (f * z)).ll (W.H B) := by
    rwₒ [ll_eq, mul_assoc, act_mul, act_id, ll_eq]
  refine { h with
    register := b.mul h.register, on := fun _ => by wt, iso := fun _ => by wt
    test := h.test.ll b.neutral, fixed := ?_, step := ?_, low := ?_ }
  · intro r
    have hfix := h.fixed r
    rw [rr_eq] at hfix ⊢
    rwₒ [eq, hfix, ll_eq, ll_eq, mul_assoc]
  · intro r
    rw [eq r h.sep_step.host, mul_assoc]
    exact (h.step r).ll b.bundle
  · simp only [eq _ h.sep_step.host, mul_assoc]
    exact (h.pane.priceF_ll h.step b).le.trans h.low

end OAI.NumberTheory.BSD.RADCOM.C14.Cheap
