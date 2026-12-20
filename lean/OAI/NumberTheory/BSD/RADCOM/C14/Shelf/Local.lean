module

public import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Cheap

/-! Finite local ingredients for the collision shelf. -/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Arr

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {R : Type} [Fintype R] {v : W.Place}
  {A B : W.C.Ob} {L : Lodge W R} {T err : ℝ}

namespace Lodge
namespace Good
variable [AddCommGroup R] (l : L.Good v)
include l

omit [W.Metric] in
theorem at_on (A : W.C.Ob) (r) :
    L.atShift A r :ₒ W.H (A * L.pkt * L.sep) ⟶ W.H (A * L.pkt * L.sep) := by
  have := l.on r
  unfold atShift shift
  wt

omit [W.Metric] [W.Strict] in
theorem at_iso (A : W.C.Ob) (r) : (L.atShift A r).Iso := by
  have := l.iso r
  unfold atShift shift
  wt

theorem ok [W.TensorCompat] (hn : v.Normal) (hT : 0 < T)
    {f : W.G.Back.NFlag} (a : W.Register A) (tf : W.TestF (A * L.pkt) f)
    (fixed : ∀ r, (L.atShift A r).act (f.rr (W.H L.sep)) = f.rr (W.H L.sep))
    (low : L.due v T A f ≤ err) : L.OK v T err A f := by
  have sx := l.regular.step_indic
  refine ⟨a, hn, hT, l.even, l.here, l.sep, sx, a.mul l.pkt, l.at_on A,
    l.at_iso A, tf, fixed, fun r => ?_, low⟩
  have e : L.atShift A r = W.Harr (A.back.id * L.g r) := by
    rw [W.Harr_mul, W.Harr_id]
    rfl
  rw [e]
  have := l.on r
  have := l.iso r
  exact (tf.toStepF.mul sx).act (by wt) (by wt) ((a.mul l.pkt).mul l.sep).bundle

end Good

namespace OK
open scoped unitInterval

variable [W.TensorCompat] [Coh.BackLocal] {f g : W.G.Back.NFlag} (h : L.OK v T err A f)
include h

theorem mix (k : L.OK v T err A g) (u : I) :
    L.OK v T err A (f.mix g u) := ⟨h.register, h.cheap.mix k.cheap u⟩

theorem ll (b : W.Register B) :
    L.OK v T err (B * A) (f.ll (W.H B)) := by
  refine ⟨b.mul h.register, ?_⟩
  unfold atShift
  simpa only [atShift, W.H_mul, Ob.id_mul, mul_assoc] using h.cheap.ll b

theorem act [AddCommGroup R] (l : L.Good v) {u : W.C.Back.Arr}
    (on : u :ₒ A.back ⟶ B.back) (i : u.Iso) :
    L.OK v T err B ((W.Harr (u * L.pkt.back.id)).act f) := by
  refine ⟨h.register.of_back on i,
    h.cheap.act (by wt) (by wt) (l.at_on _) (l.at_iso _) ?_⟩
  intro r
  have := l.on r
  unfold atShift shift
  rwₒ [W.Harr_mul, W.Harr_id, mul_assoc, ← Ob.id_mul, ← comp_mul_comp,
    id_comp, comp_id, ← comp_mul_comp, comp_id, id_comp]

end OK
end Lodge

namespace Offer

variable {rel : Setoid R} {x y : R → W.G.Back.NFlag}

omit [W.Strict] [Fintype R] in
theorem smul (h : Offer rel A x) (t : ℝ) : Offer rel A (fun r => t • x r) :=
  ⟨h.register, fun r => (h.test r).smul _, fun p => by rw [h.invariant p]⟩

omit [Fintype R] in
theorem tensor [W.TensorCompat] (h : Offer rel A x) (k : Offer rel B y) :
    Offer rel (A * B) (fun r => x r * y r) :=
  ⟨h.register.mul k.register, fun r => (h.test r).mul (k.test r),
    fun p => by rw [h.invariant p, k.invariant p]⟩

omit [W.Strict] [Fintype R] in
theorem anchor (a : W.Register A) (t : ℝ) :
    Offer rel A (fun _ => (W.H A).anchor t) :=
  ⟨a, fun _ => a.neutral.test_anchor _, fun _ => rfl⟩

end Offer

namespace Price.Good
open NFlag Lodge
variable [AddCommGroup R] [W.TensorCompat]
  (l : L.Good v) {P : Price W R} (h : P.Good L.rel)
include l h

theorem fixed {x : R → W.G.Back.NFlag} (ox : Offer L.rel (A * L.pkt) x) (s : R)
    (fx : ∀ r, (L.atShift A s).act ((x r).rr (W.H L.sep)) = (x r).rr (W.H L.sep)) :
    let z := (P.eval (A * L.pkt) x).rr (W.H L.sep)
    (L.atShift (P.aux * A) s).act z = z := by
  have eq : L.atShift A s = W.Harr (A.back.id * L.g s) := by
    rw [W.Harr_mul, W.Harr_id]; rfl
  have eq' : L.atShift (P.aux * A) s = (W.H P.aux).id * W.Harr (A.back.id * L.g s) := by
    rw [← eq, atShift, atShift, W.H_mul, Ob.id_mul, mul_assoc]
  have o := ox.tensor (Offer.anchor l.sep 0)
  have := l.on s
  have := l.iso s
  simp only [eq, rr_eq] at fx
  dsimp only
  rwₒ [eq', rr_eq, ← h.tensor ox l.sep (l.sep.neutral.test_anchor 0), ← h.act o o.register,
    show (fun r => (W.Harr (A.back.id * L.g s)).act (x r * (W.H L.sep).anchor 0)) =
      (fun r => x r * (W.H L.sep).anchor 0) from funext fx]

theorem ok_tagged (hn : v.Normal) (hT : 0 < T)
    {p : OAI.NumberTheory.ShaFiniteness.Param} {ρ : ℝ} {tag : R → W.G.Back.NFlag}
    (t : L.Tags p ρ tag) {x : R → W.G.Back.NFlag} (ox : Offer L.rel A x) (c a : ℝ) :
    let f := a • P.eval (A * L.pkt) (fun r => x r * (c • tag r))
    L.due v T (P.aux * A) f ≤ err → L.OK v T err (P.aux * A) f := by
  dsimp only
  have off := ox.tensor (t.toOffer.smul c)
  have tf := h.test off
  refine l.ok hn hT (h.register.mul ox.register) (by rw [mul_assoc]; exact tf.smul _) ?_
  intro s
  have := l.at_on (P.aux * A) s
  rwₒ [(push_rr (W.H (P.aux * (A * L.pkt))) _).smul,
    (l.at_iso _ s).push.smul]
  rw [h.fixed l off s]
  intro r
  have sg : L.shift s :ₒ W.H (L.pkt * L.sep) ⟶ W.H (L.pkt * L.sep) := W.Harr_on (l.on s)
  have si : (L.shift s).Iso := W.iso_Harr (l.iso s)
  have := ox.test r
  have := t.test r
  rwₒ [rr_eq, mul_assoc, ← rr_eq, (push_rr (W.H L.pkt) _).smul,
    atShift, act_mul, act_id, si.push.smul, t.fixed]

end Price.Good
end OAI.NumberTheory.BSD.RADCOM.C14
