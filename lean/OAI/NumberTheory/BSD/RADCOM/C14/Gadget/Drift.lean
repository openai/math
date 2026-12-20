module
public import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Torch

/-! Motion under the final letter permutation. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open OAI.NumberTheory.ShaFiniteness Sheet NFlag Arr

namespace Drift
variable {W : Coh} [W.Metric] {B : W.Book} {α β γ : Type}
    (A : W.C.Ob) (b : B.Enc α)

/-- With a spectator, pullback of a flag. -/
def act (e : Equiv.Perm α) (x : W.G.Back.NFlag) : W.G.Back.NFlag :=
  ((W.H A).id * W.Harr (b.arrow b e)).act x

def drift (x : W.G.Back.NFlag) (e : Equiv.Perm α) : ℝ :=
  (act A b e x).d₁ x

variable [W.Strict] [BackAPI] [Coh.Book.Enc.Laws B]
    {A b} {x y : W.G.Back.NFlag}

theorem refl (hx : x.host = W.H (A * b.box)) : act A b (Equiv.refl _) x = x := by
  rwₒ [act, b.arrow_refl, W.Harr_id, ← Ob.id_mul, act_id]

theorem trans (hx : x.host = W.H (A * b.box)) (e f) :
    act A b (e.trans f) x = act A b e (act A b f x) := by
  unfold act
  rwₒ [b.arrow_trans b, W.Harr_comp, id_mul_comp, act_comp]

@[wt] theorem host (e) : (act A b e x).host = W.H (A * b.box) := by unfold act; wt

theorem dist (hx : x.host = W.H (A * b.box)) (hy : y.host = W.H (A * b.box)) (e) :
    (act A b e x).d₁ (act A b e y) = x.d₁ y := by
  have i : ((W.H A).id * W.Harr (b.arrow b e)).Iso := by wt
  exact i.push.d₁ (by wt) (by wt)

theorem drift_sub (hx : x.host = W.H (A * b.box)) (e f) :
    drift A b x (f.symm.trans e) = (act A b e x).d₁ (act A b f x) := by
  unfold drift
  rwₒ [trans hx, ← dist (A := A) (b := b) _ _ f,
    ← trans, f.self_trans_symm, refl]

theorem drift_conj (hx : x.host = W.H (A * b.box)) (e f) (hf : act A b f x = x) :
    drift A b x (e.symm.trans (f.trans e)) ≤ 2 * drift A b x e := by
  rw [drift_sub hx, trans hx, two_mul]
  refine (d₁_triangle (y := act A b f x) (by wt) (by wt)).trans ?_
  rwₒ [dist, hf, d₁_comm (x := x)]
  exact le_rfl

theorem drift_extend (hx : x.host = W.H (A * b.box)) (c : B.Enc β) (e) :
    drift A (b.prod c) (x.rr (W.H c.box)) (e.prodCongr (Equiv.refl _)) =
      drift A b x e := by
  have h : 0 < ((W.H c.box).anchor 0).host.rk := by
    rw [host_anchor, W.rk_H]; exact c.register.pos
  unfold drift act
  rwₒ [b.arrow_prod, c.arrow_refl, W.Harr_mul, W.Harr_id, ← mul_assoc, rr_eq,
      act_mul, act_id, d₁_mul_right _ h]

theorem fix (hx : x.host = W.H (A * b.box)) (c : B.Enc β) (d : B.Enc γ)
    (e : Equiv.Perm (β × γ)) :
    let z := (x.rr (W.H c.box)).rr (W.H d.box)
    let a := Equiv.prodAssoc α β γ
    act A ((b.prod c).prod d) (a.trans (((Equiv.refl _).prodCongr e).trans a.symm)) z = z := by
  dsimp only
  have inv_id (X : W.C.Back.Ob) : X.id.inv = X.id :=
    (Ob.iso_id _).inv_eq_of_right rfl (by simp)
  let b₁ := (b.prod c).prod d
  let b₂ := b.prod (c.prod d)
  unfold act
  rwₒ [b₁.arrow_trans b₂, b₂.arrow_trans b₂, b₁.arrow_symm b₂,
    b.arrow_prodAssoc, id_comp, inv_id, comp_id, b.arrow_prod, b.arrow_refl,
    W.Harr_mul, W.Harr_id, ← mul_assoc, ← Ob.id_mul,
    rr_eq, rr_eq, mul_assoc, anchor_mul_anchor, act_mul, act_id]
  have i : (W.Harr ((c.prod d).arrow (c.prod d) e)).Iso := by wt
  rwₒ [i.push.anchor]
  congr 2
  wt

end Drift

namespace Gadget
open Drift

variable {W : Coh} [W.Metric] {p : Param} {G α : Type} [AddCommGroup G]
  (g : Gadget W p G) [W.Strict] [BackAPI] [Coh.Book.Enc.Laws g.book]

theorem drift_slideDial (A : W.C.Ob) {f : W.G.Back.NFlag}
    (hf : f.host = W.H (A * g.pkt.box)) (i j : Index p)
    (c : g.book.Enc α) (d : α → ℤ) :
    drift A (g.word.prod c) ((f.rr (W.H g.z.box)).rr (W.H c.box))
        (slideDial G (bits i - bits j) d) ≤
      2 * (g.torch.spark A i f).d₁ (g.torch.spark A j f) := by
  have h : (f.rr (W.H g.z.box)).host = W.H (A * g.word.box) := by wt
  refine (drift_conj (by wt) _ _ (Drift.fix (b := g.pkt) hf g.z c (turn p d))).trans ?_
  rw [drift_extend h, kick_sub, drift_sub h]
  exact le_rfl

end Gadget
end OAI.NumberTheory.BSD.RADCOM.C14
