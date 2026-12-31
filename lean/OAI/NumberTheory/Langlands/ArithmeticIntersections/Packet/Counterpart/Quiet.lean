module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Pane.Drift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Counterpart.Rig
import OAI.NumberTheory.Langlands.Obs.Metric

/-!
# Spans in windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Counterpart
open Filter
open scoped Ac Topology

variable {S : RankPP Mat}
variable {K : WordKit} {X Y H : Word} {a : Mat} {M : Mill}

theorem Mill.Close.specialize (w : S.Window) {x y : M.α → S.pred a} (h : M.Close x y) :
    M.Close (fun i => w.sp (x i)) (fun i => w.sp (y i)) :=
  h.of_scale w.nonneg (.of_forall fun _ => w.dist_sp_le ..)

theorem meet_loss (w : S.Window) (x y : S.pred a) {z} (le : z ≤ w.sp y) :
    dist (w.sp (x ⊓ y)) (w.sp x ⊓ w.sp y) ≤ dist (w.sp x ⊔ z) ⊤ := by
  rw [w.dst.dist_eq, w.dst.len.dist_of_le (w.sp_inf_le ..),
    w.dst.dist_eq, w.dst.len.dist_of_le le_top]
  have b := w.dst.len.sup_add_inf (w.sp x) (w.sp y)
  have c := w.dst.mono (sup_le_sup_left le (w.sp x))
  have d := w.dst.mono (le_top (a := w.sp (x ⊔ y)))
  rw [w.len] at d ⊢
  rw [w.len, w.len] at b
  linarith only [b, c, d, congrArg (fun t => w.scale * t) (S.len.sup_add_inf x y)]

variable {g : K.Height} (W : Pane g)

namespace Arm
variable (u : Arm K M X Y H) (D : M.α → (K.sys H).pred Mat.one)

structure Quiet : Prop where
  rate : u.Rate
  fit : u.raw.Fit D
  flat : ∀ᶠ i in M.l, g H (D i) = 0 ∧ g H (u.raw.hem i) = 0
  drift : ∀ᶠ i in M.l, ∀ {a : Mat} (x : (W.w X).dst.pred a), W.drift u.f u.g x (u.aux i) = 0

namespace Quiet

variable {u D W} (q : u.Quiet W D)
include q

theorem sp_amp (x : (K.sys X).pred a) : ∀ᶠ i in M.l,
    (W.w H).sp (u.raw.amp x i) = (u.win W).amp ((W.w X).sp x) i := by
  filter_upwards [q.drift] with i hd
  simp only [Sleeve.amp, raw, win, W.ext_sp, ← sp_rep]
  apply sup_of_inf
  have e := sub_eq_zero.mp (hd ((W.w X).sp x))
  rw [← W.ext_len u.f, W.ext_sp, (W.w H).len, K.len_cyl] at e
  rw [indep _ _ u.sep, sp_rep, ← mul_assoc]
  exact e

theorem sp_hem : ∀ᶠ i in M.l, (W.w H).sp (u.raw.hem i) = (u.win W).hem i := by
  simpa only [Sleeve.amp, rep_one] using! q.sp_amp u.base

theorem win_fit : (u.win W).Fit (fun i => (W.w H).sp (D i)) where
  dense := by
    have d := q.fit.dense.specialize (W.w H)
    simp only [(W.w H).sp_top] at d
    refine (.trans (.of_ev ?_) d)
    filter_upwards [q.sp_hem, q.flat] with i e h
    rw [W.flat_sup h.1 h.2, e]
  pass := by
    filter_upwards [q.drift, q.rate] with i hd er
    intro a x
    have e := (W.w H).dst.len.sup_add_inf (W.extCyl u.f x) (W.post u.g a (u.aux i))
    rw [sub_eq_zero.mp (hd x), W.ext_len] at e
    simp only [Pane.post] at e
    simp only [Sleeve.amp, win, ← er]
    linarith only [e]

omit q in theorem sp_le {x : (K.sys X).pred a} (hx : rep a u.raw.base ≤ x) :
    rep a (u.win W).base ≤ (W.w X).sp x :=
  (sp_rep (W.w X) u.raw.base).symm.trans_le ((W.w X).mono hx)

theorem sp_grab {x : (K.sys X).pred a} (hx : rep a u.raw.base ≤ x) :
    M.Close (fun i => (W.w H).sp (u.raw.grab D x i))
      ((u.win W).grab (fun i => (W.w H).sp (D i)) ((W.w X).sp x)) := by
  apply (q.win_fit.dense.replicate a).of_bound
  filter_upwards [q.sp_amp x] with i e
  rw [rep_top, rep_sup, Sleeve.grab, Sleeve.grab, ← e, ← sp_rep]
  exact meet_loss _ _ _ (e.symm ▸ (u.win W).hem_le (sp_le hx) _)

theorem post_mark (k : W.I) :
    let d := fun i => (W.w H).sp (D i)
    let L := u.win W
    ∀ᶠ i in M.l, L.grab d (W.mark X k ⊔ L.base) i =
      (d i ⊓ W.mark H k) ⊔ L.grab d L.base i := by
  dsimp
  filter_upwards [q.flat, q.sp_hem] with i hf e
  have a : (u.win W).amp (W.mark X k ⊔ (u.win W).base) i =
      W.mark H k ⊔ (u.win W).hem i := by
    simp [Sleeve.amp, win, Sleeve.hem, W.ext_mark, sup_assoc]
  rw [Sleeve.grab_base, Sleeve.grab, a, rep_one, ← e]
  apply distributes
  rw [← W.flat _ _ hf.1 hf.2, ← W.flat_sup hf.1 hf.2,
    W.section_len, W.section_len, W.section_len, W.section_len, ← mul_add, ← mul_add,
    (K.sys H).len.sup_add_inf]

end Quiet

end Arm

variable {X' Y' : Word} {u : Arm K M X Y H} {v : Arm K M X' Y' H}
  {W} {D : M.α → (K.sys H).pred Mat.one}

theorem Tracks.specialize (qu : u.Quiet W D) (qv : v.Quiet W D)
    {x : (K.sys X).pred a} {y} (t : Tracks u.raw v.raw D x y) :
    Tracks (u.win W) (v.win W) (fun i => (W.w H).sp (D i))
      ((W.w X).sp x) ((W.w X').sp y) :=
  ⟨Arm.Quiet.sp_le t.left, Arm.Quiet.sp_le t.right,
    (qu.sp_grab t.left).symm.trans
      ((t.close.specialize (W.w H)).trans (qv.sp_grab t.right))⟩

theorem Rig.specialize (qu : u.Quiet W D) (qv : v.Quiet W D)
    (h : Rig u.raw v.raw D) :
    Rig (u.win W) (v.win W) (fun i => (W.w H).sp (D i)) :=
  ⟨qu.win_fit, qv.win_fit, h.base.specialize qu qv⟩

theorem Rig.mark (qu : u.Quiet W D) (qv : v.Quiet W D)
    (h : Rig u.raw v.raw D) (k : W.I) :
    Tracks (u.win W) (v.win W) (fun i => (W.w H).sp (D i))
      (W.mark X k ⊔ (u.win W).base) (W.mark X' k ⊔ (v.win W).base) :=
  ⟨by rw [rep_one]; exact le_sup_right, by rw [rep_one]; exact le_sup_right,
    .trans (.of_ev (qu.post_mark k)) (.trans
      (.sup .refl (h.specialize qu qv).base.close)
      (.symm (.of_ev (qv.post_mark k))))⟩

end Counterpart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
