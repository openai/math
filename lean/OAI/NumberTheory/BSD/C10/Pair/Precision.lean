module
public import OAI.NumberTheory.BSD.C10.Pair.Pressure
public import OAI.NumberTheory.BSD.C10.Pair.Asymptotic
import OAI.NumberTheory.BSD.C09.Quaternion.Basic

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.Pair
open QHerm Filter Set
open scoped Matrix.Norms.Frobenius

variable {ε : ℝ}

theorem Calibration.eta_mem {a : ℕ} (c : Calibration a ε) : c.η ∈ Ioc 0 2 :=
  ⟨c.η_pos, c.η_le.trans (by norm_num)⟩

section
variable [DSL] [QueryAPI] {e : Engine} [e.Good] [e.N.Master] [e.Queryable] [Balance e]
variable {n : ℕ} {c : Calibration e.a ε}

omit [DSL] [QueryAPI] in
theorem target_nonneg (e : Engine) {S : QHerm Bool} (h : Room S)
    (x : QCol Bool) : 0 ≤ (targetForm e.a S).eval x := by
  rw [← eval_zero x]
  exact (targetForm_pd h.pd e.N.pos).nonneg x


theorem lump_good (h : Sharp e.N n c) :
    c.Good (m (lump e n) c.η) := by
  apply Calibration.Bounds.good
  refine ⟨fun S hS => (cont_m _ _ (c.room_box hS)).continuousWithinAt,
    fun S hS => (m_upper e n c.eta_mem (c.room_box hS)).trans (h.free S hS),
    h.fixed.trans_eq (m_corner e n c.eta_mem (c.room_box c.upper_mem)).symm,
    ?_⟩
  intro S hS
  obtain ⟨q,hq⟩ := Balance.tan (lump e n) c.η (c.room_box hS)
  refine ⟨q, hq.deriv, le_iff_unit.mpr fun x hx => ?_⟩
  rw [eval_add, eval_smul, eval_smul, eval_one, hx, one_pow, mul_one, mul_comm (m ..)]
  apply le_of_tendsto (hq.tends x)
  have hs := target_nonneg e (c.room_box hS) x
  filter_upwards [eventually_gt_atTop ((targetForm e.a S).eval x)] with r hr
  have hp := hs.trans_lt hr
  exact (sub_le_iff_le_add'.mp (fine e n c.eta_mem (c.room_box hS) x hp rfl hr.le)).trans
    (add_le_add (f_le _ _ (c.room_box hS) _ hp.le hs) (h.short S hS x hx))

end

open HeckeWeil.AR ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {I : Idx} {e : Engine} {E F : e.External} {η r s : ℝ}

private theorem rank_grow (u : Shape e I E) (p : E.Slot F) (S : QHerm I) :
    rank S (u.grow p) = rank S u * p.aux.lim.vol := by
  rw [rank, Formula.grow, PConfig.rank_iso, PConfig.rank_cyl]

namespace Fusion
variable {n : ℕ} (g : Fusion e n)

def scale := g.slot2.aux.lim.vol

theorem scale_pos [e.Coherent] : 0 < g.scale := by
  have h := g.slot2.fac.lim.vol_eq
  rw [External.tens_lim, TensorVol.vol_tens, External.tens_lim, TensorVol.vol_tens,
    loom_vol, one_mul] at h
  exact pos_of_mul_pos_right (h.symm ▸ zero_lt_one) (Attach.out_pos ..).le

end Fusion

variable [DSL] [e.Good] [e.N.Master]

section
variable {p : PConfig} {X : QHerm p.A} {u v : Formula e p.cfg E}

private theorem rank_eq (a : p.Model X)
    (h : (u.eval a.view.hom).lim = (v.eval a.view.hom).lim) :
    p.rank X u = p.rank X v := by
  rw [← a.cov, p.rank_cov, p.rank_cov, h]

private theorem inter (a : p.Model X)
    (h : (u.eval a.view.hom).lim = (v.eval a.view.hom).lim) :
    p.rank X (u ⊓ v) = p.rank X v :=
  rank_eq a (by simp only [Formula.eval_inf, extproj, h, inf_idem])

private theorem transport_le (a b : p.Model X)
    (h : (u.eval a.view.hom).lim = (v.eval a.view.hom).lim) :
    (v.eval b.view.hom).lim ≤ (u.eval b.view.hom).lim := by
  have hlen := (b.len_eval (u ⊓ v))
  rw [inter a h, ← b.len_eval, Formula.eval_inf] at hlen
  exact inf_eq_right.mp (eq_of_len inf_le_right hlen.ge)

end

omit [e.N.Master] in
private theorem mass_grow [Slot.Core e.C]
    (u : Static e I E) (p : E.Slot F) (S : QHerm I) :
    m (u.grow p) η S = m u η S * p.aux.lim.vol := by
  rw [m, top, Formula.tr_grow, bot_grow, rank_grow, rank_grow, m, sub_mul, top]

private theorem pair_eq (u v : Static e I E)
    (h : ∃ a : (base.pow I).Model (static I),
      (u.eval a.view.hom).lim = (v.eval a.view.hom).lim)
    {S : QHerm I} (b : (site.pow I).Model (cov S)) :
    ((top u).eval b.view.hom).lim = ((top v).eval b.view.hom).lim ∧
    ((bot u η).eval b.view.hom).lim = ((bot v η).eval b.view.hom).lim := by
  obtain ⟨a,ha⟩ := h
  have t : ((top u).eval b.view.hom).lim = ((top v).eval b.view.hom).lim := by
    let b' : (base.pow I).Model (static I) :=
      ⟨_, (emb.pow I).view.trans b.view,
        by rw [PConfig.View.trans_cov, b.cov]; exact cov_base S⟩
    rw [top, top, Formula.eval_tr, Formula.eval_tr]
    exact le_antisymm (transport_le a b' ha.symm) (transport_le a b' ha)
  exact ⟨t, by simp only [bot, Formula.eval_inf, extproj, t]⟩

variable {n : ℕ}

theorem Fusion.mass_weave [Slot.Core e.C] [Slot.Core e.L]
    (g : Fusion e n) {S : QHerm Bool} (h : Room S) :
    m g.weave η S = g.scale * m (lump e n) η S := by
  obtain ⟨b⟩ := (Room.ok (I := two) h).model
  obtain ⟨hT,hK⟩ := pair_eq (η := η) _ _ g.weave_fused b
  rw [mul_comm, Fusion.scale, ← mass_grow]
  exact congrArg₂ (· - ·) (rank_eq b hT) (rank_eq b hK)

variable [QueryAPI] [e.Queryable]

omit [DSL] in
private theorem w_grow (u : Shape e I E) (p : E.Slot F) {S : QHerm I} (h : Room S)
    (x : QCol I) (r l : ℝ) :
    w S x r (Penalty.one l (u.grow p)) =
      w S x r (Penalty.one l u) * p.aux.lim.vol :=
  (QueryAPI.W_iso h.ok _ r p.fac (Penalty.one l (u.cyl p.aux))).trans
    (QueryAPI.W_cyl h.ok _ r p.aux (Penalty.one l u))

private theorem f_eq {u v : Shape e I E} {S : QHerm I} (h : Room S)
    (b : (site.pow I).Model (cov S)) (x : QCol I) (hrs : 0 ≤ r+s)
    (he : (u.eval b.view.hom).lim = (v.eval b.view.hom).lim) :
    f u S x r s = f v S x r s := by
  apply le_antisymm <;> apply sub_nonpos.mp <;>
    refine ((h.w_ok x).capCost_move _ _ hrs).trans ?_
  · rw [rank, inter b he, rank_eq b he]; simp
  · rw [rank, inter b he.symm, rank_eq b he]; simp

namespace Fusion
variable [Slot.Core e.C] [Slot.Core e.L] (g : Fusion e n) {S : QHerm Bool}

theorem f_weave (h : Room S) (x : QCol Bool) (hrs : 0 ≤ r+s) :
    f (bot g.weave η) S x r s = f (bot (lump e n) η) S x r s * g.scale := by
  obtain ⟨b⟩ := (Room.ok (I := two) h).model
  rw [f_eq (I := two) h b x hrs (pair_eq (η := η) _ _ g.weave_fused b).2,
    bot_grow, f, capCost, rank_grow, w_grow _ _ h, ← mul_assoc, ← sub_mul]
  rfl

variable [Balance e] {c : Calibration e.a ε} (h : Sharp e.N n c)
include h

theorem m_pos (hS : S ∈ c.box) : 0 < m g.weave c.η S := by
  rw [g.mass_weave (c.room_box hS)]
  exact mul_pos g.scale_pos ((lump_good h).pos hS)

theorem precision (hS : S ∈ c.box) (x : QCol Bool) (hx : ‖x‖ = 1)
    (hr : 0 < r) (hs : (targetForm e.a S).eval x ≤ s) {s' : ℝ} (hs' : s ≤ s') :
    f (bot g.weave c.η) S x r s' - f (bot g.weave c.η) S x r s ≤ c.d * m g.weave c.η S := by
  have H := c.room_box hS
  have h₀ := target_nonneg e H x
  rw [g.f_weave H x (add_nonneg hr.le (h₀.trans (hs.trans hs'))),
    g.f_weave H x (add_nonneg hr.le (h₀.trans hs)), g.mass_weave H]
  rw [mul_comm g.scale, ← mul_assoc, ← sub_mul, mul_le_mul_iff_left₀ g.scale_pos]
  refine le_trans ?_ ((h.short S hS x hx).trans ((lump_good h).error hS))
  exact le_trans
    (sub_le_sub_left ((Room.w_ok (I := two) H x).capCost_mono_right _
      (add_nonneg hr.le h₀) hs) _)
    (fine e n c.eta_mem H x hr rfl (hs.trans hs'))

end Fusion
end OAI.NumberTheory.BSD.C10.Pair
