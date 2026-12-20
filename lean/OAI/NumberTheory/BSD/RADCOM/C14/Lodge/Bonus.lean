module
public import OAI.NumberTheory.BSD.RADCOM.C14.Lodge.Blind
public import OAI.NumberTheory.BSD.RADCOM.C14.Ladder.Reward
public import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Regular
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.C14.NFlag.Layer
import OAI.NumberTheory.BSD.RADCOM.C14.Fee.Cancel

/-!
# Score bonuses by the horizontal mask

A positive bonus is given to a blind flag along the mask. Equivalently,
form an external sum with the one-cut flag on the separator and twist by
the sector moves. Compare the reward along a second mask by adjusting
this twist.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Lodge
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR NFlag

set_option linter.unusedSectionVars false

variable {W : Coh} {R : Type*} [Fintype R] [AddCommGroup R]
variable [W.Metric]
variable (L : Lodge W R)

def twineFlag (A : W.C.Ob) (r : R) (y : W.G.Back.NFlag) : W.G.Back.NFlag :=
  (W.H (A * L.U)).flag (fun t => L.twine A r (y.cut t))

def bonus (A : W.C.Ob) (x : W.G.Back.NFlag) (b : ℝ) : W.G.Back.NFlag :=
  L.twineFlag A 0 (x * b • L.flag)

/-- Setup for giving a bonus to a blind flag. -/
structure Bonus (v : W.Place) (A : W.C.Ob) (x : W.G.Back.NFlag) (b : ℝ) : Prop where
  lodge : L.Good v
  base : W.Register A
  test : W.TestF (A * L.pkt) x
  fixed (t) : L.Fixed A (x.cut t)
  pos : 0 < b

variable [W.TensorCompat] [W.Strict] [BackAPI]
variable {L} {v : W.Place} {A : W.C.Ob}
variable {x y : W.G.Back.NFlag} {b : ℝ}


theorem twine_mono (L : Lodge W R) A r : Monotone (L.twine A r) :=
  fun _ _ h => L.Z.sum_mono (fun _ => Arr.map_mono _ h)

theorem twine_bot (L : Lodge W R) A r : L.twine A r ⊥ = ⊥ := by
  simp [twine, Sector.sum_bot]

namespace Good
variable (l : L.Good v)
include l

theorem twine_full (A r) :
    L.twine A r (W.H (A * L.pkt * L.sep)).full = (W.H (A * L.U)).full := by
  have e (s) : (L.atShift A s).map (W.H (A * L.pkt * L.sep)).full =
      (W.H (A * L.pkt * L.sep)).full := by
    obtain ⟨o,i⟩ := l.atShift_props A s
    rw [Arr.map_full o.1,i.epi.im,o.2]
  simp only [twine, e, l.even.sum_full]
  simp only [mul_assoc, U]

theorem regular_twine {X} (h : W.Regular (A * L.pkt * L.sep) X) (r) :
    W.Regular (A * L.U) (L.twine A r X) := by
  rw [show A * L.U = A * L.pkt * L.sep * L.Z.E by simp [U,mul_assoc]]
  refine l.even.regular_sum h.bundle fun s => ?_
  rw [← Harr_move]
  exact h.map h.bundle (l.move_on ..)

private theorem twine_ladder (hy : W.StepF (A * L.pkt * L.sep) y) (r) :
    Ladder (W.H (A * L.U)).full (fun t => L.twine A r (y.cut t)) :=
  (hy.simple.ladder hy.host).map _ (fun _ _ h _ => L.twine_mono _ _ h)
    (l.twine_full ..) (L.twine_bot ..)

theorem cut_twine (hy : W.StepF (A * L.pkt * L.sep) y) (r t) :
    (L.twineFlag A r y).cut t = L.twine A r (y.cut t) :=
  congrFun (l.twine_ladder hy r).cut_flag t

theorem step_twine (hy : W.StepF (A * L.pkt * L.sep) y) (r) :
    W.StepF (A * L.U) (L.twineFlag A r y) where
  host := rfl
  regular t := by rw [l.cut_twine hy]; exact l.regular_twine (hy.regular _) _
  simple := (l.twine_ladder hy r).simple

theorem mean_twine (a : W.Register A) (hy : W.StepF (A * L.pkt * L.sep) y) (r) :
    (L.twineFlag A r y).mean = y.mean := by
  have step := l.step_twine hy r
  apply mul_left_cancel₀ (a.mul l.register_U).pos.ne'
  calc
    _ = pay (fun t => len ((L.twineFlag A r y).cut t)) := by
      rw [step.simple.pay_len step.host,rk_H]
    _ = pay (fun t => len (y.cut t)) * W.r L.Z.E := by
      rw [← pay_mul_const]
      exact pay_congr fun t => by rw [l.cut_twine hy, l.len_twine r (hy.regular t).le]
    _ = _ := by
      rw [hy.simple.pay_len hy.host,rk_H,U]
      simp only [r_mul]
      ring

theorem twine_map (A r X) :
    L.twine A r ((L.atShift A r).map X) = L.twine A 0 X := by
  unfold twine
  congr 1
  funext s
  have := l.shift_on (s-r)
  have := l.shift_on r
  unfold atShift
  rwₒ [← Arr.map_comp, ← Arr.comp_mul_comp, Arr.id_comp,
    ← l.shift_add, sub_add_cancel, sub_zero]

theorem reward_mask (hy : W.StepF (A * L.pkt * L.sep) y) (r) :
    reward (L.twineFlag A 0 y).cut (L.mask A r) =
      reward ((L.atShift A r).act y).cut ((W.H (A * L.pkt)).full * L.X) * W.r L.Z.E := by
  obtain ⟨o,i⟩ := l.atShift_props A r
  rw [reward,reward,← pay_mul_const]
  refine pay_congr fun t => ?_
  rw [l.cut_twine hy,l.mask_twined,← l.twine_map A r,← l.twine_inf,
    i.cut_act (hy.host.trans o.1.symm)]
  exact l.len_twine r (inf_le_left.trans (by wt))

theorem step_flag : W.StepF L.sep L.flag := l.regular.step_indic

end Good

namespace Bonus
variable (s : L.Bonus v A x b)
include s

theorem pkt : W.Register (A * L.pkt) := s.base.mul s.lodge.pkt

theorem sep : W.Register (A * L.pkt * L.sep) := s.pkt.mul s.lodge.sep

theorem both : W.StepF (A * L.pkt * L.sep) (x * b • L.flag) :=
  s.test.toStepF.mul (s.lodge.step_flag.smul _)

theorem step : W.StepF (A * L.U) (L.bonus A x b) := s.lodge.step_twine s.both _

theorem mean : (L.bonus A x b).mean = x.mean + b * L.theta := by
  rw [bonus,s.lodge.mean_twine s.base s.both,mean_mul,mean_smul s.pos.le,
    flag,mean_indic s.lodge.regular.le,rk_H,theta]
  · rw [s.test.host,rk_H]; exact s.pkt.pos
  · rw [(s.lodge.step_flag.smul b).host,rk_H]
    exact s.lodge.sep.pos

theorem product (t) : (x * b • L.flag).cut t =
    x.cut t * (W.H L.sep).full ⊔ x.cut (t-b) * L.X := by
  have f (a : ℝ) : (b • L.flag).cut a =
      if a ≤ 0 then (W.H L.sep).full else if a ≤ b then L.X else ⊥ := by
    rw [cut_smul _ s.pos,flag,cut_indic s.lodge.regular.le]
    simp [div_le_iff₀ s.pos]
  apply le_antisymm
  · apply s.test.simple.cut_mul_le
    intro a
    rw [f]
    split_ifs with h h'
    · exact le_sup_of_le_left (mul_le_mul' (x.anti (by linarith)) le_rfl)
    · exact le_sup_of_le_right (mul_le_mul' (x.anti (by linarith)) le_rfl)
    · simp
  · apply sup_le
    · simpa [f] using x.le_cut_mul (b • L.flag) (show t ≤ t + 0 by simp)
    · simpa [f, not_le.mpr s.pos] using
        x.le_cut_mul (b • L.flag) (show t ≤ t - b + b by simp)

theorem cut (t) : (L.bonus A x b).cut t =
    L.pad (x.cut t) ⊔ L.pad (x.cut (t-b)) ⊓ L.mask A 0 := by
  rw [bonus,s.lodge.cut_twine s.both,s.product,twine_sup,
    (s.fixed _).inf_mask s.lodge, (s.fixed t).twined s.lodge 0]

private theorem inf (t) : (x * b • L.flag).cut t ⊓ (W.H (A * L.pkt)).full * L.X =
    x.cut (t-b) * L.X := by
  rw [s.product]
  apply le_antisymm
  · rw [← Cut.exchange (s.fixed _).le s.lodge.regular.le]
    refine inf_le_inf_right _ ?_
    exact sup_le (mul_le_mul' (x.anti (sub_le_self _ s.pos.le)) le_rfl) inf_le_left
  · exact le_inf le_sup_right (mul_le_mul' (s.fixed _).le le_rfl)

private theorem exact_reward :
    reward (x * b • L.flag).cut ((W.H (A * L.pkt)).full * L.X) =
      W.r (A * L.pkt * L.sep) * L.theta * (x.mean + b) := by
  calc
    _ = pay (fun t => len (bump x.cut b t)) * len L.X := by
      rw [reward,← pay_mul_const]
      exact pay_congr fun t => by rw [s.inf, Cut.len_mul (s.fixed _).le s.lodge.regular.le,bump]
    _ = _ := by
      rw [(s.test.simple.ladder s.test.host).pay_bump len,
        s.test.simple.pay_len s.test.host, show len (⊥ : W.G.Back.Cut) = 0 by simp,Ob.len_full,rk_H,s.lodge.len_X]
      simp only [r_mul]
      ring


omit s in
private theorem reward_le {P} (tx : W.StepF A x) (ty : W.StepF A y) (a : W.Register A)
    (p : P ≤ (W.H A).full) :
    reward x.cut P - W.r A * y.d₁ x ≤ reward y.cut P := by
  rw [reward_pair tx.simple tx.host p, reward_pair ty.simple ty.host p, rk_H]
  have h := (abs_le.mp (pair_lipschitz ty.host tx.host (by rw [rk_H]; exact a.pos) p)).1
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith only [h]) a.pos.le

/-- Reward after subtracting back the full bonus. -/
theorem safe (center : x.mean = 0) (r : R) {ρ : ℝ}
    (motion : ((L.atShift A r).act (x * b • L.flag)).d₁ (x * b • L.flag) ≤ ρ) :
    -(W.r (A * L.U) * ρ) ≤ reward (bump (L.bonus A x b).cut (-b)) (L.mask A r) := by
  have l := s.lodge
  have ty : W.StepF (A * L.pkt * L.sep) ((L.atShift A r).act (x * b • L.flag)) := by
    rw [← Harr_move]
    exact s.both.aut (l.move_on ..) (l.move_iso ..)
  rw [(s.step.simple.ladder s.step.host).reward_bump (l.regular_mask s.base.bundle r).le,
    bonus,l.reward_mask s.both]
  have p : (W.H (A * L.pkt)).full * L.X ≤ (W.H (A * L.pkt * L.sep)).full := by
    have := l.regular.le
    wt
  have low := (sub_le_sub_left
    (mul_le_mul_of_nonneg_left motion s.sep.pos.le) _).trans (reward_le s.both ty s.sep p)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right low l.even.register.pos.le) le_rfl)
  rw [s.exact_reward,center,mask,Cut.len_mul le_rfl (l.regular_I _).le,
    Ob.len_full,rk_H,l.len_I,U]
  simp only [r_mul]
  exact le_of_eq (by ring)

end Bonus

theorem mask_one (L : Lodge W R) (r) : L.mask 1 r = L.I r := by
  rw [mask,H_one,Ob.full_one,one_mul]

private theorem Good.step_at (l : L.Good v) (hy : W.StepF (A * L.pkt * L.sep) y) (r) :
    W.StepF (A * L.pkt * L.sep) ((L.atShift A r).act y) := by
  rw [← Harr_move]
  exact hy.aut (l.move_on ..) (l.move_iso ..)

theorem Bonus.price [BackLocal] (s : L.Bonus v A x b) (n : v.Normal)
    {T : ℝ} (ht : 0 < T) (k : ℝ) :
    b * L.due v T A (b⁻¹ • x.shift k) ≤
      v.liftPriceF T (A * L.U) (L.bonus A x b) + b * W.fee T L.sep L.X := by
  have l := s.lodge
  have p : L.Z.Panel v T (A * L.pkt * L.sep) := ⟨⟨n,ht,s.sep⟩,l.even,l.here⟩
  have pre := ((s.test.toStepF.shift k).smul b⁻¹).mul l.step_flag
  have scale (r) :
      b • (L.atShift A r).act (b⁻¹ • x.shift k * L.flag) =
        ((L.atShift A r).act (x * b • L.flag)).shift k := by
    obtain ⟨o,i⟩ := l.atShift_props A r
    rw [← i.push.smul (pre.host.trans o.1.symm),
      NFlag.smul_mul,NFlag.smul_smul s.pos.le (inv_nonneg.mpr s.pos.le),
      mul_inv_cancel₀ s.pos.ne', NFlag.one_smul,
      ← i.push.shift (s.both.host.trans o.1.symm)]
    congr 1
    simpa only [NFlag.shift_zero,add_zero] using shift_mul_shift x (b • L.flag) k 0
  have levels (t) :
      (L.bonus A x b).cut t =
        L.Z.sum fun r => ((L.atShift A r).act (x * b • L.flag)).cut t := by
    rw [bonus,l.cut_twine s.both,twine]
    congr 1
    funext r
    obtain ⟨o,i⟩ := l.atShift_props A r
    rw [sub_zero,i.cut_act (s.both.host.trans o.1.symm)]
  rw [due,← p.priceF_smul (fun r => (l.step_at pre r).host) s.pos.le,
    funext scale,Sector.priceF_shift,p.priceF_eq (l.step_at s.both) levels,
    show A * L.U = A * L.pkt * L.sep * L.Z.E by simp [U,mul_assoc]]
  refine add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty ?_)
  intro r _
  dsimp only
  rw [← Harr_move,s.both.feeF_act (l.move_on ..) (l.move_iso ..)]
  refine (s.test.feeF_mul (l.step_flag.smul _) s.pkt l.sep ht).trans_eq ?_
  rw [l.sep.neutral.feeF_smul l.step_flag.host s.pos.le,
    flag,l.sep.neutral.feeF_indic l.regular.le]

end OAI.NumberTheory.BSD.RADCOM.C14.Lodge
