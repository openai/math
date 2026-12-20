module
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Tag
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Pitch
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Balance

/-!
# Active comparison

We have a placement on a ridge. Add the active tag scores to the ridge and
price by tape comparison. Use the same scores for slot comparison and
apply lifting with the placement cut. The key error term is a billing
difference. We show we are in the situation of the two-mask balance
estimate, then conclude by the size inequalities.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet Coh Drum OAI.NumberTheory.HeckeWeil.AR

set_option linter.unusedSectionVars false

variable [BackAPI] [BackLocal] [DrumAPI] [RidgePack]
variable [Reception] [FiniteSurvival] [Reel.Entropy] [TapeComparison] [LiftBound]

namespace Note

variable {W : Coh} [W.Here] {R : Type} [Fintype R] [AddCommGroup R]
variable (n : Note W R)

/-- Ridge with active tag, scores raised. -/
def input : ℝ → Thread W := bump (n.Z.score n.y) n.budget

def scoresAll := n.L.over n.input

/-- Untagged input. -/
def plain := bump n.Z.crown n.budget

/-- Slot comparison. -/
def Λ := n.Dall.prism n.scoresAll n.d n.box.mass

def omission := n.D.prism n.plain n.d n.box.mass

def posting := n.L.posted n.D n.input n.e

/-- Horizontal score. -/
def horizon (r : R) := bump (n.L.bonus 1 (n.y r) n.e).cut (-n.e)

namespace Good
variable {n} (h : n.Good)
include h

lemma alpha : 0 < n.c * n.p.alpha := mul_pos h.c n.p.alpha_pos

lemma e_le : n.e ≤ n.A := by
  have hp : 2 ≤ n.p.L ^ 3 := by money
  rw [e,mul_assoc,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hp (mul_nonneg h.c.le n.p.T_pos.le)

lemma d_le : n.d ≤ n.A := by
  apply h.small.trans
  rw [div_eq_mul_one_div, A, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by show 1 / n.p.P^2 ≤ n.p.T * n.p.L^3; money) h.c.le

lemma pkt : (n.D.extend n.L.pkt).Good := h.drum.extend h.lodge.pkt

lemma offer : Offer n.L.rel n.L.pkt n.y where
  register := h.lodge.pkt
  test r := (h.tags.test r).smul _
  invariant p := congrArg (fun x => (n.c * n.p.alpha) • x) (h.tags.invariant p)

lemma center (r) : (n.y r).mean = 0 := by
  rw [y,NFlag.mean_smul h.alpha.le,h.tags.mean,mul_zero]

lemma cap (r) : (n.y r).InCap (-n.A) n.A := by
  have c : n.c * n.p.alpha * n.p.L ^ 2 = n.A := by
    rw [OAI.NumberTheory.ShaFiniteness.Param.alpha,A]
    ring
  rw [y]
  simpa only [mul_neg, c] using (h.tags.cap r).smul h.alpha.le

lemma y_floor (r) {u} (low : u ≤ -n.A) :
    (n.y r).cut u = (W.H n.L.pkt).full := by
  rw [(h.cap r).cut_top low,(h.offer.test r).host]


lemma y_fixed (r s u) :
    (n.L.shift s).map ((n.y r).cut u * (W.H n.L.sep).full) =
      (n.y r).cut u * (W.H n.L.sep).full := by
  have hr := (h.tags.test r).host
  have o := h.lodge.shift_on s
  rwₒ [y,NFlag.cut_smul _ h.alpha,← NFlag.cut_rr,
    ← (h.lodge.shift_iso s).cut_act,h.tags.fixed]

lemma song : (n.D.extend n.L.pkt).Song n.input :=
  (h.scores.score h.offer).bumped _

lemma plain_low {u} (low : u ≤ 3*n.A) :
    n.plain u = n.D.full :=
  h.scores.crown.floor h.ridge.crown_floor (show u-n.budget ≤ _ by linarith only [low,h.budget])

lemma plain_bright : n.D.Bright n.plain :=
  ⟨h.scores.crown.bumped _, h.plain_low (by linarith only [h.A_pos])⟩

lemma high :
    n.input ≤ bump (cyl n.plain n.L.pkt) n.A := by
  intro s B w
  rw [input,bump,h.ridge.score_le,bump,cyl_apply,plain,bump,Ridge.crown_apply]
  intro r t
  rcases le_or_gt (s-n.budget-t) n.A with l|l
  · refine mul_le_mul' ?_ ((h.offer.test r).regular _).le
    exact le_trans (h.ridge.anti r (by linarith) B w)
      (Finset.le_sup (f := fun r => n.Z.tier r (s-n.A-n.budget) B w) (Finset.mem_univ r))
  · rw [(h.cap r).cut_bot l,Cut.mul_bot_cut]
    exact bot_le

lemma low :
    cyl n.plain n.L.pkt ≤ bump n.input n.A := by
  intro s B w
  rw [cyl_apply,plain,bump,Ridge.crown_apply,Cut.finset_sup_mul,bump,input,bump]
  refine Finset.sup_le fun r _ => ?_
  rw [← h.y_floor r (show s-n.A-n.budget-(s-n.budget) ≤ -n.A by linarith)]
  exact h.ridge.le_score ..

lemma floor {u} (low : u ≤ n.A) :
    n.input u = (n.D.extend n.L.pkt).full := by
  refine le_antisymm (h.song.le u) ?_
  have l := h.low (u + n.A)
  rwa [bump,add_sub_cancel_right,cyl_full
    (h.plain_low (by linarith only [low,h.A_pos]))] at l

lemma ceiling : Ceil n.input (2 * n.budget) := by
  intro u hi
  apply bot_unique
  refine (h.high u).trans ?_
  rw [bump,cyl,plain,bump,h.ridge.crown_ceil,rect_bot]
  · linarith only [hi,h.budget,h.A_pos]

lemma pitched : n.L.Pitched n.D n.input where
  lodge := h.lodge
  drum := h.drum
  bright := ⟨h.song,h.floor h.A_pos.le⟩
  fixed u B w := by
    refine ⟨h.song.le u B w,fun s => ?_⟩
    rw [input,bump,Ridge.score_apply]
    simp only [Ridge.branch_apply,Cut.finset_sup_mul,Arr.map_finset_sup]
    refine Finset.sup_mono_fun fun r _ => Finset.sup_mono_fun fun t _ => ?_
    have := ((h.ridge.stitched r t).stable B).regular w |>.le
    have := ((h.offer.test r).regular (u-n.budget-t)).le
    have := h.lodge.shift_on s
    rwₒ [Lodge.atShift,mul_assoc,Arr.map_mul_cut,h.y_fixed,Ob.map_id]
    exact mul_le_mul' inf_le_left le_rfl

lemma full_input : n.Dall.Bright n.scoresAll := h.pitched.flag

lemma fullLow : n.scoresAll n.d = n.Dall.full :=
  n.L.over_full _ _ (h.floor h.d_le)

lemma mean :
    n.Dall.mean n.scoresAll = n.D.mean n.Z.crown + n.budget := by
  refine h.pitched.mean.trans ?_
  rw [input,h.pkt.mean_bump (h.scores.score h.offer).toLadder, h.scores.mean h.offer]
  simp [h.center]

lemma highAll :
    n.scoresAll ≤ bump (cyl n.plain n.L.U) n.A := by
  intro s B w
  simpa only [scoresAll,Lodge.over_apply,bump_apply,cyl_apply,Lodge.pad,Lodge.U,H_mul,
    Ob.full_mul,mul_assoc] using n.L.pad_mono (h.high s B w)

lemma lowAll :
    cyl n.plain n.L.U ≤ bump n.scoresAll n.A := by
  intro s B w
  simpa only [scoresAll,Lodge.over_apply,bump_apply,cyl_apply,Lodge.pad,Lodge.U,H_mul,
    Ob.full_mul,mul_assoc] using n.L.pad_mono (h.low s B w)

lemma bonus (r) : n.L.Bonus n.D.v 1 (n.y r) n.e where
  lodge := h.lodge
  base := W.register_one
  test := by rw [one_mul]; exact h.offer.test r
  fixed t := by
    refine ⟨?_,fun s => ?_⟩
    · rw [one_mul]; exact ((h.offer.test r).regular t).le
    · rw [Lodge.atShift_one,h.y_fixed]
  pos := h.e_pos

lemma horizon_eq (r u) :
    n.horizon r u =
      n.L.pad ((n.y r).cut (n.e+u)) ⊔ n.L.pad ((n.y r).cut u) ⊓ n.L.I 0 := by
  rw [horizon,bump,sub_neg_eq_add, (h.bonus r).cut, add_sub_cancel_right,
    Lodge.mask_one,add_comm]

lemma horizon_ladder (r) : Ladder (W.H n.L.U).full (n.horizon r) := by
  have g := (h.bonus r).step
  rw [one_mul] at g
  exact (g.simple.ladder g.host).bump_ok _

lemma horizon_floor (r) : n.horizon r (-(2*n.A)) = (W.H n.L.U).full := by
  refine le_antisymm ((h.horizon_ladder r).le _) ?_
  rw [h.horizon_eq,h.y_floor _ (by linarith only [h.e_le])]
  refine le_sup_of_le_left ?_
  simp only [Lodge.U,H_mul,Ob.full_mul,Lodge.pad, le_refl]

lemma horizon_ceil (r) : Ceil (n.horizon r) (2*n.A) := by
  intro u hi
  rw [h.horizon_eq,(h.cap r).cut_bot (by linarith only [hi,h.e_pos,h.A_pos]),
    (h.cap r).cut_bot (by linarith only [hi,h.A_pos])]
  simp [Lodge.pad]

lemma safe (r) :
    -(W.r n.L.U * (n.e*n.ρ)) ≤ reward (n.horizon r) (n.L.I r) := by
  rw [horizon,← Lodge.mask_one,← one_mul n.L.U]
  apply (h.bonus r).safe (h.center r)
  let x := ((n.p.L/2) • n.H r) * n.L.flag
  have f : n.y r * n.e • n.L.flag = n.e • x := by
    dsimp only [x]
    rw [NFlag.smul_mul,NFlag.smul_smul h.e_pos.le (half_pos n.p.L_pos).le,
      show n.e * (n.p.L / 2) = n.c * n.p.alpha by rw [e,OAI.NumberTheory.ShaFiniteness.Param.alpha]; ring,y]
  have hx := (((h.tags.test r).toStepF.smul (n.p.L/2)).mul h.lodge.step_flag).host
  change x.host = _ at hx
  have o := h.lodge.shift_on r
  have i := h.lodge.shift_iso r
  rwₒ [f,Lodge.atShift_one,i.push.smul, NFlag.d₁_smul _ h.e_pos.le]
  exact mul_le_mul_of_nonneg_left (h.tags.motion r) h.e_pos.le

lemma tier (r s u B) :
    n.Z.tier r s B 0 * n.L.pad ((n.y r).cut u) ≤ n.scoresAll (s+n.budget+u) B 0 := by
  rw [scoresAll,Lodge.over_apply,input,bump,Lodge.pad,← mul_assoc,← mul_assoc]
  apply n.L.pad_mono
  conv_lhs => rw [show u = s+n.budget+u-n.budget-s by abel]
  exact h.ridge.le_score ..

lemma rectangle (r s u B) :
    n.Z.tier r s B 0 * n.horizon r u ≤ n.posting (s+n.budget+u) B 0 := by
  rw [h.horizon_eq,Cut.mul_sup_cut,posting,Lodge.posted_apply,
    show n.e + (s + n.budget + u) = s+n.budget+(n.e+u) by abel]
  refine sup_le_sup (h.tier ..) (le_inf
    ((mul_le_mul' le_rfl inf_le_left).trans (h.tier ..)) ?_)
  exact mul_le_mul' (((h.ridge.stitched ..).stable B).regular 0).le inf_le_right

lemma balance : n.Balance n.Λ n.omission n.posting n.horizon where
  upper := h.full_input.prism_chord h.dall h.d _
  nn := h.full_input.prism_nn h.dall h.d h.fullLow _
  high := h.full_input.prism_ceil h.dall h.d (by linarith only [h.budget_pos])
    (n.L.over_ceil _ h.ceiling) _
  tight := h.full_input.prism_tight h.dall _ _
  mean := (h.full_input.prism_mean h.dall h.d h.fullLow _).trans_eq h.mean
  mask B r := UniformMask.of_blind (h.lodge.regular_I r).le
    (n.L.Blind (n.D.S B 0))
    (fun _ x => h.lodge.blind_cyl x)
    (fun _ => h.pitched.prism_blind h.d ..) (fun _ _ => Lodge.Blind.sup)
    (fun _ _ => Lodge.Blind.inf)
    (fun _ x => (x.independent h.lodge r).trans (mul_comm ..))
  omitted := h.plain_bright.prism_chord h.drum h.d _
  interlace := by
    rw [omission,← h.plain_bright.prism_cyl h.drum h.reg]
    exact h.full_input.prism_le h.dall h.d (h.plain_bright.cylinder h.drum h.reg)
      h.A_pos.le h.highAll (by linarith only [h.d_le]) _
  interlace' := by
    rw [omission,← h.plain_bright.prism_cyl h.drum h.reg]
    exact (h.plain_bright.cylinder h.drum h.reg).prism_le h.dall h.d
      h.full_input h.A_pos.le h.lowAll (by linarith only [h.d_le]) _
  lower := h.pitched.postedChord h.e_pos.le
  bright := h.pitched.posted_nn (h.floor h.e_le)
  horizon := h.horizon_ladder
  floor := h.horizon_floor
  ceil := h.horizon_ceil
  safe := h.safe
  rect := h.rectangle

lemma mass : 0 < n.box.mass := by
  rw [box, active_mass _ h.c.le]
  exact div_pos (mul_pos (by norm_num) h.c) n.p.P_pos

lemma depth : n.p.T ≤ n.box.lowDepth n.D.p n.e := by
  refine le_trans ?_ (n.box.sub_le_lowDepth _)
  rw [box, active_h _ h.c.le, active_nuLo _ h.c, ← div_eq_mul_one_div, le_div_iff₀ h.c]
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left h.log_le
    (div_nonneg h.c.le n.p.P_pos.le)) _)
  unfold e
  exact le_of_eq (by field_simp [n.p.P_pos.ne']; ring)

lemma nu : n.box.nuHi ≤ 2 / n.c := by
  refine n.box.nuHi_lt.le.trans ?_
  rw [box, active_nuLo _ h.c, active_ell]
  field_simp [h.c]
  norm_num

lemma sizes :
    2 / n.p.T * (n.p.L + n.box.nuHi * (n.error + 2*n.c + n.d)) + 2*n.d/n.box.mass ≤
      10*n.ρ + 1/n.p.L := by
  have pos := h.c
  have t := n.p.T_pos
  have p := n.p.P_pos
  have d := h.d
  have m := h.mass
  have := h.error_nonneg
  calc
    _ ≤ 2 / n.p.T * (n.p.L + (2/n.c) * (n.error + 2*n.c + n.c / n.p.P^2))
        + 2*(n.c/n.p.P^2)/n.box.mass := by
          gcongr
          · exact h.nu
          · exact h.small
          · exact h.small
    _ = 8*n.ρ + (2*n.p.L/n.p.T + 24/n.p.L^2 + 8/n.p.T +
        4/(n.p.T*n.p.P^2) + 20/n.p.P) := by
          have l := n.p.L_pos
          rw [error,A,e,box,active_mass _ pos.le]
          field_simp
          ring
    _ ≤ _ := add_le_add (by linarith only [h.ρ]) (by money)

local notation "V" => n.P.V n.box
local notation "K" => n.Dall.ρ * n.box.mass

lemma stable : n.Dall.Stable n.box V := h.placement.splits.self

lemma rate : n.Dall.rate n.box V ≤ n.box.nuHi * (K) :=
  (h.stable.rate_le_nuHi h.dall 0).trans (mul_le_mul_of_nonneg_left
    ((len_mono (h.stable.le_full _)).trans_eq (h.dall.len_full ..)) n.box.nuHi_pos.le)

lemma cost :
    n.Dall.cost n.box V n.box.mass ≤ K * n.p.L := by
  rw [← h.dall.rank_S n.box n.box.mass]
  exact h.placement.cost

lemma total :
    2 / n.p.T * (n.Dall.cost n.box V n.box.mass +
      n.Dall.bill n.box (atBox n.Λ n.box) V -
      n.Dall.bill n.box (atBox n.posting n.box) V + n.d * n.Dall.rate n.box V) +
      n.Dall.ρ * (n.box.mass * n.L.theta + 2*n.d) - len (V 0) ≤
        K * (10*n.ρ + 1/n.p.L) := by
  have rank := h.balance.rank h
  have bill := h.balance.bill_le h
  rw [h.dall.rank_S] at rank bill
  rw [add_sub_assoc (n.Dall.cost ..)]
  refine (sub_le_sub (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add h.cost bill) (mul_le_mul_of_nonneg_left h.rate h.d.le))
    (div_nonneg (show (0:ℝ) ≤ 2 by norm_num) n.p.T_pos.le)) le_rfl) rank).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.sizes (mul_nonneg h.dall.pos.le h.mass.le))
  rw [mul_add (K),mul_assoc _ _ (_ / n.box.mass),mul_div_cancel₀ _ h.mass.ne']
  exact le_of_eq (by ring)

theorem bound (k) :
    n.L.due n.D.v n.p.T (n.D.T n.d)
        ((n.p.P / (0.1*n.c)) • n.raw.shift k)
      ≤ W.fee n.p.T n.L.sep n.L.X + 10*n.ρ + 1/n.p.L := by
  have wave_eq : (n.D.extend n.L.pkt).wave n.input n.d = n.raw.shift n.budget :=
    (h.pkt.optic h.d).shift (h.scores.score h.offer) n.budget
  have b := h.pitched.bound h.d h.mass n.p.T_pos h.e_pos.le h.depth (h.floor h.e_le)
    (h.floor h.d_le) h.stable (k - n.budget)
  rw [wave_eq,NFlag.shift_shift,add_sub_cancel,← mul_assoc,
    show n.box.mass⁻¹ = n.p.P / (0.1*n.c) by rw [box,active_mass _ h.c.le,inv_div]] at b
  rw [add_assoc, ← sub_le_iff_le_add']
  exact le_of_mul_le_mul_left (b.trans h.total) (mul_pos h.dall.pos h.mass)

end Good
end Note

public theorem oneTag : OneTag where
  bound := Note.Good.bound

end OAI.NumberTheory.BSD.RADCOM.C14
