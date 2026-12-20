module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Purity
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Segment
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.LawConv

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open OAI.NumberTheory.HeckeWeil.AR

private lemma Jensen (a b : SLaw) (u v : ℝ) (h : v * a.mass = a.moment) :
    a.mass * b.call (u-v) ≤ (a * b).call u := by
  rw [← b.call_shift, ← SLaw.call_scale _ a.mass_nonneg]
  rw [SLaw.shift, mul_comm b, SLaw.scale, ← smul_mul_assoc]
  exact ((a.callLE_dirac v (by rw [mul_comm,h])).mul_right b) u

variable {S : Studio} {P : Carpet S} {σ : Setup P} {A B : S.Obj}

namespace Lens

variable {T : Trial σ} (L : Lens T A)

lemma increment (t : Tint (T.Q.Cut B)) (u ε : ℝ) {z} (hz : T.Q.Reg z)
    (h : (L.Q.dyed (t.map L.dot)).H (u - L.price) ≤
      (T.Q.dyed t).H (u - L.price) + ε) :
    (T.Q.joint L.s t).score u (T.Q.right L.b B ⊓ z) -
      (T.Q.joint L.s t).score u (T.Q.right L.a B ⊓ z) ≤
      ((T.Q.dyed L.s).seg L.a L.b * (T.Q.dyed t).slope).call u + L.width * ε := by
  have seg := (T.Q.full_dyed L.s).segment L.sha.reg L.shb.reg L.le
  have low : L.width * (T.Q.dyed t).H (u-L.price) ≤
      ((T.Q.dyed L.s).seg L.a L.b * (T.Q.dyed t).slope).call u := by
    rw [← (T.Q.full_dyed t).call, width, ← seg.mass]
    exact Jensen _ _ _ _ (by rw [seg.mass, seg.moment]; exact L.price_mul)
  refine le_trans ?_ (add_le_add low le_rfl)
  rw [← mul_add]
  have hx := ((L.Q.full_dyed _).score_le_H _ (x := L.grade z) (L.reg_grade hz)).trans h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx L.pos.le)
  rw [Deg.score, Deg.score, sub_sub_sub_comm, ← mul_sub, ← L.len_grade]
  refine (sub_le_sub (L.grade_ineq hz (t := t) (t' := t.map L.dot) rfl le_rfl le_rfl) le_rfl).trans ?_
  rw [Deg.score]
  rw [sub_mul, sub_sub_eq_add_sub, mul_comm L.width, sub_mul, mul_assoc]
  exact le_rfl

end Lens

namespace Ballot.Winner

variable {W : Ballot σ} (hw : W.Winner)
include hw

lemma call (s : Tint (W.Q.Cut A)) (t : Tint (W.Q.Cut B)) :
    (W.Q.joint s t).slope.CallLE ((W.Q.dyed s).slope * (W.Q.dyed t).slope) := by
  have fj := W.Q.full_joint s t
  have fs := W.Q.full_dyed s
  intro u
  rw [fj.call, fj.H_le_iff]
  intro z hz
  let F (x : W.Q.Cut A) := (W.Q.joint s t).score u (W.Q.right x B ⊓ z) -
      ((W.Q.dyed s).seg ⊥ x * (W.Q.dyed t).slope).call u
  obtain ⟨l,r,hl,hr,lr⟩ := Mark.extremes W s
  suffices F r.x - F l.x ≤ (len r.x - len l.x) * 0 by
    rw [hl, hr, mul_zero] at this
    unfold F at this
    rwa [W.Q.right_bot, W.Q.right_top, top_inf_eq, bot_inf_eq,
      show (W.Q.joint s t).score u ⊥ = 0 by rw [Deg.score, fj.deg_bot, len_bot_eq, mul_zero, sub_self],
      fs.seg_self fs.bot, zero_mul, SLaw.call_zero, sub_self, sub_zero, fs.seg,
      sub_nonpos] at this
  apply Mark.global (fun p => F p.x) 0 lr (fun _ _ _ e => (congrArg F e).ge)
  intro ε hε
  obtain ⟨δ,hδ,k⟩ := hw.step_uniform (A := A) t
    (isCompact_Icc (a := u-l.t) (b := u-r.t)) hε
  refine ⟨δ,hδ,fun m h₁ h₂ hm => ?_⟩
  have e := (fs.left m.p.opt.1).add_of_opt
    (fs.segment m.p.opt.1 m.q.opt.1 m.le.1) m.p.opt
  unfold F
  rw [zero_add, e, add_mul, SLaw.call_add, sub_sub_sub_comm, add_sub_cancel_left,
    sub_le_iff_le_add']
  exact (m.lens hw).increment t u ε hz (k m hm _
    ⟨sub_le_sub le_rfl ((m.upper hw).trans h₁.2),
     sub_le_sub le_rfl (h₂.2.trans (m.lower hw))⟩)

end Ballot.Winner

theorem conditioning : Win.Conditioning where
  product _ hw := ⟨hw.cylinders,hw.pure,hw.call⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
