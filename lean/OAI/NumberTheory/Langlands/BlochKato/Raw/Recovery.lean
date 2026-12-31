module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Adapt
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.BlochKato.Section.ChargeSuper

/-!
# Density of regular cuts and activation of raw bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Raw

open MeasureTheory
open scoped ENNReal

open scoped NNReal

variable [Degree.GridAPI.{0}] [Degree.EnergyAPI.{0}]

/-- Approximation by regular cuts *dominating* the original value.
Take the HN midpoint cut for a large multiple of the indicator as tilt. -/
lemma via_indicator {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {D : Degree L} (h : D.hn.L2) {x} (hx : D x ≠ ⊥) {ε : ℝ} (he : 0 < ε) :
    ∃ y, D.Regular y ∧ rdist y x < ε ∧ (D x).toReal ≤ (D y).toReal := by
  obtain ⟨c,b⟩ := D.bounded
  obtain ⟨t,ht,amt⟩ : ∃ t > 0, c - (D x).toReal < t*ε := by
    obtain ⟨t,ht⟩ := exists_gt (max 0 ((c-(D x).toReal)/ε))
    exact ⟨_, (max_lt_iff.mp ht).1,(div_lt_iff₀ he).mp (max_lt_iff.mp ht).2⟩
  let r : ℝ≥0 := ⟨2*t,by positivity⟩
  let f := (Score2.ind x).scale (r:ℝ)
  let E := D + f.degree
  let y := E.hn.ge t
  have ry : D.Regular y :=
    (Degree.GridAPI.regular_tilt D h f y).mp (E.ef.regular_ge t ((D.pf h).tilt_l2 f))
  have fe : f.degree = r • Degree.cut x := by
    simp only [f,Score2.toScore_scale,Score.degree_scale (Score2.ind x).l2.l1]
    rw [Score2.toScore_ind,Score.degree_ind]
  have form (z) (hz : D z ≠ ⊥) :
      E.net t z = ↑((D z).toReal + 2*t*rk (z ⊓ x) - t*rk z) := by
    rw [Degree.net, EReal.coe_sub,EReal.coe_add,EReal.coe_mul,
      EReal.coe_toReal (D.ne_top _) hz]
    simp only [E,fe,Degree.add_apply,Degree.smul_apply,Degree.cut_apply]
    rfl
  have v : E.net t x ≤ E.net t y := (E.net_le_profit t x).trans_eq (E.net_hn_ge t).symm
  rw [form x hx, form y ry.finite,inf_idem,EReal.coe_le_coe_iff] at v
  have p : t * rdist y x ≤ (D y).toReal - (D x).toReal := by
    rw [rdist,gap,gap,inf_comm x y]
    linarith
  have q : (D y).toReal ≤ c := by
    rw [← EReal.coe_le_coe_iff,EReal.coe_toReal (D.ne_top _) ry.finite]
    exact b _
  refine ⟨y,ry,(mul_lt_mul_iff_right₀ ht).mp (by linarith),?_⟩
  linarith [mul_nonneg ht.le (rdist_nonneg y x)]

private lemma approximates : Approximates := by
  intro _ _ _ _ _ h _ hx _ he
  obtain ⟨y,d,m,g⟩ := via_indicator h hx he
  exact ⟨y,d,m,(sub_lt_self _ he).trans_le g⟩

open Section

theorem recovery {D : DivSys} {F : Fam D} [F.Sound] [Fam.AxisAPI] [Fam.RRAPI]
    (M : F.Model) : Recognition M := by
  refine adapt M ?_ approximates
  intro i _ _ hx hy
  exact M.charge_super i hx.1 hy.1

end OAI.NumberTheory.Langlands.BlochKato.Raw
