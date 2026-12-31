module

public import OAI.NumberTheory.Langlands.BlochKato.Raw.Tablet
import OAI.NumberTheory.Langlands.Degree.HN

/-!
# Faithful cells from exact endpoints
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Raw

open MeasureTheory
open scoped ENNReal

namespace Tablet

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

private lemma largest (D : Degree L) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z, ↑(D.profit t - δ) ≤ D.net t z → gap z (D.hn.ge t) < ε := by
  let := Ranked.metricSpace L
  obtain ⟨s,d,st⟩ := ((Metric.tendsto_nhds.mp (D.hn.tendsto_ge_left t)
    (ε/2) (by positivity)).and self_mem_nhdsWithin).exists
  change s < t at st
  change rdist .. < _ at d
  have pos := sub_pos.mpr st
  refine ⟨(t-s)*(ε/2), by positivity, fun z hz => ?_⟩
  have g := (((add_le_add_left hz _).trans
    ((D.opt_hn_ge s).inf_gain t z)).trans (D.net_le_profit _ _))
  rw [← EReal.coe_add, EReal.coe_le_coe_iff] at g
  have b : gap z (D.hn.ge s) ≤ ε/2 := (mul_le_mul_iff_right₀ pos).mp (by linarith)
  linarith [gap_triangle z (D.hn.ge s) (D.hn.ge t),
    gap_le_rdist (D.hn.ge s) (D.hn.ge t)]

variable {D : Degree L} {T : Tablet L} (h : T.Fits D)
variable {x y : L} (hx : T.Seal D x) (hy : T.Seal D y) (xy : x ≤ y)
include h hx hy

omit [CutOK L] in
private lemma test (t : ℝ) (z : RankIcc xy) (hz : T.good z.val) :
    ↑(T.ask x t z.val) ≤ (D.slice' xy).net (-t) z := by
  rw [Degree.net, Degree.slice'_apply _ hx.finite hy.finite, hx.eq, RankIcc.rk_eq]
  rw [ask, neg_mul, EReal.coe_neg, sub_eq_add_neg _ (-_), neg_neg,
    EReal.coe_add, EReal.coe_sub]
  simp only [sub_eq_add_neg]
  gcongr
  exact h.le hz

private lemma attain (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z, T.good z ∧ x ≤ z ∧ z ≤ y ∧
      rdist z ((D.slice' xy).hn.ge (-t)).val < ε ∧
      (D.slice' xy).profit (-t) - ε < T.ask x t z := by
  let w := (D.slice' xy).hn.ge (-t)
  have e := ((D.slice' xy).opt_hn_ge (-t)).degree_eq
  change (D.slice' xy) w = _ at e
  rw [RankIcc.rk_eq, Degree.slice'_apply _ hx.finite hy.finite, hx.eq] at e
  have e := congrArg (· + (T.bill x : EReal)) e
  rw [EReal.sub_add_cancel, ← EReal.coe_add] at e
  have p := abs_nonneg t
  have pos : 0 < |t|+1 := by positivity
  obtain ⟨z,hz,xz,zy,d,b⟩ := h.clip hx hy (by rw [e]; exact (EReal.bot_lt_coe _).ne') w.2 w.3
    (show 0 < ε / (|t|+1) by positivity)
  refine ⟨z,hz,xz,zy,d.trans_le (div_le_self hε.le (by linarith)), ?_⟩
  rw [e, EReal.toReal_coe] at b
  have v : -( |t| * (ε / (|t|+1))) ≤ t * (rk z - rk w.val) := by
    apply neg_le.mp
    exact (neg_le_abs _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_rk_sub_le_rdist _ _).trans d.le) p)
  unfold ask
  linarith [div_mul_cancel₀ ε pos.ne']

theorem Fits.cell [Degree.EnergyAPI.{0}] : T.FaithfulCell D xy := by
  have call' (t) : IsLUB ((T.ask x t) '' {z | T.good z ∧ x ≤ z ∧ z ≤ y}) ((D.slice' xy).profit (-t)) := by
    constructor
    · rintro _ ⟨z,⟨hz,xz,zy⟩,rfl⟩
      exact EReal.coe_le_coe_iff.mp ((test h hx hy xy t ⟨z,xz,zy⟩ hz).trans (Degree.net_le_profit ..))
    · intro b hb
      by_contra! e
      obtain ⟨z,hz,xz,zy,_,a⟩ := attain h hx hy xy t (sub_pos.mpr e)
      rw [sub_sub_cancel] at a
      exact a.not_ge (hb ⟨z,⟨hz,xz,zy⟩,rfl⟩)
  have c t : T.call x y t = _ := (call' t).csSup_eq ⟨_,x,⟨hx.good,le_rfl,xy⟩,rfl⟩
  refine ⟨hx,hy,call',?_,?_,?_⟩
  · intro t ε e
    rw [c]
    exact attain h hx hy xy t e
  · intro t ε e
    obtain ⟨δ,pos,v⟩ := largest (D.slice' xy) (-t) e
    refine ⟨δ,pos,fun z hz xz zy a => ?_⟩
    rw [c] at a
    have u := v _ ((EReal.coe_le_coe_iff.mpr a.le).trans (test h hx hy xy t ⟨z,xz,zy⟩ hz))
    rwa [gap, RankIcc.rk_eq, RankIcc.rk_eq, sub_sub_sub_cancel_right] at u
  · rw [energy,D.sliceEnergy_eq _ hx.finite hy.finite,(D.slice' xy).ef.energy_eq]
    simp only [c,neg_neg,ask,Degree.loss,D.total_slice' _ hx.finite hy.finite,
      hx.real,hy.real,RankIcc.rk_eq]
    rfl

end Tablet

end OAI.NumberTheory.Langlands.BlochKato.Raw
