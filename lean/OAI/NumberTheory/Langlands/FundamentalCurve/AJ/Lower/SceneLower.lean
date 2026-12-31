module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SceneWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveSlope

import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-! # Testing a lower slope bound at a stage -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


public theorem Lower.product [ActiveAPI] [B.Valid] [T.Valid] {m : Mode}
    {S : Scene y L m} (h : S.Good) {x : (S.bundle X).Cut}
    (hx : (S.bundle X).Rational x) {k : ℝ} (hk : 0 ≤ k)
    (lo : Lower (S.bundle X) x k) :
    T.SlopeLower y (S.see x) (-k) := by
  let e := T.active y
  have := e.regular.coherent
  let D := e.model.degree X
  have de (z) : D z = T.d y z := e.d_cut z
  let t := D.topOpt ⊥ (S.see x) k
  obtain ⟨⟨-,ht⟩,eq⟩ := D.topOpt_mem (bot_le (a := S.see x)) k
  change t ≤ _ at ht
  change D.reward k t = _ at eq
  have ts : (T.stages fun _ => L).mem t := by
    refine T.mem_stages.mpr fun i => T.mem_stage.mpr fun a ha => ?_
    let v := T.here i (1,a)
    have ev : TimeGroup.scale (v y) = 1 := by
      unfold v
      by_cases hi : y = i
      · rw [hi, T.here_self]; exact TimeGroup.scale_one (G := T.K)
      rw [T.here_ne hi, TimeGroup.scale_one]
    have fx : T.act v (S.see x) = S.see x :=
      T.mem_stage.mp (T.mem_stages.mp (h.stage_seen x) i) a ha
    change T.act v t = _
    refine eq_of_le_of_rk_ge (D.le_topOpt ⟨⟨bot_le, ?_⟩, ?_⟩) ((T.act v).rk_app t).ge
    · exact ((T.act v).app_le_app.mpr ht).trans_eq fx
    · rw [← eq, Degree.reward, Degree.reward, de, T.d_act, ev, EReal.coe_one,
        one_mul, (T.act v).rk_app, de]
  obtain ⟨u,ux,cu,a⟩ := lo
  have ub : D (S.see u) = 0 := by rw [de, ← h.degree]; exact cu
  have ur : (S.bundle X).Rational u := by rw [h.rat_seen, ← de, ub]; exact EReal.zero_ne_bot
  have us : S.see u ≤ t := by
    have hb : D ⊥ ≠ ⊥ := D.bot.trans_ne EReal.zero_ne_bot
    refine le_trans (D.le_topOpt (D.mem_opts.mpr ⟨⟨bot_le,le_rfl⟩,fun z hz => ?_⟩))
      (D.topOpt_mono hb bot_le ((S.le_seen ..).mpr ux) k)
    rw [Degree.reward, Degree.reward, ub, de]
    exact add_le_add (T.d_nonpos ..)
      (EReal.coe_le_coe (by exact mul_le_mul_of_nonneg_left (rk_mono hz.2) hk))
  obtain ⟨z,hz⟩ := (h.shows _).mpr ts
  rw [← hz] at ht eq us
  have rz : (S.bundle X).Rational z := by
    rw [h.rat_seen, ← de]
    intro e₀
    rw [D.optVal_bot, Degree.reward, e₀, EReal.bot_add] at eq
    exact (EReal.bot_lt_coe _).ne eq
  have hr (c) (hc : (S.bundle X).Rational c) :
      rk (S.see c) = S.R.rk ((S.bundle X).sat c).obj := by
    rw [S.rk_seen, ← (S.bundle X).rank_fiber, hc.fiber_sat]; rfl
  suffices D.High (S.see x) (-k) by
    simpa only [Degree.High,de,SlopeLower] using this
  rw [D.high_iff, neg_neg, ← D.optVal_bot, ← eq, Degree.reward, Degree.reward, de,
    ← h.degree, de, ← h.degree, rz.d_eq, hx.d_eq, hr _ rz, hr _ hx,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact a _ ((ur.sat_le_sat rz).mpr ((S.le_seen ..).mp us))
    ((rz.sat_le_sat hx).mpr ((S.le_seen ..).mp ht))

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
