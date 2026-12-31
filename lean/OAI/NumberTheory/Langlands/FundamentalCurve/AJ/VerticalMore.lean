module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! # Generic description by section projection -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveWindowCore] [HaveVertical] (A : T.Atlas) [A.Valid]

open Degree.Nudge in
public theorem VerticalMore.make (y : ι) (L : T.Level) :
    VerticalMore A y L where
  stage := by
    intro X x hx w
    have e := A.sections_const y w.property x
    refine ⟨T.mem_stages.mpr fun i => T.mem_stage.mpr fun k hk => ?_, e⟩
    by_cases hi : y = i
    · subst i; exact T.mem_const.mp e _
    · rw [actAt_eq, ← A.sections_act (T.here_ne hi _)]
      congr 1
      exact T.mem_stage.mp (T.mem_stages.mp hx i) k hk
  mono w _ := (A.ledgerOK y).mono w
  clear hx w := (A.ledgerOK y).clear w hx
  exhaust := by
    intro X x hx a b hab
    have V := A.verticalLaws y
    refine squeeze_zero' (Eventually.of_forall fun w => dist_nonneg) ?_ (V.exhaust b hx)
    filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
      (eventually_ge_atTop b.mass)] with w hw
    change b.mass ≤ w at hw
    have P := V.ready hw
    have ea : Arc.Earlier a b := ⟨a.nonneg, a.measurable, hab⟩
    rw [Arc.gCut, inf_comm (A.sections ..), inf_sup_assoc_of_le _ (P.den_le ea X),
      inf_comm ((A.vertical y).den ..), dist_eq_rdist, dist_eq_rdist]
    refine le_trans (le_add_of_nonneg_left (rdist_nonneg _ _)) ((rdist_sup_add_rdist_inf ..).trans ?_)
    rw [rdist_self, add_zero]
  dense := by
    intro X u x v hx _ _ cu cv ux xv ε hε
    let e := T.active y
    have := e.regular.coherent
    let D := e.model.degree X
    have de (z) : D z = T.d y z := e.d_cut z
    obtain ⟨m,hm,h⟩ := ((eventually_gt_atTop 0).and
      (Metric.tendsto_nhds.mp (tendsto_nat D x (e.regular.dense X)) ε hε)).exists
    let n : NNReal := m
    have hp : (0 : ℝ) < n := by simp [n, hm]
    have fixed {z} (hz : D z = 0) : point D n z = z := by
      by_contra h
      have := max_cost D n z z
      rw [cost,hz,dist_self,mul_zero,EReal.coe_zero,add_zero,cost,de] at this
      have := this.trans (add_le_add_left (T.d_nonpos ..) _)
      rw [zero_add, EReal.coe_nonneg] at this
      exact this.not_gt (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) (dist_pos.mpr (Ne.symm h)))
    refine ⟨point D n x, T.mem_stages.mpr fun i => T.mem_stage.mpr fun k hk => ?_,
      (fixed (by rw [de]; exact T.d_eq_zero.mpr cu)).symm.le.trans (monotone D n ux),
      (monotone D n xv).trans (fixed (by rw [de]; exact T.d_eq_zero.mpr cv)).le,
      ?_, (dist_comm ..).trans_lt h⟩
    · let f := T.here i (1,k)
      have h : TimeGroup.scale (f y) = 1 := by
        unfold f
        by_cases q : y = i
        · rw [q, T.here_self]; exact TimeGroup.scale_one (G := T.K)
        · rw [T.here_ne q, TimeGroup.scale_one]
      rw [actAt_eq, ← Degree.Nudge.commute D n x (fun z => T.act f z) ?_
        (fun _ _ => (T.act f).app_le_app.mpr) (fun _ _ => (T.act f).dist_app ..) ?_]
      · exact congrArg _ (T.mem_stage.mp (T.mem_stages.mp hx i) k hk)
      · exact fun z => ⟨T.act f⁻¹ z, by dsimp only; rw [← T.act_mul, inv_mul_cancel, T.act_one]; rfl⟩
      · intro z
        rw [de, de, T.d_act, h, EReal.coe_one, one_mul]
    · rw [← de]
      have := high D n x ⊥ bot_le
      rw [D.bot, zero_add] at this
      exact ((EReal.bot_lt_coe _).trans_le this).ne'

end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
