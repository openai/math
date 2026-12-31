module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Singleton
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.OptimizerLaws

/-!
# Quotient deviation along a core

Translation of quotient deviation follows from translation of interval optimizer
values. Uncharged case of P1 optimizer translation.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac


variable {R : Arith} [Ambient R]

lemma interval_quotient {B : R.Bundle} {K : B.Cut} (hk : B.Rational K) (w : ℝ) :
    B.degree.optVal K ⊤ w =
      ↑(hk.quotBundle.degree.capacity ⊤ w + (hk.subbundle.deg + w * rk K)) := by
  rw [EReal.coe_add, ← Degree.optVal_bot]
  apply le_antisymm
  · refine iSup₂_le (fun X hx => ?_)
    have he := VTape.reward_pull hk.ses w (K.proj.push X)
    rw [Mor.pull_push, Sb.ker_proj, sup_eq_left.mpr hx.1] at he
    exact he.le.trans (add_le_add
      (Degree.reward_le_optVal _ ⟨bot_le, le_top⟩ _) le_rfl)
  · let Y := hk.quotBundle.degree.topOpt ⊥ ⊤ w
    rw [← (hk.quotBundle.degree.topOpt_mem bot_le w).2]
    have he := VTape.reward_pull hk.ses w Y
    rw [Sb.ker_proj] at he
    rw [← he]
    refine B.degree.reward_le_optVal ⟨?_,le_top⟩ w
    have hlo := K.proj.pull_mono (bot_le (a := Y))
    rwa [Mor.pull_bot, Sb.ker_proj] at hlo

variable {G : Type} [Group G] [TopologicalSpace G]
  {p : PrimePlaces R} {s : Sample p G} {B : R.Bundle}
  (hs : s.OptimizerLaws) {K : B.Cut} (h : s.Core B K)
include hs h

lemma rational_act (hk : B.Rational K) (z : TimeGroup G) :
    B.Rational (s.act B z K) :=
  Bundle.d_ne_bot.mp ((hs.finite_act h z).mpr (Bundle.d_ne_bot.mpr hk))

variable [IsTopologicalGroup G]

lemma quotient_dev_act (hk : B.Rational K) (z : TimeGroup G)
    (hz : B.Rational (s.act B z K)) (v : ℝ) :
    hz.quotBundle.dAbs (scale z * v) = scale z * hk.quotBundle.dAbs v := by
  have dr := hs.d_act h z
  rw [hz.d_eq_subbundle, hk.d_eq_subbundle, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at dr
  have prob : s.Problem B K ⊤ [] :=
    ⟨h, hs.core_top h.neutral, le_top, Bundle.d_ne_bot.mpr hk, by simp⟩
  have he := hs.optVal_act prob z (-v)
  rw [hs.toAction.act_top h.neutral, show s.actTilt B z [] = [] from rfl,
    CutTilt.charges_nil, add_zero, interval_quotient hz, interval_quotient hk,
    ← EReal.coe_mul, EReal.coe_eq_coe_iff, hs.rk_act h, dr, mul_neg,
    Degree.capacity_top, Degree.capacity_top, neg_neg, neg_neg] at he
  have pr : hz.quotBundle.degree.profit (scale z * v) =
      scale z * hk.quotBundle.degree.profit v := by
    linarith only [he]
  simp only [Bundle.dAbs, Bundle.dNeg, Bundle.dPlus_eq_profit]
  rw [pr, hz.quotBundle_deg, hk.quotBundle_deg, dr, h.neutral.deg,
    quotient_rank, quotient_rank, hs.rk_act h]
  ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
