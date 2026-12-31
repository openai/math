module

public import OAI.NumberTheory.Langlands.BlochKato.S7.Desk
import OAI.NumberTheory.Langlands.BlochKato.S7.Desk.Ready.GridLimit
import OAI.NumberTheory.Langlands.RankedSamples
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.Concave.MoreauSlope
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.FuelProfit

/-!
# Optimizer theorem from readiness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.S7

open Set _root_.Filter Topology
open scoped ENNReal NNReal

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Desk.Ready

open Probability.Langlands

variable {S : Desk L} (h : S.Ready)
variable [Degree.GridAPI.{0}]
include h

variable [Degree.EnergyAPI.{0}]

private theorem largest {a : ℝ≥0} (ha : 0 < a) (X z) :
    IsGreatest
      {x | S.ok x ∧ ∀ y, S.ok y → S.objective a X z y ≤ S.objective a X z x}
      ((S.P a X).ge z) := by
  let D := S.D none
  let T := a • D + X.degree
  let x := (S.P a X).ge z
  have ha' : 0 < (a : ℝ) := ha
  have neat : S.neat x :=
    (h.neat_mix _).mp
      ((D.sf (h.l2 _)).regular_level (S.φ.regular_prox ha' X) ((S.P a X).ge_mem_levelSet z))
  have base := h.pf none
  have en : T.hn.L2 := ((a • D).pf (base.smul_l2 a)).tilt_l2 X
  have p : S.P a X = T.hn2 := base.prox ha X
  have tx : x = T.hn.ge z := by rw [← T.hn2_eq en,← p]
  have le (y) (hy : S.ok y) : (S.objective a X z y : EReal) ≤ T.net z y := by
    unfold T Degree.net objective
    rw [Degree.add_apply,Degree.smul_apply,Score.degree_apply X.l2.l1]
    rw [EReal.coe_sub,EReal.coe_add,EReal.coe_mul]
    exact EReal.sub_le_sub
      (add_le_add (mul_le_mul_of_nonneg_left (h.under _ hy) (EReal.coe_nonneg.mpr ha'.le)) le_rfl) le_rfl
  have eq : (S.objective a X z x : EReal) = T.profit z := calc
    _ = T.net z x := by
      unfold T D Degree.net objective
      rw [Degree.add_apply,Degree.smul_apply,Score.degree_apply X.l2.l1,h.accurate _ neat]
      simp
    _ = _ := tx.symm ▸ T.net_hn_ge z
  have ok := h.neat_ok neat
  refine ⟨⟨ok,fun y hy => EReal.coe_le_coe_iff.mp
      (((le y hy).trans (T.net_le_profit _ _)).trans_eq eq.symm)⟩, fun y hy => ?_⟩
  have opt : T.IsOpt z y :=
    le_antisymm (T.net_le_profit ..)
      (eq.symm.le.trans ((EReal.coe_le_coe_iff.mpr (hy.2 _ ok)).trans (le y hy.1)))
  exact opt.le_hn_ge.trans_eq tx.symm

omit [Degree.EnergyAPI.{0}] in
private theorem p_zero : S.P 1 0 = (S.D none).hn2 := by
  simpa using (h.pf none).prox zero_lt_one 0

private theorem calls (z : ℝ) :
    rawProfit S.ok (S.d none) z = callPayoff (S.P 1 0).law z := by
  let D := S.D none
  have en := h.l2 none
  rw [h.p_zero,(S.D none).hn2_eq en,← (S.D none).profit_eq_callPayoff]
  have raw := (h.raw none).toIsRaw
  apply le_antisymm
  · refine raw.profit_le fun x hx => EReal.coe_le_coe_iff.mp (le_trans ?_ (D.net_le_profit z x))
    rw [EReal.coe_sub]
    exact EReal.sub_le_sub (h.under _ hx) le_rfl
  · have neat := (h.neat_mix _).mp (D.ef.regular_ge z en)
    refine le_trans ?_ (raw.net_le (h.neat_ok neat) z)
    rw [← EReal.coe_le_coe_iff,EReal.coe_sub, ← h.accurate none neat]
    exact (D.net_hn_ge z).ge

theorem notice : S.Notice where
  toRelaxation := h.relaxation
  first := S.φ.slopeLe_prox
  second ht _ _ hx := hx.speed_le ht
  gap {t} ht X Y hy := by
    rw [dist_comm Y]
    unfold P
    linarith [S.φ.gap' ht X hy]
  contract := S.φ.dist_prox
  small := h.small
  max {t} ht := h.largest (a := ⟨t,ht.le⟩) ht
  hn := h.p_zero
  calls := h.calls
  cuts hx _ C := h.cuts C hx
  round := Degree.GridAPI.samples_point
  limit := h.limit
  grid_limit := h.grid_limit

end Desk.Ready

end OAI.NumberTheory.Langlands.BlochKato.S7
