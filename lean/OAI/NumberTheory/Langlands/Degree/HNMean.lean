module

public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.NumberTheory.Langlands.ScoreLaw
public import OAI.Probability.Langlands.ProbabilityDefs
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.Probability.Langlands.CallSecants.CallRep

/-!
# Mean and call-payoff formulae for HN slopes
-/

namespace OAI.NumberTheory.Langlands.Degree

open Probability.Langlands

open Filter Topology

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

private theorem rep : D.hn.L1 ∧ D.hn.mean = D.total ∧ callPayoff D.hn.law = D.profit := by
  have hc : CallSecants D.hn.law D.profit := by
    refine CallSecants.of_closed fun a b _ => ?_
    rw [Score.law_real_Ioi, Score.law_real_Ici]
    constructor
    · linarith [(D.opt_hn_gt a).secant b]
    · linarith [(D.opt_hn_ge b).secant a]
  refine hc.represent D.tendsto_profit_atTop ?_
  simpa only [Score.law_real_univ, mul_comm (rk _)] using D.tendsto_profit_atBot

public theorem hn_l1 : D.hn.L1 := D.rep.1

@[simp] public theorem mean_hn : D.hn.mean = D.total := D.rep.2.1

public theorem profit_eq_callPayoff (t : ℝ) :
    D.profit t = callPayoff D.hn.law t :=
  congrFun D.rep.2.2.symm t

end OAI.NumberTheory.Langlands.Degree
