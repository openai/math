module

public import OAI.NumberTheory.Langlands.Degree.HN
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Degree.HNMean
import OAI.NumberTheory.Langlands.Score.RankedLaw
import OAI.Probability.Langlands.Call

/-! # Identifying prefixes by rank and degree when profit is known -/

public section

namespace OAI.NumberTheory.Langlands.Degree

open Probability.Langlands

variable {L M : Type*}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Degree L} {E : Degree M}

theorem profit_eq_iff_law_eq : E.profit = D.profit ↔ E.hn.law = D.hn.law := by
  constructor
  · intro he
    refine measure_ext_of_callPayoff E.hn_l1 D.hn_l1 (fun t => ?_)
    rw [← E.profit_eq_callPayoff, ← D.profit_eq_callPayoff, he]
  · intro he
    funext t
    rw [E.profit_eq_callPayoff, D.profit_eq_callPayoff, he]

variable (he : E.profit = D.profit) {t : ℝ}
include he

omit [CutOK L] in
theorem IsOpt.match_of_profit {x : L} (hx : D.IsOpt t x) {y : M}
    (hr : rk y = rk x) (hd : D x ≤ E y) :
    E.IsOpt t y := by
  rw [isOpt_iff, he, hr, ← hx.degree_eq]
  exact hd

theorem match_ge {y : M}
    (hr : rk y = rk (D.hn.ge t)) (hd : D (D.hn.ge t) ≤ E y) :
    E.hn.ge t = y := by
  symm
  have h := (D.opt_hn_ge t).match_of_profit he hr hd
  refine h.le_hn_ge.eq_or_lt.resolve_right (fun hy => (rk_strictMono hy).ne ?_)
  rw [hr, ← Score.law_real_Ici, ← Score.law_real_Ici, profit_eq_iff_law_eq.mp he]

theorem match_gt {y : M}
    (hr : rk y = rk (D.hn.gt t)) (hd : D (D.hn.gt t) ≤ E y) :
    E.hn.gt t = y := by
  have h := (D.opt_hn_gt t).match_of_profit he hr hd
  refine h.hn_gt_le.eq_or_lt.resolve_right (fun hy => (rk_strictMono hy).ne ?_)
  rw [hr, ← Score.law_real_Ioi, ← Score.law_real_Ioi, profit_eq_iff_law_eq.mp he]

end OAI.NumberTheory.Langlands.Degree
