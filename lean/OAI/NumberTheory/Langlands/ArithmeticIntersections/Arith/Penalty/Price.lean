module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.CBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! Cost bounds and scaling -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

variable {R : Arith} {U V : R.Bundle}

theorem nonneg_rank (U : R.Bundle) : 0 ≤ U.rank := rank_nonneg _ _

section coherent
variable [Coherent R]

theorem dPlus_zero (hu : U.Neutral) : U.dPlus 0 = 0 := by
  rw [dPlus_eq_profit, hu.profit_zero]

theorem d_le_dPlus (U : R.Bundle) (T : U.Cut) : U.d T ≤ U.dPlus 0 := by
  simpa using U.net_le_dPlus 0 T
end coherent

section pricing

variable [ChargeTensorAPI] [Ambient R]

theorem dPlus_l (hu : U.Neutral) (V : R.Bundle) (t : ℝ) :
    (U.tensor V).dPlus t = U.rank * V.dPlus t := by
  rw [dPlus_eq_profit, dPlus_eq_profit]
  simpa only [CutTilt.refMap_nil, CutTilt.degree_nil, add_zero] using hu.profit_bonus_tLeft V [] t

theorem dPlus_r (U : R.Bundle) (hv : V.Neutral) (t : ℝ) :
    (U.tensor V).dPlus t = V.rank * U.dPlus t := by
  rw [dPlus_eq_profit, dPlus_eq_profit]
  simpa only [CutTilt.refMap_nil, CutTilt.degree_nil, add_zero] using hv.profit_bonus_tRight U [] t

theorem dAbs_r (U : R.Bundle) (hv : V.Neutral) :
    (U.tensor V).dAbs 0 = V.rank * U.dAbs 0 := by
  have h := hv.d_tRight U ⊤
  rw [AF.sub_top, d_top, d_top, ← EReal.coe_mul, EReal.coe_eq_coe_iff] at h
  rw [dAbs, dAbs, dNeg, dNeg, dPlus_r U hv, h]; ring

namespace Query

variable (q : Query R)

theorem expense (U : R.Bundle) (T : (q.P.tensor U).Cut) :
    (q.P.tensor U).d T ≤ ↑(q.P.rank * U.dPlus 0 : ℝ) := by
  simpa only [dPlus_l q.hp] using d_le_dPlus (q.P.tensor U) T

variable {q} {T : (q.P.tensor U).Cut} {l m : ℝ}

theorem Fit.limit (h : q.Fit l m U T) : m * U.rank + l * q.err T ≤ 0 := by
  have := EReal.coe_le_coe_iff.mp (le_trans h (q.expense U T))
  linarith

theorem Fit.nonpos (h : q.Fit l m U T) (hu : 0 < U.rank) (hl : 0 ≤ l) :
    m ≤ 0 :=
  nonpos_of_mul_nonpos_left
    ((le_add_of_nonneg_right (mul_nonneg hl (q.err_nonneg T))).trans h.limit) hu

theorem Post.nonpos {r : ℝ} (h : q.Post l m r) (hl : 0 ≤ l) : m ≤ 0 := by
  obtain ⟨_, _, _, r, f, _⟩ := h
  exact f.nonpos (by rw [r]; exact zero_lt_one) hl

end Query
end pricing

theorem rank_product (U V : R.Bundle) :
    (U.tensor V).rank = U.rank * V.rank := rank_tensor _ _ _

namespace Query

variable {q : Query R} {l m m' : ℝ}

theorem Fit.mono {T} (h : q.Fit l m U T) (hm : m' ≤ m) :
    q.Fit l m' U T :=
  le_trans (EReal.coe_le_coe_iff.mpr
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right hm (nonneg_rank U)) _) _)) h

theorem Hit.mono {Y} (h : q.Hit l m Y) (hm : m' ≤ m) :
    q.Hit l m' Y :=
  le_trans (EReal.coe_le_coe_iff.mpr (add_le_add_left hm _)) h

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
