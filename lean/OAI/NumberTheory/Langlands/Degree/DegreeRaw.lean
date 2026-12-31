module

public import OAI.NumberTheory.Langlands.FuelProfit
public import OAI.NumberTheory.Langlands.Degree.DegreeSlice
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
A degree induces a raw degree on its effective domain.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] (D : Degree L)

def rawP (x) := D x ≠ ⊥
def rawD (x) := (D x).toReal

theorem coe_rawD {x} (h : D.rawP x) : (D.rawD x : EReal) = D x := D.coe_of_ne_bot h

theorem rawD_top : D.rawD ⊤ = D.total := rfl

theorem goodRaw : GoodRaw D.rawP D.rawD where
  bot := D.bot_ne_bot
  top := D.top_ne_bot
  zero := by simp [rawD]
  bounded := by
    obtain ⟨c, hc⟩ := D.bounded
    refine ⟨c, fun x hx => ?_⟩
    rw [← EReal.coe_le_coe_iff, D.coe_rawD hx]
    exact hc x
  sup hx hy := (D.finite_sup_inf hx hy).1
  inf hx hy := (D.finite_sup_inf hx hy).2
  supermod hx hy := by
    obtain ⟨hs, hi⟩ := D.finite_sup_inf hx hy
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_add, D.coe_rawD hx, D.coe_rawD hy,
      D.coe_rawD hs, D.coe_rawD hi]
    exact D.supermod ..

theorem isRaw : IsRaw D.rawP D.rawD := D.goodRaw.toIsRaw

theorem rawProfit_eq [CutOK L] (t) :
    rawProfit D.rawP D.rawD t = D.profit t := by
  apply le_antisymm
  · refine D.isRaw.profit_le (fun x hx => ?_)
    rw [← EReal.coe_le_coe_iff, EReal.coe_sub, D.coe_rawD hx]
    exact D.net_le_profit t x
  · refine D.profit_le (fun x => ?_)
    by_cases hx : D x = ⊥
    · rw [(D.net_eq_bot t x).mpr hx]
      exact bot_le
    rw [net, ← D.coe_rawD hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact D.isRaw.net_le hx _

end OAI.NumberTheory.Langlands.Degree
