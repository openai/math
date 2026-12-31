module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenLoc
public import OAI.NumberTheory.Langlands.Base.Regular
import OAI.NumberTheory.Langlands.SectorAPI

/-! # Playing in a fixed sector -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
open EN Meters

variable {K : LabelKit} {B : Base} [B.Regular] [B.R.Grouping] [B.R.GroupingEval]
    {N : Sky K B.R} [N.Grouped] [N.Good] {S : Script K}
    {M : Screen B N S} {E r m} (h : M.Valid E r m)
    {p : Nat.Primes} (hp : p ∈ E) {F : GField} {w : FinPlace F} (hw : w.p = p)
include h hp hw

theorem goodAt_loc_sector :
    (M.loc p (B.place F (.finite w))).GoodAt r m (.sector F w) := by
  have hv := B.subsector_prime hw
  exact h.goodAt_loc hp hv (fun ω => B.sector_eq_iff.mpr (hv.eval.picks_expand ω))

theorem goodAt_evalLoc_sector (ω : (B.place F (.finite w)).Eval) :
    (M.evalLoc p ω).GoodAt r m (.sector F w) := by
  have hv := B.subsector_prime hw
  exact h.goodAt_evalLoc hp hv ω (B.sector_eq_iff.mpr (hv.eval.picks_expand ω))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.Valid
