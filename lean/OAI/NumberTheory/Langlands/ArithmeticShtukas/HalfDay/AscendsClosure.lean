module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Comparison
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.TempestClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Budget
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.CourseClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.GenerousClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.YawlClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.ClaimClosure

/-!
# Ketch upper: vertical traversal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete

variable [Zenith]

open scoped MotionKit

theorem eventually_ascends :
    ∀ᶠ t in season, t.Each Estate.Ascends := by
  let := rankQuotients.{0}
  let := ticketKit
  let := motionKit
  let := Emission.bareDepotLaw
  filter_upwards [cumulus, eventually_light, eventually_generous, eventually_budgeted,
    eventually_course, tranquil] with t weather lamps gen bud course tranquil
  intro p b e
  have cash := bud p b e
  exact Estate.ascends weather lamps cash.sunny (fun d hd => (p.warranty d hd).polished)
    (gen p b e) cash.trials (course p b e) (tranquil p b e)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
