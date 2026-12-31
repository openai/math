module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Calendar

import OAI.NumberTheory.Langlands.ArithmeticShtukas.KetchJourney
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.EntitlementClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Install
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.InspiredClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Home
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Era activation of single-donor journeys

Before polar light. See the Journeys chapter.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

namespace HalfDay

open FundamentalCurve

theorem eventually_journey : ∀ᶠ t in season, t.Each fun x =>
    x.Steps ∧ (Estate.PoleLit t.W → x.Course) := by
  have := themeGrow
  have := cableKit
  have := Price.InitialAPI.proved
  have := Lab.BookLaw.proved
  have := ticketKit
  have := Emission.bareDepotLaw
  have := HaveDiagActual.proved
  filter_upwards [eventually_entitled, executed, comfort] with t rights ex cash p b e
  have := t.W.inspired
  have : t.W.Reception := t.W.reception (fun d h => (t.W.engagement d h).toValid) t.W.wind
  exact Estate.Entitled.journey (@rights p b e) (fun _ _ => Tower.Lock.canFold _)
    ex.seal ex.sunny (cash p b e)

end HalfDay
end OAI.NumberTheory.Langlands.ArithmeticShtukas
