module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Honor
public import OAI.NumberTheory.Langlands.LatticeModifications.BoothService
import OAI.NumberTheory.Langlands.LatticeModifications.BoothAPI.BoothClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay
public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
import OAI.NumberTheory.Langlands.LatticeModifications.Sunset.Evening
import OAI.NumberTheory.Langlands.Earnings
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete
variable [Zenith]

theorem mailbox : ∀ᶠ t in season, ∀ (p : Townhall t.W.toAgora t.c)
    d hd, (p.warranty d hd).tape.Mailbox (t.W.fleet d.p) (t.c.emblem (t.W.scope d hd)) := by
  filter_upwards [tendsto_day.eventually Day.mailbox] with t letter p d hd
  exact letter d.p (t.g.strong d.p hd) d.eval (t.W.scope d hd) (p.warranty d hd)

theorem serves : ∀ᶠ t in season, ∀ (p : Townhall t.W.toAgora t.c)
    d hd, (p.slot d hd).Serves (t.c.emblem (t.W.scope d hd)) := by
  have := BoothAPI.proved
  filter_upwards [mailbox] with t letter p d hd
  exact BoothAPI.serve _ (letter p d hd)

theorem hired : ∀ᶠ t in season, ∀ (p : Townhall t.W.toAgora t.c)
    d hd, (p.sash d hd).Hired t.c := by
  have := haveBridge
  exact Eventually.of_forall fun t p d hd =>
    (p.accepted d hd).hired ((t.W.scope d hd).portrait Unit)

theorem enamel : ∀ᶠ t in season, ∀ (_p : Townhall t.W.toAgora t.c)
    d hd, ∃ B : ((t.W.scope d hd).twilight ((t.W.scope d hd).moon t.c.min)).Tables, B.Enamel t.c := by
  exact Eventually.of_forall fun _t p _ _ => Sunset.tables p.basic le_rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
