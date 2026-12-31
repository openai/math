module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailboxDay

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete
variable [Zenith]

theorem townhall : ∀ᶠ t in season, Townhall t.W.toAgora t.c := by
  filter_upwards [tendsto_day.eventually Day.census_basic,
    tendsto_day.eventually Day.ecology,
    tendsto_day.eventually Day.mailbox] with t basic ecology letters
  let W (d : Donor t.W.T.K) (hd : d.p ∉ t.g.S₀) :=
    ecology.warranty (W := t.day.W) d.p (t.g.strong d.p hd) d.eval (t.W.scope d hd)
  exact {
    basic := basic
    warranty := W
    slot d hd := (letters d.p (t.g.strong d.p hd) d.eval _ (W d hd)).toSlot }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
