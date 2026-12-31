module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Accounts
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Staff
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sash.Hired.Lag

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete
open scoped Staff
variable [Zenith]

theorem comfort : ∀ᶠ t in season, t.Each Estate.Comfort := by
  filter_upwards [serves, hired] with t serve hire p b _e d hd A B X h
  exact (hire p d hd).lagLodge (serve p d hd)
    (t.g.grant _ (b.weight (t.W.scope d hd))) .direct h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
