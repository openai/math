module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Rations
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Aurum

/-! # HalfDay amber law -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

open scoped AG.Concrete Concrete

theorem HalfDay.amber [Zenith] : ∀ᶠ (t : HalfDay) in HalfDay.season, ∀ d hd y,
    (t.W.t d hd).AmberGold (t.W.scope d hd) y (t.c.emblem (t.W.scope d hd)) := by
  filter_upwards [HalfDay.tendsto_day.eventually Day.ecology] with t h
  exact t.W.amber h

end OAI.NumberTheory.Langlands.ArithmeticShtukas
