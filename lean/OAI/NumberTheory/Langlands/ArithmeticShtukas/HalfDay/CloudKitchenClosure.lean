module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen.Delivery
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
import OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen.Dining
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Run
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.HasDonors
import OAI.NumberTheory.Langlands.LatticeModifications.Patchwork.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.GalleyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure

/-! Closure for Dine -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications
open scoped AG.Concrete Concrete

theorem dine [Zenith] : ∀ᶠ t in season, CloudKitchen.Dine t.W := by
  have := Patchwork.sewLaw
  have := Dust.chartKit
  filter_upwards [executed,ground,tendsto_day.eventually CloudKitchen.galley] with t ex g gal
  have := t.g.hasDonors t.W.T.K
  exact CloudKitchen.dine ex.seal g gal

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
