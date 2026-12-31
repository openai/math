module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.CloudKitchen.Delivery
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.CloudKitchenClosure
import OAI.NumberTheory.Langlands.Ribbon.Closure

/-! Closure for writing the prefix -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
open LatticeModifications
open scoped AG.Concrete Concrete

public theorem dinner [Zenith] :
    ∀ᶠ t in HalfDay.season, CloudKitchen.Dining t.W := by
  have := Ribbon.api
  filter_upwards [HalfDay.dine] with t h
  exact CloudKitchen.invite t.W (Vitrine.valid_bias _) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
