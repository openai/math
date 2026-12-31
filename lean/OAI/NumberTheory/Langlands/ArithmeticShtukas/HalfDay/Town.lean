module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Each
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.CapRefund
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Sky

/-!
# Absolute cap wages at each estate
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay

open LatticeModifications _root_.Filter
open scoped AG.Concrete Concrete
variable [Zenith]

public theorem eventually_firm : ∀ᶠ t in season, t.Each fun x =>
    ∃ y : CapPrint t.W.street.D t.W.street.R x.galaxy, y.Firm ∧
      ∀ d hd, (t.W.street.Q d hd).CapRefund d (t.W.street.r d hd) (x.a d hd) y := by
  filter_upwards [skylight] with t sky p b e
  obtain ⟨y,h,k,-⟩ := sky p b e
  exact ⟨y,h,k⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
