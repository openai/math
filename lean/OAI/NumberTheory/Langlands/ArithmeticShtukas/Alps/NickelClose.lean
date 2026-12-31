module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.NickelSummons.Nickel
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.SponsorClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Story.FanfareClosure

/-!
Closure for NickelSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] sponsorSummons

theorem nickelSummons : NickelSummons := by
  exact ⟨fun sep σ run => run.nickelCL (SponsorSummons.sponsor sep σ run)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
