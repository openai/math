module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.SponsorSummons.Sponsor
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CeramicClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.CindersClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.SponsorClosure

/-!
Closure for SponsorSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] agenSummons ceramicSummons cindersSummons

theorem sponsorSummons : SponsorSummons := by
  exact ⟨fun sep σ run =>
    Arena.sponsor (AgenSummons.agen run) (CeramicSummons.vitrified σ run)
      (CindersSummons.burnished sep σ run)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
