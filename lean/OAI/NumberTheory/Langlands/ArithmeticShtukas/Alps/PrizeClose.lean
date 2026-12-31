module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeSummons.Prize
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.AgenClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.NickelClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.SponsorClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.PrizeClosure

/-!
Closure for PrizeSummons.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

attribute [local instance] agenSummons nickelSummons sponsorSummons

theorem prizeSummons : PrizeSummons := by
  constructor
  · intro _ _ _ _ _ _ _ F _ _ S B p l y I U m t _ g s f Flt c μ x d r H sep σ h le
    have run : Story μ c (h.bare c H) := .bare h H le
    exact h.prize ((AgenSummons.manor run).basic _) (NickelSummons.nickel sep σ run)
  · exact fun sep σ pays k => fun h =>
      pays.powered h (SponsorSummons.sponsor sep σ (.paid _ pays k h))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
