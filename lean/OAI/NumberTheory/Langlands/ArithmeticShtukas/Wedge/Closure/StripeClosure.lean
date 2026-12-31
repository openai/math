module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Lace
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Stitch
import OAI.NumberTheory.Langlands.BUP.UltraClosure

/-! # StripeLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

attribute [local instance]
  BUP.law_closed

theorem Closure.stripeLaw : StripeLaw := by
  exact Wedge.stripeLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
