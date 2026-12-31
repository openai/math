module

public import OAI.NumberTheory.Langlands.BlochKato.Engine.PrefixAPI
import OAI.NumberTheory.Langlands.BlochKato.Engine.SpanBills
import OAI.NumberTheory.Langlands.EN.EmitterClosure

/-!
Closure of prefix coercivity via emitter heat splitting.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

theorem prefixAPI : PrefixAPI := by
  have := EN.emHeatTheorem
  exact api_of_em_heat

end OAI.NumberTheory.Langlands.BlochKato.Engine
