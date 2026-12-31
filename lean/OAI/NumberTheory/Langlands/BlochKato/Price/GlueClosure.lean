module

public import OAI.NumberTheory.Langlands.BlochKato.Price.ExchangeMain
import OAI.NumberTheory.Langlands.BlochKato.Price.KioskClosure
import OAI.NumberTheory.Langlands.BlochKato.Price.CounterMain

/-!
# Pricing the external product (closure)
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

variable {k I : Type} [NormedField k] [IsUltrametricDist k] {s t : Set I}

theorem priced_external {C : Room k s} {D : Room k t}
    (overlap : (s ∩ t).Nonempty) (m : C.Match D) : PricedExternal C D :=
  letI := dualityAPI
  Exchange.priced_of kioskAPI overlap m

theorem glueAPI : GlueAPI where
  glue overlap m := (priced_external overlap m).glue

end OAI.NumberTheory.Langlands.BlochKato.Price
