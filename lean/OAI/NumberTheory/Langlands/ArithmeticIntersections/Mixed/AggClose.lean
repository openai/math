module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.FerryClose
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Agg.Primed.Ferry

/-!
# Closure of generic aggregation laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

theorem aggAPI : Agg.API where
  laws _ h := Agg.Primed.laws ⟨h, ferry _⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
