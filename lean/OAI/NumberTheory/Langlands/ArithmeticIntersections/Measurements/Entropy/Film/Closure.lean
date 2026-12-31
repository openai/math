module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Payload
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tray.Quote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Boost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Tree.PrefixTree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Stencil.Token
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Film.Combine

/-!
# Film resolution yields payloads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

theorem payloads : Payloads :=
  let r : Resolution := Boost.resolution Tray.bounded
  Combine.payloads (Tree.encode r) (Stencil.token r)

end Film
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
