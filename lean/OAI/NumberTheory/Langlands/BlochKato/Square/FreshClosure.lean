module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Fresh
import OAI.NumberTheory.Langlands.BlochKato.Square.FreshProof
import OAI.NumberTheory.Langlands.BlochKato.Square.GeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SatTheoryClosure

/-!
# Fresh geometry closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

theorem freshClosed : FreshTheory := by
  let := geometryClosed
  let := detection
  let := satTheory
  exact freshTheory

end OAI.NumberTheory.Langlands.BlochKato.Square
