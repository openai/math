module

public import OAI.NumberTheory.Langlands.BlochKato.Square.Geometry
import OAI.NumberTheory.Langlands.BlochKato.Square.GeometryProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheoryClosure

/-!
# Square geometry closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

theorem geometryClosed : GeometryTheory := by
  let := divisorTheory
  let := sectionTheory
  exact geometryTheory

end OAI.NumberTheory.Langlands.BlochKato.Square
