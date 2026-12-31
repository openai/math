module

public import OAI.NumberTheory.Langlands.BlochKato.Square.StudioTheory
public import OAI.NumberTheory.Langlands.BlochKato.Section.IntFam
public import OAI.NumberTheory.Langlands.BlochKato.Section.Extension
public import OAI.NumberTheory.Langlands.BlochKato.Section.Aut
import OAI.NumberTheory.Langlands.BlochKato.Square.StudioProof
import OAI.NumberTheory.Langlands.BlochKato.Square.GeometryClosure
import OAI.NumberTheory.Langlands.BlochKato.Square.SeamProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmplificationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DivisorTheoryClosure

/-!
# Square Studio bridge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section ArithmeticIntersections.Packet

theorem studioBridge
    (hu : HasHulls) (hs : HasSymLifts) (he : HasExtLifts) : StudioTheory := by
  let := divisorTheory
  let := geometryClosed
  let := zoomExists
  let := zoomGeometry
  let := seamTheory
  let := amplification
  exact studioProof hu hs he

end OAI.NumberTheory.Langlands.BlochKato.Square
