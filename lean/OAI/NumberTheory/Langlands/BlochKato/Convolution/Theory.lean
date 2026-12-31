module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track
public import OAI.NumberTheory.Langlands.BlochKato.Square.Payload
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Stage.StageSlots

/-!
# Convolution theorem interface

See `Track` for the bound itself.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open Analysis.Langlands

open ArithmeticIntersections.Packet

/-- Convolution bound for effective null tests, in a packet system
with the saturation and pricing payload. -/
class Theory : Prop where
  bound {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
    [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {S : Space}
    (T : Stage G ℝ S) {M : Age.Score G} (h : Square.Payload T.slots M)
    (hs : GaugeSat S (Set.range T.gauge)) {U : Age G}
    (hu : 0 ≤ U) (hn : M.Null U) :
    ConvolutionBound T.slots (T.gauge 0) U

export Theory (bound)

end OAI.NumberTheory.Langlands.BlochKato.Convolution
