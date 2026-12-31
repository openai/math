module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Print
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TransferAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Book.Aligned
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.TransferProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveTapeTransfer.ClosureTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Rich
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.EnergizationClosure

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Packet

variable {R : Arith} [Arith.Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
variable {l : t.Label G} {m : PrimeMotion P G}

attribute [local instance]
  Packet.stabilization Packet.certification HaveTapeTransfer.proved

/-- Stabilized height (`transfer:height`), including the explicit
triangle formula for the energy on Jordan profiles, and axis corner
isomorphism to fresh slots. -/
public theorem Tape.Label.Phase.transfer_height_aligned (v : l.Phase m) :
    (∃ B : Imprint.Book G, B.Aligned ∧ ∃ N, B.Reads l.source.height l.energy N) ∧
    HasAffineHeight l.source.height l.energy ∧ IsEnergy l.energy := by
  obtain ⟨S,T,i,r,e⟩ := v.aligned_stage
  obtain ⟨B, a, k⟩ := Imprint.aligned_of_rich T r i e
  exact ⟨⟨B, a, _, k⟩, v.affine, v.isEnergy⟩

/-- Without the corner alignment clause. -/
public theorem Tape.Label.Phase.transfer_height (v : l.Phase m) :
    (∃ (B : Imprint.Book G), ∃ N, B.Reads l.source.height l.energy N) ∧
    HasAffineHeight l.source.height l.energy ∧ IsEnergy l.energy := by
  obtain ⟨⟨B, -, k⟩, h⟩ := v.transfer_height_aligned
  exact ⟨⟨B, k⟩, h⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections
