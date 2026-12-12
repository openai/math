module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic

/-!
# Families of packets

The abstract projection/section data used by the decoding and transport
arguments (manuscript §§6–8). Concrete packets arise as low-order jets
at points of a unipotent homogeneous space.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Decoder

/-- A family of packets in a common ambient space with common projection.
We use matrices throughout: spaces `V`, `B` here are coordinate index sets. -/
structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1

attribute [instance]
  Packet.finV Packet.finB Packet.inhV Packet.inhB Packet.decV Packet.decB

/-- One family of packets per prime. -/
abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p

end OAI.NumberTheory.ABC.Decoder
