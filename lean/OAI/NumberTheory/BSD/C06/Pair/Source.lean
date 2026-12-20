module

public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C05.GeoMark.Defs

/-!
# Data for paired cone systems

The literal curve (also used for horizontal markers) is the auxiliary curve.
Vertical markers have the specified color.
-/

set_option autoImplicit false

@[expose] public section

namespace OAI.NumberTheory.BSD.C06.Pair

open RankCircuits.EC (Geo)

variable [RFClosed]

structure Source (S : ArithSys) (E : Geo) (c : Color) (ι : Type) [Finite ι] where
  pkt : PacketSys S auxCurve ι
  marker : pkt.Mark (geoMarkAlg E c)

variable {S : ArithSys} {E : Geo} {c : Color} {ι : Type} [Finite ι]

structure Source.Valid (D : Source S E c ι) : Prop where
  packet : ∃ K, D.pkt.Valid .full 1 K
  marker : D.pkt.MarkValid D.marker

lemma Source.Valid.base {D : Source S E c ι} (h : D.Valid) : D.pkt.Base .full 1 := by
  obtain ⟨_,hp⟩ := h.packet
  exact hp.toBase

end OAI.NumberTheory.BSD.C06.Pair
