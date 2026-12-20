module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Strong
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor

/-!
# Operations on packet systems

This file defines the raw operations. Their universal properties are in
`Transport`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {W V : Coh} [W.Here] [V.Here]
  {P : GoodSet} [W.RRegular P] [V.RRegular P]
  {E : Curve}

namespace PacketRF

/-- Direct sum. -/
def plus (q q' : PacketRF W P E) : PacketRF W P E where
  toWallRep := q.toWallRep.plus q'.toWallRep
  cut A B w v g b :=
    (q.gS A B w).box (q'.gS A B w)
      (q.cut A B w v g b) (q'.cut A B w v g b)

/-- Tensoring on the right with a neutral bundle. -/
def right (q : PacketRF W P E) (Y : W.N.Ob) : PacketRF W P E where
  toWallRep := q.toWallRep.map ((W.ract P).right Y)
  cut A B w v g b := q.cut A B w v g b * (W.νη.ob Y).full

/-- Transport to a strong extension. -/
def map [RFTransport] (q : PacketRF W P E) (F : W.Strong V) [F.Here] :
    PacketRF V P E where
  toWallRep := q.toWallRep.map (F.rf P)
  cut A B w v g b := F.g.cut (q.cut A B w v g b)

end PacketRF

/-- Action on the system tensored on the right with a neutral bundle. -/
abbrev MarkMap.right {T : Tower} (m : MarkMap T (W.R P)) (Y : W.N.Ob) :
    MarkMap T (W.R P) :=
  m.map ((W.ract P).right Y)

end OAI.NumberTheory.BSD.RADCOM
