module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJet

/-!
# Packet vertical, tower horizontal
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Cones

variable {W : Coh} [W.Coords] {Ps : GoodSet} [W.RRegular Ps]

/-- Vertical packets tensored with horizontal system, at widths A,C. -/
def loom (E : Curve) (h : Color) (q : PacketRF W Ps (h.curve E)) (A C : HMat ℕ) :
    Loom W (h.curve E).dyadic where
  R := q.rf A
  packY := q.axes A
  Z := W.horiz E C
  packZ := W.hdy E h C

end OAI.NumberTheory.BSD.RADCOM.PacketRF
