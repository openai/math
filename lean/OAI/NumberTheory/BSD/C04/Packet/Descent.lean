module

public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.Central.Arith.Ext

@[expose] public section

open OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.PacketSys

class Descent : Prop where
  /-- Descend a system along an extension, also preserving the existence of
  full marker actions. -/
  descend [RFClosed] {S T : ArithSys} (e : S.Ext T) [e.F.C.Full] [e.F.C.EssSurj]
      {E : Geo} {ι : Type} [Finite ι] {m : PktMode} {c K : ℝ}
      {x : PacketSys T E ι} (hx : x.Valid m c K) :
    ∃ X : PacketSys S E ι, X.Valid m c K ∧
      ∀ {M : MarkAlg} {w : x.Mark M}, x.MarkValid w → ∃ W : X.Mark M, X.MarkValid W

end OAI.NumberTheory.BSD.PacketSys
