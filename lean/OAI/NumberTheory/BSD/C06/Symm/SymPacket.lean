module

public import OAI.NumberTheory.BSD.C04.Packet.Sys
public import OAI.NumberTheory.BSD.C04.Dummy

@[expose] public noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.RankCircuits.EC OrderDual

namespace OAI.NumberTheory.BSD

variable [RFClosed]

structure SymPacket (S : ArithSys) (E : Geo) (K : ℝ) extends SymWall ℚ (S.R E) 1 where
  dummy : toSymWall.Dummy
  Y {ι : Type} [Finite ι] (A : Herm ι ℚ) : PacketData (Col ι) ((sys ι).obj A).rf
  valid_def (ι : Type) [Finite ι] :
    PacketSys.Valid (S := S) (E := E) ⟨(sys ι).obj, (sys ι).D, Y⟩ .full 1 K
  reindex_packet {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ)
    {A : Herm ι ℚ} {A' : Herm κ ℚ} (h : A.reindex e = A') (B w v g d) :
    ((reindex e h).hom.rf.slot B w).fiber.map (ofDual (Y A B w v g d)) ≤
      ofDual (Y A' B w (v.pad e.toEmbedding) g d)

namespace SymPacket

variable {S : ArithSys} {E : Geo} {K : ℝ} (x : SymPacket S E K)
variable (ι : Type) [Finite ι]

abbrev packet : PacketSys S E ι := ⟨(x.sys ι).obj, (x.sys ι).D, x.Y⟩

theorem valid : (x.packet ι).Valid .full 1 K := x.valid_def ι

end SymPacket

end OAI.NumberTheory.BSD
