module

public import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Hamper
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full

namespace OAI.NumberTheory.BSD.RADCOM.C04.Recovery

public class Theorem : Prop where
  recover {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]
    {E : Curve} {H : Hamper W P E} {C : ℝ} :
    H.Family C →
    ∃ q : PacketRF W P E, q.toWallRep = H.toWallRep ∧
      ∃ K, 0 ≤ K ∧ ∀ s, (q.shift (-HMat.diagId s)).Full s 1 K

end OAI.NumberTheory.BSD.RADCOM.C04.Recovery
