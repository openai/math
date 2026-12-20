module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralLinear
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.C06.Tagged

namespace OAI.NumberTheory.BSD.RADCOM.C06

public class Stage : Prop where
  build (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P]
    (sep : ∃ D₀, Sep.CatSep D₀ W.N)
    (input : ∀ h : Color, (∀ p ∈ P, (h.curve T.E).Good p) ∧
      ∃ (K : ℝ) (q : PacketRF W P (h.curve T.E)), 0 ≤ K ∧
        ∀ a : Finset ℕ,
          (q.shift (-HMat.diagId a)).Full a 1 K ∧
          (q.shift (-HMat.diagId a)).toWallRep.Triangle a) :
    (∃ Y : Tests T W.N, Y.Good ∧ Y.Tagged) ∧
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ s : Finset ℕ, s.Nonempty → (∀ i ∈ s, color i = .E) →
        ∃ (q : PacketRF W P T.E) (m : MarkMap T (W.R P)),
          q.Full s 1 K ∧ q.Marked s m

end OAI.NumberTheory.BSD.RADCOM.C06
