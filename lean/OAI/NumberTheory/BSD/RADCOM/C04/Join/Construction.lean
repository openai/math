module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat

namespace OAI.NumberTheory.BSD.RADCOM.C04

public class Construction : Prop where
  simultaneous (s : Finset Curve) (ne : s.Nonempty) :
    ∃ (P : GoodSet) (W : Coh)
      (_ : W.Coords) (_ : W.Dense) (_ : W.Trimmed)
      (_ : W.TorComplete) (_ : W.Scaled) (_ : W.Monster)
      (_ : W.RRegular P),
      W.Bookable ∧ (∃ D₀, Sep.CatSep D₀ W.N) ∧
      ∀ E ∈ s, (∀ p ∈ P, E.Good p) ∧
        ∃ (K : ℝ) (q : PacketRF W P E), 0 ≤ K ∧
          ∀ a : Finset ℕ,
            (q.shift (-HMat.diagId a)).Full a 1 K ∧
            (q.shift (-HMat.diagId a)).toWallRep.Triangle a

end OAI.NumberTheory.BSD.RADCOM.C04
