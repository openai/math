module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Input
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

public class Service : Prop where
  lift
    (T : Tower) [T.Laws] [T.CouplingInput]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {K : ℝ} {D₀ : ℕ → ℕ}
    {q : PacketRF W P E} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    Sep.CatSep D₀ W.N →
    (∀ s : Finset ℕ, let w := q.shift (-HMat.diagId s); w.Full s 1 K ∧ w.Triangle s) →
    ∀ (c : Color) (s : Finset ℕ), (∀ i ∈ s, color i = c) →
      ∃ (q' : PacketRF W P E) (m : MarkMap T (W.R P)),
        q'.Full s 1 K ∧ q'.Marked s m

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
