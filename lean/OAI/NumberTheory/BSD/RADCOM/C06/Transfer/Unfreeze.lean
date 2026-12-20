module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

public class Unfreeze : Prop where
  tower
    (T : Tower) [T.Laws]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {K : ℝ}
    {s : ℕ → Finset ℕ} (B : ℕ → HMat ℕ) (Y : ℕ → W.N.Ob) :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    (∀ n, s n ⊆ s (n+1)) →
    (∀ n, let t := s (n+1) \ s n
          (WallDom.rat t).Valid (B n) ∧
          (B n).PosDefOn t ∧ (B n).Diagonal ∧
          ((B n).restr t).detP * (Y n).rk = 1) →
    (∀ n, ∃ (q : PacketRF W P E) (m : MarkMap T (W.R P)),
      q.Full (s n) 1 K ∧ q.Marked (s n) m) →
    ∃ (q : ℕ → PacketRF W P E) (m : ℕ → MarkMap T (W.R P))
        (f : ℕ → HMat ℕ → (W.R P).Arr),
      ∀ n,
        (q n).Full (s n) 1 K ∧ (q n).Marked (s n) (m n) ∧
        (q n).Iso (s n) (((q (n+1)).shift (B n)).right (Y n)) (f n) ∧
        (m n).Intertwine (.rat (s n)) (WallDom.rat (s n)).Valid
          (((m (n+1)).shift (B n)).right (Y n)) (f n)

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
