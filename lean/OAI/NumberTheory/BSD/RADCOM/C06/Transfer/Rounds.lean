module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Service
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Blocks

/-!
# Rounds of marker transfer

First the convex optimization, promoting success at extreme cash
to an action in the hybrid domain. Then the last diagonal transfer
and padding removal.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

/-- Promotion step on extreme cash vectors. -/
@[expose] public def PromoAt (T : Tower) (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P]
    (E : Curve) (b : Blocks) (M : Meter W) : Prop :=
  ∀ (d : State W P E), d.Valid 1 →
    Optimization.Extreme (attainable W P E M) (d.cash M) →
    ∃ (q : PacketRF W P E) (m : MarkMap T (W.R P)),
      q.Basic b.s 1 ∧ b.Hybrid q m ∧
      ∀ r : PRTest E, r.Valid b.s → q.price b.s r ≤ (d.window b.s).price b.s r

/-- The synthetic PP category, coupling, and first diagonal transfer. -/
public class Promotion : Prop where
  promote
    (T : Tower) [T.Laws] [T.CouplingInput]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {D₀ : ℕ → ℕ}
    (b : Blocks) :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    Sep.CatSep D₀ W.N →
    ∃ M, PromoAt T W P E b M

/-- Convex optimization, using internal limits. -/
public class Optimize : Prop where
  optimize
    {T : Tower} [T.Laws]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {K : ℝ}
    {b : Blocks} {M : Meter W}
    {q : PacketRF W P E} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    PromoAt T W P E b M →
    (∀ s : Finset ℕ, let w := q.shift (-HMat.diagId s); w.Full s 1 K ∧ w.Triangle s) →
    ∃ (q' : PacketRF W P E) (m : MarkMap T (W.R P)),
      q'.Full b.s 1 K ∧ b.Hybrid q' m

/-- Second diagonal transfer, returning inside the system. -/
public class Exit : Prop where
  exit
    {T : Tower} [T.Laws]
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed] [W.Monster]
    {P : GoodSet} [W.RRegular P] {E : Curve} {K : ℝ}
    {b : Blocks} {s : Finset ℕ}
    {q : PacketRF W P E} {m : MarkMap T (W.R P)} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    q.Full b.s 1 K → b.Hybrid q m → s ⊆ b.r →
    ∃ (q' : PacketRF W P E) (m : MarkMap T (W.R P)),
      q'.Full s 1 K ∧ q'.Marked s m

public theorem by_rounds [Promotion] [Optimize] [Exit] : Service where
  lift := by
    intro T _ _ W _ _ _ _ _ _ P _ E K D q good sep q_ok _ _ hc
    obtain ⟨b,-,hs⟩ := Blocks.covering hc
    obtain ⟨_,promo⟩ := Promotion.promote T b good sep
    obtain ⟨_,_,full,hybrid⟩ := Optimize.optimize good promo q_ok
    exact Exit.exit good full hybrid hs

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
