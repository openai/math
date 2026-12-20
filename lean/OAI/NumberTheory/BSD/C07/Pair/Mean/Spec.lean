module
public import OAI.NumberTheory.BSD.C07.Pair.Board
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Fee
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Statistic
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Bound
public import OAI.NumberTheory.BSD.C07.Pair.Mean.Multiplier

public section
noncomputable section

open Set
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed]

namespace Board
variable {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
    (T : Board S E κ η)

/-- Board hypotheses for cone cost bounds. -/
structure ForMean (m : PktMode) (K : ℝ) : Prop where
  packets : ∃ d, T.X.Valid m d K
  pd : m.PD T.a
  pos (j : η) : 0 < T.c j
  width : T.w = T.B.m

theorem ForMean.valid {T : Board S E κ η} {m : PktMode} {K : ℝ}
    (h : T.ForMean m K) : T.Valid m := by
  obtain ⟨d, hd⟩ := h.packets
  exact ⟨⟨d,K,hd⟩, h.pd, h.pos⟩
end Board

class MeanAPI : Prop where
  tested {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
      {T : Board S E κ η} {m : PktMode} {K : ℝ} (h : T.ForMean m K)
      {ι : Type} [Fintype ι] [Nonempty ι] {l X D : ℝ}
      {τ : Type} {u : ι → Col κ} {j : ι → η} {L : S.A.Bundle}
      (hu : m.Frame T.a u) (hj : Function.Injective j) (hL : L.Neutral)
      (tag : τ → ι → Dyad) (k : τ → L.DCut)
      (hl : T.B.band.upper ≤ l) (hD : 0 < D) (hle : D ≤ X)
      (hX : ∀ i, X ≤ T.crit (u i) (j i) / 4)
      {F : ℝ} (hF : 0 ≤ F)
      (hstat : ∀ v ∈ Ioc 0 X,
        (T.horiz ⊗ᵦ L).cost
          (statistic (fun i (g : Dyad) => horizPkt S.coord E T.c (j i) g) tag k v)
          ≤ ((T.horiz ⊗ᵦ L).rank * F : ℝ)) :
      MeanBound (T.obj ⊗ᵦ L)
        (fun e => testedJoin (fun t => T.cone u j (tag t) l e) k)
        X D (meanMul E K)
        (coneFee T.B (fun i => T.span (u i)) (fun i => T.c (j i)) D F)

  cone {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
      {T : Board S E κ η} {m : PktMode} {K : ℝ} (h : T.ForMean m K)
      {ι : Type} [Fintype ι] [Nonempty ι] {l X D : ℝ}
      {u : ι → Col κ} {j : ι → η}
      (hu : m.Frame T.a u) (hj : Function.Injective j) (tag : ι → Dyad)
      (hl : T.B.band.upper ≤ l) (hD : 0 < D) (hle : D ≤ X)
      (hX : ∀ i, X ≤ T.crit (u i) (j i) / 4) :
      MeanBound T.obj (T.cone u j tag l)
        X D (meanMul E K)
        (coneFee T.B (fun i => T.span (u i)) (fun i => T.c (j i))
          D (∑ i, (T.c (j i) : ℝ)))

  diag {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
      {T : Board S E κ η} {m : PktMode} {K : ℝ} (h : T.ForMean m K)
      {l X D : ℝ}
      {u : Col κ}
      (hu : m.Column u) (j : η) (tag : Dyad)
      (hl : T.B.band.upper ≤ l) (hD : 0 < D) (hle : D ≤ X)
      (hX : X ≤ T.crit u j / 4) :
      MeanBound T.obj (T.diag u j tag l)
        X D (meanMul E K) (singleFee T.B (T.span u) (T.c j) D)

  pkt_fee {S : ArithSys} {E : Geo} {κ : Type} [Finite κ]
      {V : PacketSys S E κ} {m : PktMode} {d K : ℝ} (h : V.Valid m d K)
      {A : Herm κ ℚ} (hA : m.PD A) {u : Col κ} (hu : m.Column u)
      (B : Box) {g : Dyad} (n : ℕ) (hg : (2^n : ℕ) • g = 0) (t : ℝ) :
      (V.slot A B B.m).fee (V.Y A B B.m u g t) ≤
        (V.slot A B B.m).rank * (K * (n+2) * B.band.lower *
          ((A.span (u.vec ℚ) : ℝ) + B.h / B.band.ell))

namespace Board.ForMean
export MeanAPI (tested cone diag)
end Board.ForMean

end OAI.NumberTheory.BSD.C07

namespace OAI.NumberTheory.BSD.PacketSys.Valid
export C07.MeanAPI (pkt_fee)
end OAI.NumberTheory.BSD.PacketSys.Valid
