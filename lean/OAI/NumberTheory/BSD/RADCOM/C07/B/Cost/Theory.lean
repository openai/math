module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Retrofit
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Test
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Packet
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetCost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones
open Sheet

/-- Parameters in average cone cost. -/
structure CostParams (y I z : Finset ℕ) (j : ℕ → ℕ) (B : Box)
    (A A' C : HMat ℕ) (L T : ℝ) (N : ℕ) : Prop where
  left : I ⊆ y
  nonempty : I.Nonempty
  bij : Set.BijOn j I z
  axes : ∀ i ∈ z, color i = .E
  height : 0 < B.h
  dp : A.DP y
  enlarged : A'.DP y
  horiz : C.DP z
  slope : B.nuHi ≤ L
  pos : 0 < T
  small : ∀ i ∈ I, T ≤ cap (A.diagonal i) (C.diagonal (j i)) B.lo / 4
  wide : ∀ i ∈ I, A.diagonal i + C.diagonal (j i) / B.nuLo ≤ A'.diagonal i
  fixed : ∀ i ∈ y, i ∉ I → A'.diagonal i = A.diagonal i
  depth : B.nuHi * ∑ i ∈ I, A'.diagonal i ≤ 2^N * T

/-- Bound per target rank. F is allowance for horizontal costs. -/
def costBound (K : ℝ) (I : Finset ℕ) (B : Box) (A A' : HMat ℕ) (T : ℝ) (N : ℕ) (F : ℝ) : ℝ :=
  10000 * (K + 1) * (∏ i ∈ I, A'.diagonal i / A.diagonal i) *
    (F + (B.nuLo * B.h / B.ell + T) * ((N : ℝ) + 1)^2)

/-- Allowance for a single offset. -/
def horizontalFee (E : Curve) (C : HMat ℕ) (z : Finset ℕ) (τ : ℕ → E.dyadic) : ℝ :=
  ∑ i ∈ z, C.diagonal i * E.jetRate (τ i)

class CostTheory : Prop where
  paired {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} (good : ∀ p ∈ Ps, E.Good p)
    {q : PacketRF W Ps E} {y c K} (hq : q.Full y c K)
    {G} (retro : q.Retrofit y K G)
    {I z j B A A' C L T N} (prm : CostParams y I z j B A A' C L T N)
    {M} (neutral : W.Neutral M)
    {ι : Type} {s : Finset ι} {τ : ι → ℕ → E.dyadic} {U : ι → W.G.Cut}
    (cuts : ∀ a ∈ s, W.Reg M (U a))
    {F} (nn : 0 ≤ F)
    (fee : ∀ t ∈ Set.Icc 0 T,
      W.Fee (W.horiz E C * M)
        ((q.loom E .E A C).horizontalTest z (W.η.ob M) s τ U t)
        (F * W.r (W.horiz E C * M))) :
    let X := (G A).S B B.mass * W.horiz E C * M
    W.MeanFee T X
      (fun t => (q.loom E .E A C).pairedTest B B.mass I j (W.η.ob M) s τ U t L)
      (costBound K I B A A' T N F * W.r X)
  cone {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} (good : ∀ p ∈ Ps, E.Good p)
    {q : PacketRF W Ps E} {y c K} (hq : q.Full y c K)
    {G} (retro : q.Retrofit y K G)
    {I z j B A A' C L T N} (prm : CostParams y I z j B A A' C L T N)
    (τ : ℕ → E.dyadic) :
    let X := (G A).S B B.mass * W.horiz E C
    W.MeanFee T X
      (fun t =>
        ((q.loom E .E A C).net B B.mass).cone B (.offset I j τ) (.const I t L))
      (costBound K I B A A' T N (horizontalFee E C z τ) * W.r X)

end OAI.NumberTheory.BSD.RADCOM.Cones
