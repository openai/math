module
public import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Retrofit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet

/-- Vertical rectangle kernel (prefix box + packets). -/
def yRect {W : Coh} [W.Coords]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} (q : PacketRF W Ps E)
    (A : HMat ℕ) (B : Box) (w : ℝ) (b : Box) (I : Finset ℕ)
    (g : ℕ → E.dyadic) (d : ℕ → ℝ) : W.G.Cut :=
  packetRect (W.η.arr ((q.rf A).res B b w)).ker (fun i => q.axes A i B w) I g d

class RetrofitTheory : Prop where
  standard {W : Coh} [W.Coords] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {q : PacketRF W Ps E}
    {y c K} (hq : q.Full y c K) :
    q.Retrofit y K q.rf
  ambient {W : Coh} [W.Coords] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {q : PacketRF W Ps E}
    {y K F} (h : q.Retrofit y K F) {A : HMat ℕ} (ha : A.DP y) (B : Box) :
    W.d ((F A).S B B.mass) ≤ W.r ((F A).S B B.mass) * (K * B.nuLo * (B.h / B.ell))
  pre {W : Coh} [W.Coords] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {q : PacketRF W Ps E}
    {y K F} (h : q.Retrofit y K F) (hK : 0 ≤ K)
    {A : HMat ℕ} (ha : A.DP y) (B : Box)
    {u} (hu : u ∈ Set.Icc 0 B.h) :
    W.Fee ((F A).S B B.mass)
      (W.η.arr ((q.rf A).res B (B.band.box u) B.mass)).ker
      (W.r ((F A).S B B.mass) * ((K + 2) * B.nuLo * (B.h / B.ell)))
  raise {W : Coh} [W.Coords] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {q : PacketRF W Ps E}
    {y c K} (hq : q.Full y c K) {F} (h : q.Retrofit y K F)
    {A A' : HMat ℕ} (ha : A.DP y) (ha' : A'.DP y) (hle : A ≤ A')
    (B : Box) (w : ℝ) :
    ∃ f, W.Integral ((F A).S B w) ((F A').S B w) f ∧
      ∀ b ≤ B, ∀ I ⊆ y, ∀ g d,
        f.comap (q.yRect A' B w b I g d) = q.yRect A B w b I g d
  box_stable {W : Coh} [W.Coords] [W.TorComplete]
    {Ps : GoodSet} [W.RRegular Ps] {E : Curve} {q : PacketRF W Ps E}
    {y c K} (hq : q.Full y c K) {A : HMat ℕ} (ha : A.DP y)
    (B b : Box) (w : ℝ) :
    FamStable ⊥ (q.gS A B w).full y A.diagonal (fun i => q.axes A i B w)
      (W.η.arr ((q.rf A).res B b w)).ker

alias Full.retrofit := RetrofitTheory.standard
alias Retrofit.ambient := RetrofitTheory.ambient
alias Retrofit.pre := RetrofitTheory.pre

end OAI.NumberTheory.BSD.RADCOM.PacketRF
