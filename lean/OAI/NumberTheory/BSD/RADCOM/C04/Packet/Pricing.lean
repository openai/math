module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF

/-- The index for the coefficient in the fixed-ratio bound.
We use a grid containing `g` whose relative cell size is at most the
given relative depth (when the latter is positive). -/
def level {E : Curve} (g : E.dyadic) (x : ℝ) : ℕ :=
  Classical.epsilon fun n =>
    0 < n ∧ g.1 ∈ E.grid (2 ^ n) ∧ (0 < x → 1 ≤ x * (2 ^ n) ^ 2)

/-- Coefficient in the fixed-ratio bound. -/
def coeff {E : Curve} (g : E.dyadic) (x : ℝ) : ℝ :=
  level g x * (2 ^ level g x) ^ 2

theorem coeff_nonneg {E : Curve} (g : E.dyadic) (x : ℝ) : 0 ≤ coeff g x := by
  unfold coeff
  positivity

/-- Pricing service. -/
class Pricing : Prop where
  visible {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c A v} :
    q.Basic s c → (WallDom.rat s).Valid A → PacketRow s v →
    ∀ B w g b, W.Visible (q.S A B w) (q.cut A B w v g b)
  reg_gridCut {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c} {r : GridTest E} :
    q.Basic s c → r.Valid s → W.Reg (q.S r.A r.B r.B.mass) (q.gridCut s r)
  price_nonneg {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c} {r : PRTest E} :
    q.Basic s c → r.Valid s → 0 ≤ q.price s r
  price_zero {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s} {r : PRTest E} :
    q.Basic s 0 → r.Valid s → q.price s r = 0
  priceBound_iff {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c K} :
    q.Basic s c →
    (q.PriceBound s c K ↔
      (∀ ⦃r : GridTest E⦄, r.Valid s →
        q.gridPrice s r ≤ (q.gS r.A r.B r.B.mass).rk *
          PacketGrid.bound r.B K (r.a s) r.I r.n) ∧
      ∀ ⦃A v⦄, (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
      ∀ ⦃t⦄, 0 < t → RatReal t → ∀ B w,
        (q.rf A).PacketDB (A.span s v) (q.packet A v) B w t)
  controls (E : Curve) (s : Finset ℕ) :
    ∃ R : Set (GridTest E), R.Countable ∧ (∀ r ∈ R, r.Valid s) ∧
      ∀ {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {q : PacketRF W P E} {c},
      q.Laws s c → (∀ r ∈ R, W.Reg (q.S r.A r.B r.B.mass) (q.gridCut s r)) →
      q.Basic s c
  packet_reg {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c K A v} :
    q.Full s c K → (WallDom.rat s).Valid A → PacketRow s v →
    (q.rf A).RFPacketReg (q.packet A v)
  qdeg_cut_le {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
    {q : PacketRF W P E} {s c K A v} :
    q.Full s c K → (WallDom.rat s).Valid A → A.PosDefOn s → PacketRow s v →
    ∀ (B : Box) (g : E.dyadic) {x b},
      (b = x * A.span s v ∨ b ≤ 0 ∨ 0 < x ∧ x * A.span s v ≤ b) →
      W.qdeg (q.S A B B.mass) (q.cut A B B.mass v g b) ≤
        (q.gS A B B.mass).rk *
          (K * coeff g x * B.nuLo * (B.h / B.ell + A.span s v))

alias Basic.visible := Pricing.visible
alias Basic.reg_gridCut := Pricing.reg_gridCut
alias Basic.price_nonneg := Pricing.price_nonneg
alias Basic.price_zero := Pricing.price_zero
alias Basic.priceBound_iff := Pricing.priceBound_iff
alias Full.packet_reg := Pricing.packet_reg
alias Full.qdeg_cut_le := Pricing.qdeg_cut_le

variable [Pricing] {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}
  {q : PacketRF W P E} {s : Finset ℕ} {c K : ℝ} {A : HMat ℕ} {v : QRow ℕ}

theorem Full.gridBound (h : q.Full s c K) {r : GridTest E} (hr : r.Valid s) :
    q.gridPrice s r ≤ (q.gS r.A r.B r.B.mass).rk * PacketGrid.bound r.B K (r.a s) r.I r.n :=
  ((h.toBasic.priceBound_iff).mp h.priceBound).1 hr

theorem Full.diagBound (h : q.Full s c K)
    (hA : (WallDom.rat s).Valid A) (pd : A.PosDefOn s) (hv : PacketRow s v)
    {t} (ht : 0 < t) (rt : RatReal t) (B : Box) (w : ℝ) :
    (q.rf A).PacketDB (A.span s v) (q.packet A v) B w t :=
  ((h.toBasic.priceBound_iff).mp h.priceBound).2 hA pd hv ht rt B w

end OAI.NumberTheory.BSD.RADCOM.PacketRF
