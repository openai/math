module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Rent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Cash
public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack

/-!
# A two-packet ledger

This file begins a local addendum on intrinsic corner prices. A ledger allows paying the *raw* height in one
specific two-packet word at epoch `j`, in the full-array normalization.

It may be much more stringent than paying in the stabilized geometry.
In particular one cannot use auxiliary frames or replicate along yet other
packets. The aim will be to nevertheless recover slot prices through this
ledger, by refining the vertical probe proof (`CoinUpper`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space}
namespace Duet

open Langlands

variable {T : Forum G ι S} {j : ι} {p q : Pack}

/-- Two cuts: overlap of their specializations gains at least `gain`. -/
def Subsidy (T : Forum G ι S) (j : ι) (X Y : Cut S) (gain : ℝ) : Prop :=
  gain ≤ 0 ∨ ∃ (R : StripPack G) (i : ι), i < j ∧
    gain ≤ ∑ k, let W := T.horizon j i (R.strip k).cell (R.strip k).age
                (W.cut X ⊓ W.cut Y).rk - (W.cut (X ⊓ Y)).rk

structure Ledger (T : Forum G ι S) (j : ι) (p q : Pack) where
  pay : Cut S → ℝ → Prop
  ne : p.wire ≠ q.wire
  mono {X a b} : pay X a → a ≤ b → pay X b
  paid {X a} : pay X a → (T.gauge j).Paid X
  receipt {X a} : pay X a → (T.gauge j).cash X ≤ a
  rebate {X Y a b g} : pay X a → pay Y b → Subsidy T j X Y g →
    ∃ c d, pay (X ⊔ Y) c ∧ pay (X ⊓ Y) d ∧ c + d + g ≤ a + b
  bot : pay ⊥ 0
  left {f : MP G ι} : f.Fresh j → pay (T.slots.atPack p f ⊗ᵤ Cut.axis q.keys) 0
  right {f : MP G ι} : f.Fresh j → pay (Cut.axis p.keys ⊗ᵤ T.slots.atPack q f) 0
  thin {c : Cell G} : T.good p 1 c → ∀ ε : ℝ, 0 < ε → ∀ᶠ s in c.tiny, ∃ X,
    pay X (p.size * q.size * s.profile.moment + ε * s.mass) ∧
    dist (T.seat p j s ⊗ᵤ Cut.axis q.keys) X ≤ ε * s.mass

namespace Ledger

variable (L : Ledger T j p q)

/-- Ability to pay (with two surcharges). -/
def afford (a d : ℝ) (Y : Cut S) (c : ℝ) : Prop :=
  ∃ X w, L.pay X w ∧ w + d * X.rk + a * Y.gap X ≤ c

/-- Lower ticket rate for Y. -/
def Fare (a d : ℝ) (Y : Cut S) (b : ℝ) : Prop :=
  ∀ c, L.afford a d (Cut.axis p.keys ⊗ᵤ Y) c → b * p.size ≤ c

variable {X Y : Cut S} {a b c d : ℝ}

theorem nonneg (x : L.pay X a) : 0 ≤ a :=
  ((T.gauge j).cash_nonneg _).trans (L.receipt x)

theorem sup (x : L.pay X a) (y : L.pay Y b) : L.pay (X ⊔ Y) (a + b) := by
  obtain ⟨c, d, u, v, e⟩ := L.rebate x y (.inl le_rfl)
  rw [add_zero] at e
  exact L.mono u ((le_add_of_nonneg_right (L.nonneg v)).trans e)

theorem inf (x : L.pay X a) (y : L.pay Y 0) : L.pay (X ⊓ Y) a := by
  obtain ⟨c, d, u, v, e⟩ := L.rebate x y (.inl le_rfl)
  rw [add_zero, add_zero] at e
  exact L.mono v ((le_add_of_nonneg_left (L.nonneg u)).trans e)

theorem afford_bot : L.afford a d ⊥ 0 :=
  ⟨_, _, L.bot, by rw [Cut.rk_bot, Cut.gap_self]; simp⟩

variable {L}

theorem afford.mono (h : L.afford a d X b) (e : b ≤ c) : L.afford a d X c := by
  obtain ⟨_, _, p, g⟩ := h
  exact ⟨_, _, p, g.trans e⟩

theorem afford.sup (h : L.afford a d X b) (k : L.afford a d Y c) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    L.afford a d (X ⊔ Y) (b + c) := by
  obtain ⟨X', _, x, e⟩ := h
  obtain ⟨Y', _, y, f⟩ := k
  refine ⟨_, _, L.sup x y, ?_⟩
  linear_combination e + f + d * Cut.rk_sup_le X' Y' + a * Cut.gap_sup X X' Y Y'

end Ledger
end Duet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
