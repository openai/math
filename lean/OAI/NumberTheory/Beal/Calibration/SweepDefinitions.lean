module

public import OAI.NumberTheory.Beal.Packet
public import OAI.NumberTheory.Beal.Rate

@[expose] public section
noncomputable section

open NumberField Real Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

/-- Data witnessing that row taps should receive rebates associated to a slot.

The slot is active on some subset of packets, and `C` describes a change
of basis on that subset. The markers supply the slot jet on all those packets.
Meanwhile, thanks to the decomposition `C = F * B` and depth condition below,
the tested rows also supply the slot jet on the `C`-transformed outputs at
depths `f`. This overlap is what we price as a rebate. -/
structure Rebate (K : Type) [Field K] [CharZero K] (A : Type) where
  slot : Slot K
  active : Finset A
  f : A → ℝ
  F : Matrix A A (𝓞 K)
  C : Matrix A A (𝓞 K)
  D : Matrix A A (𝓞 K)

variable {K : Type} [Field K] [NumberField K]
variable {q : ℕ} {A : Type} {J : Type}
variable [Fintype A] [DecidableEq A] [Fintype J]

/-- Certificate requirements for a rebate. -/
structure Rebate.Valid (r : Rebate K A) (B : Matrix A A (𝓞 K)) (h : A → ℝ) : Prop where
  factor : r.F * B = r.C
  inv : r.D * r.C = 1
  active_C : ∀ a ∈ r.active, ∀ b, r.C a b ≠ 0 → b ∈ r.active
  active_D : ∀ a ∈ r.active, ∀ b, r.D a b ≠ 0 → b ∈ r.active
  tri : ∀ a ∈ r.active, ∀ b, r.F a b ≠ 0 → r.f a ≤ h b

/-- Packets and row data, including a residual length certificate (`len`, `lo`, `rank`). -/
structure SweepData (K : Type) [Field K] [NumberField K] (q : ℕ) (A J : Type) where
  P : Packet K q A
  B : Matrix A A (𝓞 K)
  h : A → ℝ
  top : ℝ
  slots : A → Multiset (Slot K)
  reb : J → Rebate K A
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  /-- Lower clipping point for the depths, just below average. -/
  base : ℝ

namespace SweepData

variable (s : SweepData K q A J)

/-- Costed test. -/
def test : Test K s.P.env :=
  s.P.markers s.slots s.top + s.P.taps s.B s.h

/-- Predicted cost, normalized per packet. -/
def pred : ℝ :=
  𝔼 a, (s.h a * (∑ σ, s.len σ a) +
    ∑ j, if a ∈ (s.reb j).active then
      2 * (s.reb j).slot.band.len * (s.top - (s.reb j).f a)
    else 0)

/-- Requirements to apply the sweep bound. The exponent conventions keep slack
for coarse estimates. -/
structure Valid (g : Rate) : Prop where
  q_pos : 0 < q
  angle : s.P.angle.η = g.r (-1_000_000_000)
  tame : ∀ a, s.P.stage.Tame (s.P.leaf a) (g.r 10)
  width : ∀ a, (s.P.leaf a).width ∈ Set.Icc (g.r 490000) (g.r 510000)
  base : s.base ∈ Set.Icc 0 (g.r 12000)
  depth : ∀ a, s.h a ≤ g.r 12000
  top : s.top = g.r 200000
  slots : ∀ a, s.slots a =
    ∑ j, if a ∈ (s.reb j).active then {(s.reb j).slot} else 0
  rebate : ∀ j, (s.reb j).Valid s.B s.h
  freq_lo : ∀ j, exp (-(g.r 70000)) ≤ (s.reb j).slot.band.lo
  freq_hi : ∀ j, (s.reb j).slot.band.hi ≤ exp (g.r 70000)
  apart : ∀ j k, j ≠ k →
    ((s.reb j).slot.band = (s.reb k).slot.band ∧ (s.reb j).slot.σ ≠ (s.reb k).slot.σ) ∨
    (s.reb j).slot.band.hi ≤ (s.reb k).slot.band.lo ∨
    (s.reb k).slot.band.hi ≤ (s.reb j).slot.band.lo
  count : Fintype.card J ≤ g.n 12000
  diag : ∀ σ a, s.lo σ a a = 1
  tri : ∀ σ a b, s.lo σ a b ≠ 0 → a = b ∨ s.rank b < s.rank a ∧ s.h a ≤ s.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(s.lo σ * s.B.map (fun x => σ x)) a b‖ ^ 2 *
      exp (2 * (2 * (s.P.leaf b).width)) ≤ exp (2 * s.len σ a)
  total : ∀ σ, ∑ a, s.len σ a = ∑ a, 2 * (s.P.leaf a).width
  len : ∀ σ a, s.len σ a ∈ Set.Icc 0 (g.r 600000)
  mean : (𝔼 a, s.h a) ≤ s.base + g.r 6000
  tail : (𝔼 a, max (s.base - s.h a) 0) ≤ g.r (-9_000_000)

end SweepData

/-- Interface for the sweep upper bound at a fixed rate. -/
def SweepUpper (K : Type) [Field K] [NumberField K] (g : Rate)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
    (s : SweepData K q A J), s.Valid g →
      cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500

end OAI.NumberTheory.Beal.Calibration
