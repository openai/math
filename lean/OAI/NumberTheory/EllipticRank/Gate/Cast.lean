module
public import OAI.NumberTheory.EllipticRank.Gate.Script

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv

/-- Non-gate slots carry ordinary packets. -/
def Script.plain (t : Script) (r : Shard) : (t.cat r).Slot → Prop
  | .key (.mark (.gate _)) => False
  | _ => True

/-- Packet supplies (at gate keys these refer to an ordinary base input,
not the decorated gate symbol) and prices for the coupon lots. -/
structure Cast (t : Script) (r : Shard) where
  packet (s : (t.cat r).Slot) : t.Packet ((t.cat r).Sym s)
  score : t.J → ℝ

namespace Cast

variable {t : Script} {r : Shard} (x : Cast t r)

abbrev rate (s : (t.cat r).Slot) := t.Pe r (x.packet s)
abbrev cost (s : (t.cat r).Slot) := t.Ph r (x.packet s)

/-- Awarded coupons. -/
abbrev award (j : t.J) := t.request r j (x.score j)

/-- Coupons in our offered palette: awards and pads. -/
inductive Accept (x : Cast t r) : Coupon (t.cat r) t.roll → Prop
  | award (j) : Accept x (x.award j)
  | pad (a : Shape (t.g r)) (h : a.vol ≤ t.I.M) : Accept x (.pad _ _ a)

/-- Numeric prerequisites, allowing admission to Inventory. -/
structure Meets : Prop where
  rate_nn (s) : 0 ≤ x.rate s
  cost_nn (s) : 0 ≤ x.cost s
  rate_le (s) : x.rate s ≤ (t.I.M : ℝ)^4
  cost_le (s) : x.cost s ≤ (t.I.M : ℝ)^4
  nil (a) : x.rate (.key (.nil a)) = 0 ∧ x.cost (.key (.nil a)) = 0
  score_le (j) : |x.score j| ≤ (t.I.M : ℝ)^5

theorem _root_.OAI.NumberTheory.EllipticRank.Gate.Dial.G_large (d : Dial) : 10^6 ≤ (d.I.G : ℝ) := by
  lcash [d.I.large,d.I.J_le,d.I.l_le,d.I.L_le]

/-- The offered palette. -/
abbrev palette (m : x.Meets) : Palette where
  g := t.g r
  C := t.cat r
  K := t.clock
  s := t.I
  rate := x.rate
  cost := x.cost
  roll := t.roll
  accept := x.Accept
  pads := Accept.pad
  wt_nn _ := by
    change 0 ≤ OAI.NumberTheory.RankCircuits.DeskTheory.wt t.K
    unfold OAI.NumberTheory.RankCircuits.DeskTheory.wt
    positivity
  wt_le := by
    change ∑ _ : t.retain, _ ≤ _
    simpa [Theater.clock] using t.wt_le
  vol_le
    | .mark _ => by
      change ((t.S r).prod (t.S r)).vol ≤ _
      rw [Shape.vol_prod, Stage.vol]
      rw [← two_mul]
      lcash only [t.G_large,t.I.G_le,t.width_ge,t.width_le,t.ratio_ge,t.ratio_le] unfold [Dial.width]
    | .win j => (t.demand j).src_le
    | .nil a => a.property
  rate_nn := m.rate_nn
  cost_nn := m.cost_nn
  rate_le := m.rate_le
  cost_le := m.cost_le
  zero a h := by
    let b := t.adjust .one a
    let u : t.Stub := ⟨b.code, by rw [Shape.vol_code]; exact h⟩
    exact ⟨.nil u, ⟨b.codeIso.symm⟩,m.nil u⟩
  src_le h := by cases h with
    | award j => exact (t.demand j).src_le
    | pad a h => exact h
  noise_le h := by cases h with
    | award j => exact (t.demand j).noise_le
    | pad => exact Nat.zero_le _
  S_le h := by cases h with
    | award j => exact m.score_le j
    | pad => simp
