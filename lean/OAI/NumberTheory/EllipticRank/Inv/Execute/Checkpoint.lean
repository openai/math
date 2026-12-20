module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Target
public import OAI.NumberTheory.EllipticRank.Inv.Route.Schedule

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable (s) (σ : r.Schedule)

/-- Initial budget. -/
def capital := s.base.pot + σ.mass * r.burden + σ.tank / (P.s.G : ℝ)^4

/-- Equity budget after i slow units and j fast units (k fast steps).
Add L times reset charges; subtract target (current target even on past fast steps);
allow for fees per step. -/
def allowance (i j k : ℕ) (x : State W) :=
  s.capital σ + (i * (stride P : ℝ)) * (P.s.L * s.resets r) -
    (j * (stride P : ℝ)) * s.target r x +
    (i + (k : ℝ)) * (σ.tank / (P.s.G : ℝ)^40)

/-- Error budget for rates of actual holdings; grows additively in steps. -/
def haze (i k : ℕ) :=
  (1 + (i : ℝ) + k) * (σ.tank / (P.s.G : ℝ)^60)

/-- Simulation invariant: traversal budget (and gap zero); can present holdings
within equity and rate-error budgets. Require all-hero actual holdings if i positive. -/
structure Checkpoint (i j k : ℕ) (x : State W) (c : P.Cargo) : Prop where
  close : s.base.Below ((i + (k : ℝ)) * (P.s.T : ℝ)^45) x
  gap : s.base.w.Gap 0 x.w
  holds : s.Holds x c k (s.allowance σ i j k x) (haze σ i k) (0 < i)

theorem allowance_zero (x : State W) :
    s.allowance σ 0 0 0 x = s.capital σ := by simp [allowance]

/-- Retroactive target updates can only relax allowance. -/
theorem allowance_mono (i j k) {x y : State W} (n : s.Near x) (g : x.w.Gap 0 y.w) :
    s.allowance σ i j k x ≤ s.allowance σ i j k y :=
  add_le_add (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (n.target_anti g r)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))) le_rfl

abbrev slow (fast : Bool) (i : ℕ) := i + if fast then 0 else 1
abbrev many (fast : Bool) (m j : ℕ) := j + if fast then m else 0
abbrev count (fast : Bool) (k : ℕ) := k + if fast then 1 else 0

theorem count_inc (fast i k) : slow fast i + count fast k = i + k + 1 := by
  cases fast <;> simp [slow,count] <;> omega

theorem haze_step (fast i k) :
    haze σ (slow fast i) (count fast k) = haze σ i k + σ.tank / (P.s.G : ℝ)^60 := by
  cases fast <;> simp only [slow,count,Bool.false_eq_true,↓reduceIte,haze] <;> pay

theorem allowance_step (fast : Bool) (i j k m : ℕ) (x : State W)
    (one : fast = false → m = 1) :
    s.allowance σ (slow fast i) (many fast m j) (count fast k) x =
      s.allowance σ i j k x +
      P.s.L * (if fast then 0 else ((m * stride P : ℕ) : ℝ) * s.resets r) -
      (if fast then ((m * stride P : ℕ) : ℝ) * s.target r x else 0) +
      σ.tank / (P.s.G : ℝ)^40 := by
  cases fast
  · rw [one rfl]; simp [slow,many,count,allowance]; pay
  · simp [slow,many,count,allowance]; pay

/-- Final allowance leaves definite shortfall after accounting for predicted cash. -/
theorem shortfall (x : State W) :
    s.allowance σ σ.units σ.units σ.runs x ≤
      s.base.pot + σ.mass * s.proceeds r x - σ.tank / (P.s.G : ℝ)^3 := by
  have h : ((σ.units : ℝ) + σ.runs) * σ.tank ≤ (P.s.G : ℝ)^10 * σ.tank := by
    pay (products := 2) [σ.few,σ.runs_le,σ.tank_ge]
  unfold allowance capital target
  pay [h,σ.tank_ge] unfold [Schedule.tank, Schedule.mass]

variable {s σ} {i j k : ℕ} {c : P.Cargo}

theorem Checkpoint.close_enough (h : s.Checkpoint σ i j k x c)
    (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) :
    s.base.Below ((P.s.T : ℝ)^100) x :=
  h.close.mono (by pay [hi,hk,σ.few])

theorem Checkpoint.near (h : s.Checkpoint σ i j k x c)
    (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) : s.Near x :=
  (h.close_enough hi hk).mono (by pay)

theorem haze_le (hi : i ≤ σ.units) (hk : k ≤ P.s.l^2) :
    haze σ i k ≤ σ.tank / (P.s.G : ℝ)^48 := by
  unfold haze
  pay (products := 2) [hi,hk,σ.few,σ.tank_ge]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
