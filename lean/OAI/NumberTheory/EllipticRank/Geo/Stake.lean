module

public import OAI.NumberTheory.EllipticRank.Geo.Yards

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Finset

namespace Stage

variable (p : Stage)

/-- Conversion factor from price to expected seat length for a state. -/
def scale := (p.half * (p.copies : ℝ)) / p.mesh^p.e.d / (2 * Fintype.card (Share p))

/-- Length unit. -/
def coin := p.scale * p.unit

/-- Signal in length. -/
def streak := p.coin * p.signal

@[scoped lcash_rule] theorem shares_pos : (0:ℝ) < Fintype.card (Share p) := by positivity

@[scoped lcash_rule] theorem scale_pos : 0 < p.scale := by rises unfold [scale]

theorem coin_pos : 0 < p.coin := mul_pos p.scale_pos p.unit_pos

@[scoped lcash_rule lhs] theorem streak_eq : p.streak = p.coin * p.signal := rfl
@[scoped lcash_rule lhs] theorem signal_eq : p.signal = (Real.log 2)^3 / (2*p.N^40) := rfl

end Stage

/-- Expected seat length (also expected length for corresponding hub slots),
as half share fraction. -/
def stake (X : Mask p) : ℝ := shareCount X / (2 * Fintype.card (Share p))

theorem stake_all : stake (fun _ : Node p => True) = 1/2 := by
  unfold stake shareCount
  rw [Fintype.card_subtype,filter_true,card_univ]
  field_simp [p.shares_pos.ne']

theorem stake_nonneg (X : Mask p) : 0 ≤ stake X :=
  div_nonneg (shareCount_nonneg _) (by positivity)

theorem stake_mono {X Y : Mask p} (h : ∀ x, X x → Y x) :
    stake X ≤ stake Y := by
  rw [stake,stake,shareCount_sum,shareCount_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (yn_mono (h x)) (Nat.cast_nonneg _)))
    (by positivity)

namespace Stage

@[scoped lcash_rule] theorem stake_rule (X : Mask p) : 0 ≤ stake X ∧ stake X ≤ 1/2 :=
  ⟨stake_nonneg X, by rw [←stake_all (p:=p)]; exact stake_mono (by simp)⟩

end Stage

variable (s : Board p)

/-- Mask selecting one state. -/
def scene : Mask p := fun x => x.s = s

theorem sum_stake : ∑ s : Board p, stake (scene s) = 1/2 := by
  rw [←stake_all (p:=p)]
  simp only [stake,shareCount_sum,yn_true,←sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x.s]
  · simp [scene]
  · intro t _ ne; simp [scene,Ne.symm ne]
  · simp

theorem stake_slice {X : Mask p} (h : ∀ x, X x → x.s = s) :
    stake X = (∑ w : FloorPop s, yn (X ⟨s,w⟩)) * s.shares / (2 * Fintype.card (Share p)) := by
  rw [stake,shareCount_sum,Fintype.sum_sigma,sum_eq_single s]
  · rw [sum_mul]
  · intro t _ ne
    exact sum_eq_zero fun w _ => by rw [yn_eq_zero (fun hx => ne (h _ hx)),zero_mul]
  · simp

theorem stake_scene :
    stake (scene s) = Fintype.card (FloorPop s) * (s.shares : ℝ) /
      (2 * Fintype.card (Share p)) := by
  rw [stake_slice s (X := scene s) (fun _ h => h)]
  simp [scene,Node.s]

theorem stake_freq {X : Mask p} (h : ∀ x, X x → x.s = s) :
    stake X = stake (scene s) * freq (fun w : FloorPop s => X ⟨s,w⟩) := by
  rw [stake_slice s h, stake_scene, ←Fintype.card_mul_expect, freq]
  ring

/-- Stake matches scaled price with very high relative accuracy. -/
theorem valuation :
    Close (p.e.s^450) (stake (scene s)) (p.scale*s.price) := by
  rw [stake_scene,Fintype.card_prod,Fintype.card_prod,card_lane,Fintype.card_fin,
    card_pad,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  have e : p.scale*s.price = s.lanes * (p.half * (s.B/(p.mesh*s.P))^p.e.d) *
      (p.copies/s.P^8) / (2*Fintype.card (Share p)) := by
    rw [Stage.scale,Shape.price,div_pow,mul_pow,pow_add]
    ring
  rw [e]
  apply Close.div_right _ (by positivity)
  exact ((((s.grid_close.pow _).mul_left (by positivity)).mul_left (by positivity)).mul
    s.shares_close).widen (by rises)

theorem value_near : Close (10^7/p.N^40) (stake (scene s)) p.coin :=
  ((valuation s).trans (s.near_unit.mul_left p.scale_pos.le)).widen (by
    have h : p.e.s^450 ≤ 10^6/p.N^40 := by rises
    cash only [h,p.N_pos])

theorem coin_comp : factor2 (stake (scene s)) p.coin :=
  (value_near s).coarse (by rises)

namespace Stage

/-- In particular length unit bounded below by inverse polynomial. -/
@[scoped lcash_rule] theorem coin_rule (p : Stage) : 1/(p.A:ℝ)^3 ≤ p.coin ∧ p.coin ≤ 1 := by
  have h := sum_le_sum (s := univ) (fun (s : Board p) _ => (coin_comp s).2)
  rw [sum_stake,sum_const,card_univ,nsmul_eq_mul] at h
  refine ⟨by rises [h],?_⟩
  cash only [(coin_comp p.blank).1,p.stake_rule (scene p.blank)]

end Stage
end OAI.NumberTheory.EllipticRank.Geo
