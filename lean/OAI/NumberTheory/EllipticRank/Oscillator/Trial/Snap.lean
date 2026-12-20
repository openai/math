module
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.RankCircuits.Hearth.Fuel
public import OAI.NumberTheory.RankCircuits.Ramp.Mask
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Tick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env}

namespace Bands
open Hearth

/-- Snap up to integral time. -/
@[internal] def skipTime (t : ℝˢ) : ℝˢ :=
  hnceil (clockCap+t) - clockCap

private theorem skip_spec {t : ℝˢ} (h : |t| ≤ clockCap) :
    t ≤ skipTime t ∧ skipTime t ≤ t+1 ∧ |skipTime t| ≤ clockCap := by
  have c : ∃ k : ℕˢ, (k : ℝˢ) = clockCap := by
    refine ⟨WN^4, ?_⟩
    rw [clockCap, ← WN_cast]
    standardize; rw [Nat.cast_pow]
  obtain ⟨k,e⟩ := c
  rw [skipTime,← e]
  rw [← e] at h
  standardize with h
  have p : (⌈(k:ℝ)+t⌉₊ : ℝ) ≤ k+(k:ℝ) := by
    rw [← Nat.cast_add]; exact_mod_cast Nat.ceil_le.mpr (by push_cast; linarith [abs_le.mp h])
  have l := Nat.le_ceil ((k:ℝ)+t)
  have r := Nat.ceil_lt_add_one (show 0 ≤ (k:ℝ)+t by linarith [abs_le.mp h])
  exact ⟨by linarith,by linarith, abs_le.mpr ⟨by linarith [abs_le.mp h],by linarith⟩⟩

theorem skip_error {t} (h : |t| ≤ clockCap) :
    t ≤ skipTime t ∧ skipTime t ≤ t+1 := ⟨(skip_spec h).1,(skip_spec h).2.1⟩

theorem skip_cap {t} (h : |t| ≤ clockCap) :
    |skipTime t| ≤ clockCap := (skip_spec h).2.2

private theorem skip_le {s t : ℝˢ} (h : s-t ≤ 4*T) : skipTime s - skipTime t ≤ 4*T := by
  let k := 4*TN
  have e : (k : ℝˢ) = 4*T := by
    unfold k; rw [← TN_cast]
    standardize; push_cast; rfl
  rw [skipTime,skipTime, sub_sub_sub_cancel_right,← e]; rw [← e] at h
  generalize clockCap = C
  standardize with h
  rw [sub_le_iff_le_add',← Nat.cast_add]
  exact_mod_cast Nat.ceil_le.mpr (by push_cast at *; linarith [Nat.le_ceil (C+t)])

theorem skip_dist {s t} (h : |s-t| ≤ 4*T) : |skipTime s - skipTime t| ≤ 4*T := by
  cash [skip_le (s:=s) (t:=t) (by cash),skip_le (s:=t) (t:=s) (by cash)]

theorem skip_terse {t} (h : |t| ≤ clockCap) : Terse (skipTime t) := by
  let k := hnceil (clockCap+t)
  have b : |(k:ℝˢ) - clockCap| ≤ clockCap := skip_cap h
  have q := terse_small_nat (n:=k) (by trop)
  change Terse ((k:ℝˢ) - clockCap)
  brief

@[internal] def skipFuel (f : Fuel) : Fuel :=
  ★[s:=opack skipTime](f.map id (fun _ => s))

@[simp] theorem skipFuel_one (r t) : skipFuel (.one r t) = .one r (skipTime t) := by
  standardize; rfl
@[simp] theorem skipFuel_pair (r t u v) :
    skipFuel (.pair r t u v) = .pair r (skipTime t) u (skipTime v) := by
  standardize; rfl

theorem skip_ok {f : Fuel} (p : f.OK) : (skipFuel f).OK := by
  cases f using Fuel.cases <;> simp at p ⊢
  · exact skip_cap p
  exact ⟨p.1, skip_cap p.2.1, skip_cap p.2.2⟩

theorem skipFuel_terse {f : Fuel} (p : f.OK) : Terse (skipFuel f) := by
  cases f using Fuel.cases <;> simp at p ⊢
  · brief [skip_terse p]
  · brief [skip_terse p.2.1,skip_terse p.2.2]

theorem skip_has {f : Fuel} {r t} (p : f.Has r t) :
    (skipFuel f).Has r (skipTime t) := by
  cases f using Fuel.cases <;> simp at p ⊢
  · exact ⟨p.1,congrArg _ p.2⟩
  exact p.imp (fun q => ⟨q.1,congrArg _ q.2⟩) (fun q => ⟨q.1,congrArg _ q.2⟩)

@[simp] theorem skip_uses (f : Fuel) (r) : (skipFuel f).Uses r ↔ f.Uses r := by
  cases f using Fuel.cases <;> simp

theorem skip_price (r c) {t} (h : |t| ≤ clockCap) :
    price E r (skipTime t) c ≤ 3 * price E r t c := by
  have e : hexp (skipTime t) ≤ 3 * hexp t := by
    have q := (skip_error h).2
    generalize skipTime t = z at *
    standardize with q
    refine (Real.exp_le_exp.mpr q).trans ?_
    rw [Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (Real.exp_pos _).le
  unfold price rowPrice rowRate
  rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm (3:ℝˢ)]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (by trop)) (sq_nonneg _)) (sq_nonneg _)
