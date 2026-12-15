/-
Compare Mathlib.Analysis.Complex.Trigonometric.
PositivityExt boilerplate in evalRate and evalCosh.

Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir
-/
/-
Compare Mathlib.Tactic.Positivity.Basic.
PositivityExt boilerplate in evalRate.

Copyright (c) 2022 Mario Carneiro, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Heather Macbeth, Yaël Dillies
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace OAI.NumberTheory.Beal

open Filter
open scoped Topology

noncomputable section

/-- A large integer, together with its powers (opaque to protect large exponents). -/
structure Rate where
  /-- Integer parameter. Prefer `s.r 1` (real) or `s.n 1` (natural). -/
  base : ℕ
  one_lt_base : 1 < base
  log_big : 10^30 ≤ Real.log base
  /-- Real powers. -/
  r : ℤ → ℝ
  r_eq (k) : r k = (base : ℝ) ^ k
  /-- Natural powers. -/
  n : ℕ → ℕ
  n_eq (k) : n k = base ^ k

namespace Rate

variable (s : Rate)

theorem base_pos : 0 < s.base := lt_trans Nat.zero_lt_one s.one_lt_base
theorem one_lt_cast_base : (1 : ℝ) < s.base := by exact_mod_cast s.one_lt_base
theorem cast_base_pos : (0 : ℝ) < s.base := Nat.cast_pos.2 s.base_pos

theorem r_pos (k) : 0 < s.r k := by rw [r_eq]; exact zpow_pos s.cast_base_pos k
theorem r_pos' (k) : s.r k ≠ 0 := (s.r_pos k).ne'

instance (k) : NeZero (s.r k) := ⟨s.r_pos' k⟩

theorem r_strictMono : StrictMono s.r := by
  intro i j h
  rw [r_eq, r_eq]
  exact zpow_right_strictMono₀ s.one_lt_cast_base h

@[simp] theorem r_zero : s.r 0 = 1 := by rw [r_eq, zpow_zero]
theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem r_add (i j) : s.r (i+j) = s.r i * s.r j := by
  simp only [r_eq, zpow_add₀ s.cast_base_pos.ne']
theorem r_neg (i) : s.r (-i) = (s.r i)⁻¹ := by simp only [r_eq, zpow_neg]
theorem r_sub (i j) : s.r (i-j) = s.r i / s.r j := by
  rw [sub_eq_add_neg, r_add, r_neg, div_eq_mul_inv]
theorem r_mul (i j) : s.r (i*j) = s.r i ^ j := by simp only [r_eq, zpow_mul]
theorem r_pow (i) (k : ℕ) : (s.r i) ^ k = s.r (i*k) := by rw [r_mul, zpow_natCast]

theorem log_r (k) : Real.log (s.r k) = k * Real.log (s.r 1) := by
  rw [r_one, r_eq, Real.log_zpow]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big

theorem big : 10^30 < s.r 1 :=
  s.log_big'.trans_lt <|
    (Real.log_le_sub_one_of_pos (s.r_pos 1)).trans_lt (sub_lt_self _ zero_lt_one)

theorem n_pos (k) : 0 < s.n k := by rw [n_eq]; exact pow_pos s.base_pos k

instance (k) : NeZero (s.n k) := ⟨(s.n_pos k).ne'⟩

theorem n_strictMono : StrictMono s.n := by
  intro i j h
  rw [n_eq, n_eq]
  exact Nat.pow_lt_pow_right s.one_lt_base h

@[simp] theorem n_zero : s.n 0 = 1 := by rw [n_eq, pow_zero]
theorem n_one : s.n 1 = s.base := by rw [n_eq, pow_one]
theorem n_add (i j) : s.n (i+j) = s.n i * s.n j := by simp only [n_eq, pow_add]
theorem n_mul (i j) : s.n (i*j) = s.n i ^ j := by simp only [n_eq, pow_mul]

@[simp] theorem cast_n (k) : (s.n k : ℝ) = s.r k := by
  rw [n_eq, r_eq, Nat.cast_pow, zpow_natCast]

theorem injective_base : Function.Injective base := by
  rintro ⟨b, _, _, r, hr, n, hn⟩ ⟨b', _, _, r', hr', n', hn'⟩ h
  change b = b' at h
  subst b'
  obtain rfl : r = r' := funext fun i => (hr i).trans (hr' i).symm
  obtain rfl : n = n' := funext fun i => (hn i).trans (hn' i).symm
  rfl

instance : LinearOrder Rate := LinearOrder.lift' base injective_base

theorem exists_lt_base (k : ℕ) : ∃ s : Rate, k < s.base := by
  have h : Tendsto (fun b : ℕ => Real.log b) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hk,h1,h2⟩ := ((eventually_gt_atTop k).and
    ((eventually_gt_atTop 1).and (h.eventually (eventually_ge_atTop (10^30))))).exists
  exact ⟨⟨b, h1, h2, _, fun _ => rfl, _, fun _ => rfl⟩, hk⟩

instance : Nonempty Rate := by obtain ⟨s,_⟩ := exists_lt_base 0; exact ⟨s⟩

instance : NoMaxOrder Rate := ⟨fun s => exists_lt_base s.base⟩

theorem tendsto_base : Tendsto base atTop atTop :=
  tendsto_atTop.mpr fun k => by
    obtain ⟨s,h⟩ := exists_lt_base k
    exact (eventually_ge_atTop s).mono fun _ ht => le_trans h.le ht

theorem tendsto_n {k : ℕ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.n k) atTop atTop :=
  tendsto_atTop_mono (fun s => (s.n_one.ge).trans (s.n_strictMono.monotone h))
    tendsto_base

theorem tendsto_atTop {k : ℤ} (h : 0 < k) :
    Tendsto (fun s : Rate => s.r k) atTop atTop := by
  have h₁ : 1 ≤ k := Int.add_one_le_iff.mpr h
  exact tendsto_atTop_mono (fun s => s.r_one.ge.trans (s.r_strictMono.monotone h₁))
    (tendsto_natCast_atTop_atTop.comp tendsto_base)

theorem tendsto_zero {k : ℤ} (h : k < 0) :
    Tendsto (fun s : Rate => s.r k) atTop (𝓝 0) := by
  have t := tendsto_inv_atTop_zero.comp (Rate.tendsto_atTop (neg_pos.mpr h))
  simpa only [Function.comp_def, Rate.r_neg, inv_inv] using t

theorem big_r (x : ℝ) : ∀ᶠ s : Rate in atTop, x ≤ s.r 1 :=
  (Rate.tendsto_atTop zero_lt_one).eventually (eventually_ge_atTop x)

theorem big_n (x : ℕ) : ∀ᶠ s : Rate in atTop, x ≤ s.n 1 :=
  (tendsto_n Nat.zero_lt_one).eventually (eventually_ge_atTop x)

theorem small {x : ℝ} (h : 0 < x) : ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x :=
  (Rate.tendsto_zero (neg_neg_of_pos zero_lt_one)).eventually (ge_mem_nhds h)

theorem both {x : ℝ} (h : 0 < x) :
    ∀ᶠ s : Rate in atTop, s.r (-1) ≤ x ∧ x ≤ s.r 1 :=
  (small h).and (big_r x)

end Rate

end

end OAI.NumberTheory.Beal

namespace OAI.NumberTheory.Beal.Rate

open Lean Qq Mathlib.Meta.Positivity

/-- Positivity on rate powers. -/
@[positivity Rate.r _ _, Rate.n _ _]
meta def evalRate : PositivityExt where
  eval {u α} _ inst e :=
    match inst with
    | none => pure .none
    | some _ => match u, α, e with
      | 0, ~q(ℝ), ~q(Rate.r $s $k) => do
        assertInstancesCommute
        return .positive q(Rate.r_pos $s $k)
      | 0, ~q(ℕ), ~q(Rate.n $s $k) => do
        assertInstancesCommute
        return .positive q(Rate.n_pos $s $k)
      | _, _, _ => pure .none

end OAI.NumberTheory.Beal.Rate
