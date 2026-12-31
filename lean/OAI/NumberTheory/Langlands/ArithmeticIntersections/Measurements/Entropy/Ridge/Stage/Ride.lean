module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage.Passage

/-!
# Riding the ridge

Over short chunks of the relative-shift grid, cut each band in two
by reflection through a fixed center. Both resulting subbands have
fixed centers; lengths run in steps of two grid units. Hence summing
price across all shifts costs a factor proportional to inverse band length.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

open Finset

variable (p : Stage) (base : ℕ)

/-- Shift coordinate at `k = J+j-i-1` with `i` relative to the start
of an octave-wide sector. -/
def start (k : ℕ) : ℝ := p.δ * ((k:ℝ)-p.J)

theorem start_add (k i : ℕ) : p.start (k+i) = p.start k + p.δ*i := by
  unfold start; push_cast; ring

theorem start_lo (k : ℕ) : -1 ≤ p.start k := by
  unfold start
  rw [mul_sub, p.step]
  linarith [log2_hi, mul_nonneg p.δ0.le (Nat.cast_nonneg k)]

theorem start_hi {k : ℕ} (hk : k ≤ 2*p.J) : p.start k ≤ 1 := by
  have h : (k:ℝ) ≤ 2*p.J := by exact_mod_cast hk
  unfold start
  have := p.δ0
  linear_combination p.δ*h + p.step + log2_hi.le

/-- Price on the shifting band, with a cushion for splitting and incidentals. -/
def ask (k : ℕ) := p.price base (p.block base) (p.start k) + 3*p.q


private def swing (k i : ℕ) :=
  p.cum base (p.start k + 3*p.t/4) (p.t/2 + 2*p.δ*i) -
  p.cum base (p.start k + p.t/4) (p.t/2 - 2*p.δ*i + 2*p.δ)

private theorem swing_step (k i : ℕ) (hi : p.δ*i ≤ p.t/10) :
    p.δ * (p.ask base (k+i) - 117*p.q) ≤
      p.swing base k (i+1) - p.swing base k i := by
  let x := p.start k + p.δ*i
  let y := p.start k + p.t/2 - p.δ*i
  let L := p.t/2 - 2*p.δ*i
  let R := p.t/2 + 2*p.δ*i
  have := p.δ0
  have := p.t0
  have : 0 ≤ p.δ*i := by positivity
  have hx : -3 ≤ x := by unfold x; linarith [p.start_lo k]
  have hy : x < y := by unfold x y; linarith
  have hz : y < x+p.t := by unfold x y; linarith
  have cut := p.cut_band base x y (by linarith) hy hz
  have a := p.sample base x y (p.start k + p.t/4) L
    (by unfold x y; ring) (by unfold x y L; ring) hx hy
  have b := p.sample base y (x+p.t) (p.start k + 3*p.t/4) R
    (by unfold x y; ring) (by unfold x y R; ring) (hx.trans hy.le) hz

  unfold ask swing
  rw [p.start_add, Nat.cast_add, Nat.cast_one,
    show p.t/2 + 2*p.δ*(i+1) = R + 2*p.δ by unfold R; ring,
    show p.t/2 - 2*p.δ*(i+1) + 2*p.δ = L by unfold L; ring]
  linear_combination p.δ * cut + a + b

private theorem swing_bound {k i : ℕ} (hk : k ≤ 2*p.J) (hi : p.δ*i ≤ p.t/10) :
    |p.swing base k i| ≤ 400*p.H*p.q := by
  have := p.start_lo k
  have := p.start_hi hk
  have := p.t0
  have := p.t_hi
  have := p.δ0
  have : 0 ≤ p.δ*i := by positivity
  have a := p.cum_bound base (c := p.start k + p.t/4) (T := p.t/2 - 2*p.δ*i + 2*p.δ)
    (by rw [abs_le]; constructor <;> linarith) (by linarith)
    (by linarith [p.small, p.ℓ_hi])
  have b := p.cum_bound base (c := p.start k + 3*p.t/4) (T := p.t/2 + 2*p.δ*i)
    (by rw [abs_le]; constructor <;> linarith) (by linarith) (by linarith)
  rw [swing, abs_le]
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

private theorem chunk {k n : ℕ} (hk : k ≤ 2*p.J) (hn : p.δ*n ≤ p.t/10) :
    p.δ * (∑ i ∈ range n, p.ask base (k+i)) ≤ 1000*p.H*p.q := by
  have sw := sum_le_sum (s := range n) fun i hi => p.swing_step base k i
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hi).le) p.δ0.le).trans hn)
  rw [sum_range_sub, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at sw
  have e : p.δ*↑(0:ℕ) ≤ p.t/10 := by have := p.t0; push_cast; linarith
  have sm : 117*(p.δ*n) ≤ 200*p.H := by linarith [p.hH, p.t_hi]
  linear_combination sw + (p.q:ℝ)*sm +
    (abs_le.mp (p.swing_bound base hk hn)).2 + (abs_le.mp (p.swing_bound base hk e)).1

private theorem chunks {k n : ℕ} (hn : k+n ≤ 2*p.J) :
    p.ℓ*p.δ * (∑ i ∈ range n, p.ask base (k+i)) ≤
      (p.ℓ + 20*p.δ*n) * (1000*p.H*p.q) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    have := p.H0
    have := p.ℓ0
    have := p.δ0
    have := p.t0
    have hk : k ≤ 2*p.J := by omega
    rcases le_or_gt (p.δ*n) (p.t/10) with small | large
    · have : 0 ≤ 20*p.δ*n*(1000*p.H*p.q) := by positivity
      linear_combination p.ℓ * p.chunk base hk small + this
    obtain ⟨m, up, lo⟩ : ∃ m : ℕ, p.δ*m ≤ p.t/10 ∧ p.ℓ ≤ 20*p.δ*m := by
      let x := p.t / 10 / p.δ
      refine ⟨⌊x⌋₊, (le_div_iff₀' p.δ0).mp
        (Nat.floor_le (by unfold x; positivity : 0 ≤ x)), ?_⟩
      have : p.ℓ/20 + p.δ ≤ p.t/10 := by unfold t; linarith [p.small]
      linarith [(div_lt_iff₀ p.δ0).mp (Nat.lt_floor_add_one x)]
    have mp : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at lo; linarith)
    have mn : m < n :=
      Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ p.δ0).mp (up.trans_lt large))
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le mn.le
    have rem := ih l (by omega) (k := k+m) (by omega)
    rw [sum_range_add]
    simp_rw [← Nat.add_assoc, Nat.cast_add]
    linear_combination p.ℓ * p.chunk base hk up + rem + (1000*p.H*p.q)*lo

theorem ride :
    (∑ k ∈ range (2*p.J), p.ask base k) ≤ 10^5*p.H*p.q*p.J/p.ℓ := by
  have h := p.chunks base (k := 0) (n := 2*p.J) (by simp)
  simp only [zero_add, Nat.cast_mul, Nat.cast_ofNat] at h
  have small : p.ℓ + 20*p.δ*(2*p.J) ≤ 100*p.δ*p.J := by
    linarith [p.ℓ_hi, p.step, log2_lo]
  rw [le_div_iff₀ p.ℓ0]
  have := p.H0
  apply le_of_mul_le_mul_left _ p.δ0
  linear_combination h + (1000*p.H*p.q)*small

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage
