module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage.Ride
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage.Sharing

/-!
# Sector incidentals

A nonnegative coin per sector and radius pays for expenditures
beyond the leading rate, in units a/q times radius weight. First moment
via sharing across all bins for each relative shift, then riding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage

open Finset

variable (p : Stage)

def offset (j i : ℕ) := p.J-(i+1)+j

def localCoin (b j i : ℕ) :=
  4 * p.z b * p.ticket b (b+i) (p.start (p.offset j i))

def coin (j i : ℕ) := p.localCoin (p.J * (i / p.J)) j (i % p.J)

theorem coin_nonneg (j i) : 0 ≤ p.coin j i :=
  mul_nonneg (mul_nonneg (by norm_num) (p.z0 _).le) (p.ticket_nonneg ..)

private theorem sum_reindex (b i) :
    (∑ j ∈ range p.J, p.ticket b (b+i) (p.start (p.offset j i))) ≤
      ∑ k ∈ range (2*p.J), p.ticket b (b+i) (p.start k) := by
  let w := p.J - (i+1)
  let f := fun k => p.ticket b (b+i) (p.start k)
  calc
    _ ≤ (range w).sum f + ∑ j ∈ range p.J, f (w+j) :=
      le_add_of_nonneg_left (sum_nonneg (fun _ _ => p.ticket_nonneg ..))
    _ = (range (w+p.J)).sum f := (sum_range_add ..).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (range_mono (by dsimp [w]; omega)) (fun _ _ _ => p.ticket_nonneg ..)

/-- Allowance per reciprocal sector gap. -/
def toll := 2 * (10^5*p.H*p.q*p.J/p.ℓ)


private theorem local_coin_sum (b) :
    (∑ i ∈ range p.J, ∑ j ∈ range p.J, p.localCoin b j i) ≤
      p.toll * (1/p.z b - 1/p.z (b+p.J)) := by
  have nz := p.z0 b
  have := p.H0
  have := p.ℓ0
  have share :
      (∑ i ∈ range p.J, ∑ j ∈ range p.J, p.ticket b (b+i) (p.start (p.offset j i))) ≤
        10^5*p.H*p.q*p.J/p.ℓ * p.weight b (b+p.J) := by
    refine le_trans (sum_le_sum (fun i _ => p.sum_reindex b i))
      (le_trans ?_ (mul_le_mul_of_nonneg_right (p.ride b)
        (p.weight_pos (p.block b)).le))
    rw [sum_comm, sum_mul]
    exact sum_le_sum (fun k _ => p.sum_ticket b (le_trans (by norm_num) (p.start_lo k)))
  have bound : p.z b * p.weight b (b+p.J) ≤ _ :=
    mul_aperture_le nz (p.z_strict (p.block b))
  simp_rw [localCoin, ← mul_sum, toll]
  linear_combination (4*p.z b)*share + (4*(10^5*p.H*p.q*p.J/p.ℓ))*bound

private theorem coin_add (n j i) (hi : i < p.J) :
    p.coin j (p.J*n+i) = p.localCoin (p.J*n) j i := by
  rw [coin, Nat.mul_add_div p.hJ, Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hi]

private theorem coin_partial (n : ℕ) :
    (∑ i ∈ range (p.J*n), ∑ j ∈ range p.J, p.coin j i) ≤
      p.toll * (1/p.M - 1/p.z (p.J*n)) := by
  induction n with
  | zero => simp [p.z_zero]
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add,
      sum_congr rfl (fun i hi => sum_congr rfl
        (fun j (_ : j ∈ range p.J) => p.coin_add n j i (mem_range.mp hi)))]
    linear_combination ih + p.local_coin_sum (p.J*n)

theorem coin_sum :
    (∑ j ∈ range p.J, ∑ i ∈ Ico j (p.J^2), p.coin j i) ≤ p.toll * (1/p.M) := by
  have := p.H0
  have := p.ℓ0
  calc
    _ ≤ ∑ j ∈ range p.J, ∑ i ∈ range (p.J^2), p.coin j i := by
      refine sum_le_sum (fun j _ => sum_le_sum_of_subset_of_nonneg
        (fun i hi => mem_range.mpr (mem_Ico.mp hi).2) (fun _ _ _ => p.coin_nonneg ..))
    _ ≤ _ := by
      rw [sum_comm, sq]
      exact (p.coin_partial p.J).trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (one_div_nonneg.mpr (p.z0 _).le))
        (by unfold toll; positivity))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Stage
