module

public import OAI.NumberTheory.EllipticRank.Scale
public import OAI.NumberTheory.EllipticRank.ScaleEj
import all OAI.NumberTheory.RankCircuits.ScaleSeq

public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Clock bit length. -/
def bit : ℕˢ := Qbits 510000000 / 1048576

/-- Clock size unit. A small standard power of Q510M. -/
@[expose] def n : ℕˢ := 2 ^ bit

/-- Geometry power unit. -/
@[expose] def N0 : ℕˢ := n ^ 128

/-- Ballast dimension. -/
@[expose] def ballast : ℕˢ := N0 ^ 200

theorem bit_split : bit * 1048576 = Qbits 510000000 := by
  suffices h : (1048576 : ℕˢ) ∣ Qbits 510000000 by
    unfold bit
    standardize with h
    exact Nat.div_mul_cancel h
  generalize hi : 510000000 = i
  rw [Qbits_def]
  have hl : (20 : ℕˢ) ≤ idx := by
    exact_mod_cast (show (20 : ℝˢ) ≤ idx by trop)
  generalize idx = x at hl ⊢
  standardize with hl
  simp at hl ⊢
  exact pow_dvd_pow 2 (show 20 ≤ x ^ (i+1) from
    hl.trans (le_self_pow₀ (by omega) (by omega)))

@[trop_trigger hnatCast]
theorem bit_trigger : (bit : ℝˢ) * 1048576 = Qbits 510000000 := by exact_mod_cast bit_split

theorem n_split : n ^ 1048576 = QN 510000000 := by
  rw [n, QN, ←bit_split]
  suffices ∀ (x : ℕˢ) (k : ℕ), ((2 : ℕˢ) ^ x)^k = 2 ^ (x * ↑k) by
    exact this _ _
  intro x k
  standardize
  simp
  exact (pow_mul 2 x k).symm

@[trop_trigger hnatCast]
theorem n_trigger : 0 < (n : ℝˢ) ∧ (n : ℝˢ)^1048576 = Q 510000000 := by
  constructor
  · unfold n
    standardize
    positivity
  · rw [←hnatCast_pow, n_split]; rfl

@[trop_trigger hlog]
theorem hlog_n_trigger : hlog (n : ℝˢ) * 1048576 = hlog (Q 510000000) := by
  rw [←n_trigger.2]
  standardize
  rw [Real.log_pow]
  rw [mul_comm]

@[trop_trigger hnatCast]
theorem N0_trigger : (N0 : ℝˢ) = (n : ℝˢ) ^ 128 :=
  hnatCast_pow _ _

@[trop_trigger hlog]
theorem hlog_N0_trigger : hlog (N0 : ℝˢ) = 128 * hlog (n : ℝˢ) := by
  rw [N0_trigger]
  standardize
  simp only [Real.log_pow]

@[trop_trigger hnatCast]
theorem ballast_trigger : (ballast : ℝˢ) = (N0 : ℝˢ) ^ 200 :=
  hnatCast_pow _ _

example : 1 ≺ₐ[(ballast : ℝˢ)] Ej 1 ∧ 1 ≺ (n : ℝˢ) := by trop

end OAI.NumberTheory.EllipticRank.Geo
