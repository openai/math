module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local.Slot
public import OAI.NumberTheory.BirchSwinnertonDyer.Iter

/-!
# Radius for the disk calculation

Grid cutoff `q`, arithmetic parameters for the shift leg and the probe.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling
open Local

structure Radius (p : Nat.Primes) where
  q : ℕ

namespace Radius
variable {p : Nat.Primes} (r : Radius p)

def Q : ℕ := (p : ℕ) ^ (r.q + 1)
def k : ℕ := r.Q - 1
def m : ℕ := ∑ i ∈ Finset.range (r.q + 1), (p : ℕ) ^ i

def high (j : ℕ) : ℝ := grid p (r.q + j)
abbrev cut := r.high 0

lemma cut_eq_grid : r.cut = grid p r.q := rfl

lemma high_nonneg (j : ℕ) : 0 ≤ r.high j := grid_nonneg ..

lemma high_strictMono : StrictMono r.high :=
  fun _ _ h ↦ grid_strictMono p (Nat.add_lt_add_left h _)

lemma high_mono : Monotone r.high := r.high_strictMono.monotone

lemma high_add (i j : ℕ) : r.high (i + j) = r.high i + grid p j := by
  simp [high, grid, ← add_assoc, add_mul]

lemma Q_gt : 1 < r.Q := one_lt_pow₀ p.2.one_lt (by simp)

lemma k_pos : 0 < r.k := Nat.sub_pos_of_lt r.Q_gt

lemma k_add_one : r.k + 1 = r.Q := Nat.sub_add_cancel r.Q_gt.le

lemma m_mul : r.m * ((p : ℕ) - 1) = r.k :=
  geom_sum_mul_of_one_le p.2.one_lt.le _

lemma m_le : r.m ≤ r.k := by
  rw [← r.m_mul]
  exact Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt p.2.one_lt)

end Radius
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Filling
