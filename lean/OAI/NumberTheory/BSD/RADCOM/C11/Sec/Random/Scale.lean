module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Rand
open Filter Topology

def wave (n : ℕ) : ℕ := n+1
def amp (n : ℕ) : ℕ := wave n ^ 2
def den (n : ℕ) : ℕ := amp n ^ 2
def vol (n : ℕ) : ℝ := den n

instance wave_ne (n) : NeZero (wave n) := by unfold wave; infer_instance
instance amp_ne (n) : NeZero (amp n) := by unfold amp; infer_instance
instance den_ne (n) : NeZero (den n) := by unfold den; infer_instance

lemma wave_pos (n) : 0 < wave n := NeZero.pos _
lemma amp_pos (n) : 0 < amp n := NeZero.pos _
lemma den_pos (n) : 0 < den n := NeZero.pos _
lemma vol_pos (n) : 0 < vol n := Nat.cast_pos.mpr (den_pos n)

lemma vol_eq (n) : vol n = (amp n : ℝ)^2 := by simp [vol, den]

lemma wave_top : Tendsto (fun n ↦ (wave n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

lemma vol_top : Tendsto vol atTop atTop := by
  unfold vol den amp
  push_cast
  have h : Tendsto (fun x : ℝ ↦ x^2) atTop atTop := tendsto_pow_atTop (by decide)
  exact h.comp (h.comp wave_top)

lemma const_div_vol (c) : Tendsto (fun n ↦ c / vol n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop vol_top

def count (c : ℝ) (n : ℕ) : ℕ := ⌊c * vol n⌋₊

lemma count_le {c} (hc : 0 ≤ c) (n) : (count c n : ℝ) ≤ c * vol n :=
  Nat.floor_le (mul_nonneg hc (vol_pos n).le)

lemma lt_count (c n) : c * vol n < (count c n : ℝ) + 1 := Nat.lt_floor_add_one _

lemma count_natCast (k : ℕ) (n) : count k n = k * den n := by
  rw [count, vol, ← Nat.cast_mul, Nat.floor_natCast]

variable {J : Type}

/-- All batch indices. -/
abbrev Batch (a : J → ℝ) (n : ℕ) := Σ j, Fin (count (a j) n)

def rounded (a : J → ℝ) (n : ℕ) : J → ℝ :=
  fun j ↦ count (a j) n / vol n

lemma tendsto_rounded {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    Tendsto (rounded a) atTop (𝓝 a) := by
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  have h : Tendsto (fun n ↦ a j - 1 / vol n) atTop (𝓝 (a j)) := by
    simpa using (const_div_vol 1).const_sub (a j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_
    (fun n ↦ (div_le_iff₀ (vol_pos n)).mpr (count_le (ha j) n))
  intro n
  change a j - 1 / vol n ≤ count (a j) n / vol n
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (vol_pos n)]
  exact (lt_count ..).le

variable [Fintype J]

lemma sum_batch (a : J → ℝ) (n : ℕ) (f : J → ℝ) :
    ∑ i : Batch a n, f i.1 = ∑ j, count (a j) n * f j := by
  simp [Fintype.sum_sigma]

def mass (a : J → ℝ) : ℝ := ∑ j, a j

def total (a : J → ℝ) (n : ℕ) : ℝ := Fintype.card (Batch a n)

lemma total_eq (a : J → ℝ) (n) : total a n = ∑ j, (count (a j) n : ℝ) := by
  simp [total]

lemma total_le {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) (n) :
    total a n ≤ mass a * vol n := by
  rw [total_eq, mass, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ count_le (ha j) n

lemma total_ratio {a : J → ℝ} (ha : ∀ j, 0 ≤ a j) :
    Tendsto (fun n ↦ total a n / vol n) atTop (𝓝 (mass a)) := by
  simp only [total_eq, div_eq_mul_inv, Finset.sum_mul]
  simpa only [rounded, div_eq_mul_inv] using! tendsto_finsetSum Finset.univ
    (fun j _ ↦ tendsto_pi_nhds.mp (tendsto_rounded ha) j)

end OAI.NumberTheory.BSD.RADCOM.C11.Rand
