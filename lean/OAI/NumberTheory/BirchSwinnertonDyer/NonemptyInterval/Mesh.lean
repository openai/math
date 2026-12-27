module
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cells of equal length

Generic utilities for equal subdivisions of intervals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.NonemptyInterval

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.NonemptyInterval
variable (I : NonemptyInterval ℝ)

/-- Coordinate of a joint of an `n`-part subdivision. -/
def joint (n k : ℕ) : ℝ := I.fst + k * (I.length / n)

lemma joint_mono (n : ℕ) : Monotone (I.joint n) := by
  intro k l h
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg I.length_nonneg (by positivity))

@[simp] lemma joint_zero (n : ℕ) : I.joint n 0 = I.fst := by simp [joint]

lemma joint_last {n : ℕ} (hn : 0 < n) : I.joint n n = I.snd := by
  simp [joint, mul_div_cancel₀, hn.ne', length]

/-- Equal subdivision intervals. -/
def cell {n : ℕ} (i : Fin n) : NonemptyInterval ℝ where
  toProd := (I.joint n i, I.joint n (i+1))
  fst_le_snd := I.joint_mono n (Nat.le_succ _)

variable {n : ℕ}

lemma cell_le (i : Fin n) : I.cell i ≤ I :=
  ⟨(I.joint_zero n).ge.trans (I.joint_mono n (Nat.zero_le _)),
   (I.joint_mono n i.isLt).trans (I.joint_last i.pos).le⟩

lemma length_cell (i : Fin n) : (I.cell i).length = I.length / n := by
  simp [length, cell, joint, add_mul]

lemma cell_disj {i j : Fin n} (h : i ≠ j) :
    (I.cell i).snd ≤ (I.cell j).fst ∨ (I.cell j).snd ≤ (I.cell i).fst := by
  rcases h.lt_or_gt with h | h
  · exact .inl (I.joint_mono n h)
  · exact .inr (I.joint_mono n h)

/-- Sum of values on cells. -/
lemma sum_cells {G : Type*} [AddCommGroup G] (hn : 0 < n) (f : NonemptyInterval ℝ → G)
    (hf : ∀ A B C : NonemptyInterval ℝ, A ≤ I → B ≤ I → A.snd = B.fst →
      A.fst = C.fst → B.snd = C.snd → f A + f B = f C) :
    ∑ i : Fin n, f (I.cell i) = f I := by
  let A (i : ℕ) : NonemptyInterval ℝ := ⟨(I.fst, I.joint n i),
    (I.joint_zero n).ge.trans (I.joint_mono n (Nat.zero_le _))⟩
  have as (i : ℕ) (hi : i ≤ n) : A i ≤ I :=
    ⟨le_rfl, (I.joint_mono n hi).trans (I.joint_last hn).le⟩
  have hz : f (A 0) = 0 := by
    simpa using hf _ _ _ (as _ (Nat.zero_le _)) (as _ (Nat.zero_le _)) (I.joint_zero n) rfl rfl
  calc
    _ = ∑ i : Fin n, (f (A (i+1)) - f (A i)) := by
      congr; ext i
      rw [eq_sub_iff_add_eq', hf _ _ (A (i+1)) (as i i.isLt.le) (I.cell_le i) rfl rfl rfl]
    _ = _ := by
      have : A n = I := by ext; rfl; exact I.joint_last hn
      rw [Fin.sum_univ_eq_sum_range (fun i => f (A (i+1)) - f (A i)),
          Finset.sum_range_sub (fun i => f (A i)), this, hz, sub_zero]

lemma cell_cover (hn : 0 < n) {x : ℝ} (hx : x ∈ I) : ∃ i : Fin n, x ∈ I.cell i := by
  have hl : I.joint n 0 ≤ x := (I.joint_zero n).le.trans hx.1
  have hu : x ≤ I.joint n n := hx.2.trans (I.joint_last hn).ge
  have H : ∃ k : ℕ, 0 < k ∧ x ≤ I.joint n k := ⟨_, hn, hu⟩
  obtain ⟨hp,h⟩ := Nat.find_spec H
  have := Nat.find_min' H ⟨hn,hu⟩
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨⟨i, by omega⟩, ?_, by change x ≤ I.joint n (i+1); rwa [hi] at h⟩
  change I.joint n i ≤ x
  by_cases he : i = 0
  · exact he ▸ hl
  exact le_of_not_gt (fun hb => Nat.find_min H (by omega : i < _) ⟨by omega, hb.le⟩)

/-- Mesh count for desired maximum cell length; at least one even if singleton. -/
def mesh (δ : ℝ) : ℕ := max 1 ⌈I.length / δ⌉₊
lemma mesh_pos (δ : ℝ) : 0 < I.mesh δ := le_max_left (1:ℕ) _

lemma length_cell_mesh {δ : ℝ} (hδ : 0 < δ) (i : Fin (I.mesh δ)) :
    (I.cell i).length ≤ δ := by
  rw [length_cell, div_le_iff₀ (Nat.cast_pos.mpr (I.mesh_pos δ)), mul_comm, ← div_le_iff₀ hδ]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..))

lemma mesh_bound {δ : ℝ} (hδ : 0 < δ) : (I.mesh δ : ℝ) ≤ I.length / δ + 1 := by
  have h := div_nonneg I.length_nonneg hδ.le
  simp only [mesh, Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (Nat.ceil_lt_add_one h).le

/-- Cells of the same parity are at least one step apart. -/
lemma cell_gap {i j : Fin n} (hc : i.val % 2 = j.val % 2) (hne : i ≠ j) :
    (I.cell i).snd + I.length/n ≤ (I.cell j).fst ∨
    (I.cell j).snd + I.length/n ≤ (I.cell i).fst := by
  have s (i : Fin n) : (I.cell i).snd + I.length/n = I.joint n (i+2) := by
    change I.joint n (i+1) + _ = _
    simp [joint]; ring_nf
  rw [s,s]
  rcases hne.lt_or_gt with h | h
  · exact .inl (I.joint_mono n (by omega : (i : ℕ) + 2 ≤ j))
  · exact .inr (I.joint_mono n (by omega : (j : ℕ) + 2 ≤ i))

end OAI.NumberTheory.BirchSwinnertonDyer.NonemptyInterval
