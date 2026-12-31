module

public import OAI.NumberTheory.Langlands.ArchBlock
public import Mathlib.Data.Multiset.MapFold

/-!
# Archimedean blocks: basic operations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchBlock

variable (b : ArchBlock) (s t : ℂ)

theorem dim_pos : 0 < b.dim := by cases b <;> simp [dim]

@[simp] theorem card_weights : b.weights.card = b.dim := by cases b <;> rfl

@[simp] theorem card_shifts : b.shifts.card = b.degree * b.dim := by cases b <;> rfl

@[simp] theorem degree_twist : (b.twist s).degree = b.degree := by cases b <;> rfl

@[simp] theorem degree_dual : b.dual.degree = b.degree := by cases b <;> rfl

@[simp] theorem dim_twist : (b.twist s).dim = b.dim := by cases b <;> rfl

@[simp] theorem dim_dual : b.dual.dim = b.dim := by cases b <;> rfl

@[simp] theorem exponent_twist : (b.twist s).exponent = b.exponent + s := by cases b <;> rfl

@[simp] theorem exponent_dual : b.dual.exponent = -b.exponent := by cases b <;> rfl

@[simp] theorem iPow_twist : (b.twist s).iPow = b.iPow := by cases b <;> rfl

@[simp] theorem iPow_dual : b.dual.iPow = b.iPow := by cases b <;> simp [dual, iPow]

@[simp] theorem eps_twist : (b.twist s).eps = b.eps := by simp [eps]

@[simp] theorem eps_dual : b.dual.eps = b.eps := by simp [eps]

@[simp] theorem twist_zero : b.twist 0 = b := by cases b <;> simp [twist]

@[simp] theorem dual_dual : b.dual.dual = b := by cases b <;> simp [dual]

theorem twist_twist : (b.twist s).twist t = b.twist (s + t) := by
  cases b <;> simp [twist, add_assoc]

theorem dual_twist : (b.twist s).dual = b.dual.twist (-s) := by
  cases b <;> simp [twist, dual, add_comm]

@[simp] theorem shifts_twist : (b.twist s).shifts = b.shifts.map (· + s) := by
  cases b <;> simp [twist, shifts, add_assoc, add_left_comm, add_comm]

@[simp] theorem weights_twist : (b.twist s).weights = b.weights.map (· + (0, s)) := by
  cases b <;> simp [twist, weights]

@[simp] theorem weights_dual : b.dual.weights = b.weights.map (- ·) := by
  cases b <;> simp [dual, weights]
  exact Multiset.pair_comm _ _

theorem snd_of_mem_weights {a} (h : a ∈ b.weights) : a.2 = b.exponent := by
  cases b <;> simp [weights] at h
  · rw [h]; rfl
  · rcases h with rfl | rfl <;> rfl
  · rw [h]; rfl

theorem weights_nonempty : ∃ a, a ∈ b.weights :=
  Multiset.card_pos_iff_exists_mem.mp (by rw [card_weights]; exact dim_pos _)

/-- Block after reversing orientation. -/
def mirror : ArchBlock → ArchBlock
  | complex m s => complex (-m) s
  | b => b

theorem mirror_eq (h : b.degree = 1) : b.mirror = b := by
  cases b
  · rfl
  · rfl
  · simp [degree] at h

@[simp] theorem mirror_mirror : b.mirror.mirror = b := by cases b <;> simp [mirror]

@[simp] theorem degree_mirror : b.mirror.degree = b.degree := by cases b <;> rfl

@[simp] theorem dim_mirror : b.mirror.dim = b.dim := by cases b <;> rfl

@[simp] theorem shifts_mirror : b.mirror.shifts = b.shifts := by cases b <;> simp [mirror, shifts]

@[simp] theorem exponent_mirror : b.mirror.exponent = b.exponent := by cases b <;> rfl

@[simp] theorem iPow_mirror : b.mirror.iPow = b.iPow := by cases b <;> simp [mirror, iPow]

@[simp] theorem eps_mirror : b.mirror.eps = b.eps := by simp [eps]

/-- Effect of changing orientation on weights. -/
def flipWeight (a : ℤ × ℂ) : ℤ × ℂ := (-a.1, a.2)

@[simp] theorem weights_mirror : b.mirror.weights = b.weights.map flipWeight := by
  cases b <;> simp [mirror, weights, flipWeight]
  exact Multiset.pair_comm _ _

@[simp] theorem flipWeight_flipWeight (a) : flipWeight (flipWeight a) = a := by simp [flipWeight]

@[simp] theorem flipWeight_add (a b) : flipWeight (a + b) = flipWeight a + flipWeight b := by
  ext <;> simp [flipWeight, add_comm]

end OAI.NumberTheory.Langlands.ArchBlock
