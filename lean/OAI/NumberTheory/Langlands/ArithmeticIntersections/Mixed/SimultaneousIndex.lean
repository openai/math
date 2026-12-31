module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Weight

/-!
# Scalar diagram indices

Paper 1, mixed:diagram. Use the additive group because of the averaging argument.
Legal indices are simply nonnegative elements. The degree and single-prime constructors
are `i.degree` and `Finsupp.single p t`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

/-- Signed finite-support index over all primes. -/
abbrev Ix := Nat.Primes →₀ ℝ

namespace Ix

variable {i j : Ix}

theorem degree_nonneg (h : 0 ≤ i) : 0 ≤ i.degree :=
  Finsupp.sum_nonneg' (h₁ := fun _ x => x) h

theorem degree_le (h : i ≤ j) : i.degree ≤ j.degree := by
  rw [← sub_nonneg, ← map_sub]
  exact degree_nonneg (sub_nonneg.mpr h)

theorem single_le (h : 0 ≤ i) (p : Nat.Primes) : Finsupp.single p (i p) ≤ i := by
  classical
  intro q
  by_cases hp : p = q
  · subst q
    rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hp)]
    exact h q

theorem le_degree (h : 0 ≤ i) (p : Nat.Primes) : i p ≤ i.degree :=
  (Finsupp.degree_single p _).ge.trans (degree_le (single_le h p))

end Ix

/-- Legal width transition along index `i`, in emitter orientation. -/
structure Hop (w w' : ℝ) (i : Ix) : Prop where
  nn : 0 ≤ i
  tgt : 0 ≤ w'
  sub_degree : w - i.degree = w'

namespace Hop

variable {w w' w'' : ℝ} {i j : Ix}

theorem degree_le (h : Hop w w' i) : i.degree ≤ w :=
  sub_nonneg.mp (h.sub_degree.symm ▸ h.tgt)

theorem src (h : Hop w w' i) : 0 ≤ w :=
  (Ix.degree_nonneg h.nn).trans h.degree_le

theorem zero (hw : 0 ≤ w) : Hop w w 0 :=
  ⟨le_rfl, hw, by rw [map_zero, sub_zero]⟩

theorem trans (h : Hop w w' i) (k : Hop w' w'' j) : Hop w w'' (i + j) :=
  ⟨add_nonneg h.nn k.nn, k.tgt, by rw [map_add, ← sub_sub, h.sub_degree, k.sub_degree]⟩

theorem of_le (hi : 0 ≤ i) (hw : i.degree ≤ w) : Hop w (w - i.degree) i :=
  ⟨hi, sub_nonneg.mpr hw, rfl⟩

end Hop

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
