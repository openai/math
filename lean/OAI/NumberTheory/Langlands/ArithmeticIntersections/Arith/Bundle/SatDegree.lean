module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree

/-!
# Degrees via saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A : R.Bundle} {U : Sb A.obj} {X : A.Cut}

theorem Rational.d_eq (h : A.Rational X) : A.d X = R.deg (A.sat X).obj := by
  apply le_antisymm
  · refine A.d_le fun U k => EReal.coe_le_coe (R.deg_le_of_le (h.le_sat_iff.mpr k.le) ?_)
    rw [← A.rank_fiber, ← A.rank_fiber, h.fiber_sat, k]
  · simpa only [h.fiber_sat] using A.deg_le_d_fiber (A.sat X)

theorem IsSat.d_eq (h : A.IsSat X U) : A.d X = R.deg U.obj := by
  rw [h.rational.d_eq, h.sat_eq]

@[simp] theorem d_top (A : R.Bundle) : A.d ⊤ = A.deg := by
  rw [A.rational_top.d_eq, sat_top, R.deg_top]; rfl

theorem d_eq_bot : A.d X = ⊥ ↔ ¬ A.Rational X := by
  constructor
  · intro k h
    rw [h.d_eq] at k
    exact (EReal.bot_lt_coe _).ne' k
  · exact fun h => bot_unique (A.d_le fun U k => False.elim (h ⟨U, k⟩))

theorem d_ne_bot : A.d X ≠ ⊥ ↔ A.Rational X := by rw [Ne, d_eq_bot, not_not]

@[simp] theorem d_ne_top (A : R.Bundle) (X : A.Cut) : A.d X ≠ ⊤ := by
  by_cases h : A.Rational X
  · rw [h.d_eq]
    exact (EReal.coe_lt_top _).ne
  · rw [d_eq_bot.mpr h]
    exact bot_ne_top

theorem eq_sat_of_d_le (hu : A.fiber U = X) (hd : A.d X ≤ R.deg U.obj) : U = A.sat X := by
  have h : A.Rational X := ⟨U, hu⟩
  rw [h.d_eq, EReal.coe_le_coe_iff] at hd
  apply R.eq_of_le_of_deg (h.le_sat_iff.mpr hu.le) _ hd
  rw [← A.rank_fiber, ← A.rank_fiber, h.fiber_sat, hu]

theorem d_fiber_eq_iff : A.d (A.fiber U) = R.deg U.obj ↔ IsBundle U.quot :=
  ⟨fun hd => by
    rw [eq_sat_of_d_le rfl hd.le]
    exact (rational_fiber ..).isSat.2,
    fun h => IsSat.d_eq ⟨rfl, h⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
