module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FeesTotal

/-! Comparing torsion lengths. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} {P Q : R.G} (ℓ s t : TorsionLength R)

theorem pole_le (h : ∀ (X : R.C) [IsTorsion X], ℓ X ≤ s X)
    (L : Form P) (M : Form Q) (f : Mor P Q) :
    ℓ.pole L M f ≤ s.pole L M f := by
  rcases (le_top (a := L.pole M f)).eq_or_lt with z | z
  · rw [s.pole_eq_top.mpr z]; exact le_top
  · rw [Form.pole_lt_iff_rat] at z
    have := z.torsion_fee
    rw [ℓ.pole_rep_eq z, s.pole_rep_eq z]
    exact ENNReal.ofReal_le_ofReal (h _)

theorem pole_le_total (h : ∀ (X : R.C) [IsTorsion X], ℓ X ≤ R.deg X)
    (L : Form P) (M : Form Q) (f : Mor P Q) :
    ℓ.pole L M f ≤ L.pole M f := by
  simpa using ℓ.pole_le R.degLength h L M f

section

variable (h : ∀ (X : R.C) [IsTorsion X], ℓ X = s X + t X)
include h

theorem split_pole (L : Form P) (M : Form Q) (f : Mor P Q) :
    ℓ.pole L M f = s.pole L M f + t.pole L M f := by
  rcases (le_top (a := L.pole M f)).eq_or_lt with z | z
  · rw [ℓ.pole_eq_top.mpr z, s.pole_eq_top.mpr z, top_add]
  · rw [Form.pole_lt_iff_rat] at z
    have := z.torsion_fee
    rw [ℓ.pole_rep_eq z, s.pole_rep_eq z, t.pole_rep_eq z,
      ← ENNReal.ofReal_add (s.debit_nonneg z) (t.debit_nonneg z)]
    exact congrArg _ (h _)

theorem split_pole_toReal (L : Form P) (M : Form Q) (f : Mor P Q) :
    (ℓ.pole L M f).toReal = (s.pole L M f).toReal + (t.pole L M f).toReal := by
  rcases (le_top (a := L.pole M f)).eq_or_lt with z | z
  · rw [ℓ.pole_eq_top.mpr z, s.pole_eq_top.mpr z, t.pole_eq_top.mpr z]
    simp
  · rw [ℓ.split_pole s t h]
    exact ENNReal.toReal_add (s.pole_lt_top.mpr z).ne (t.pole_lt_top.mpr z).ne

theorem split_delta (L M : Form P) :
    ℓ.delta L M = s.delta L M + t.delta L M := by
  rw [delta, ℓ.split_pole_toReal s t h, ℓ.split_pole_toReal s t h, add_sub_add_comm]
  rfl

theorem split_deg {L : Form P} (X : L.Component) :
    ℓ.deg X = s.deg X + t.deg X :=
  ℓ.split_delta s t h ..

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
