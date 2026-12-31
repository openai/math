module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Component
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval

/-!
# Total length

Compatibility with ordinary pole.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q : R.G}

@[simp] theorem degLength_pole (L : Form P) (M : Form Q) (f : Mor P Q) :
    R.degLength.pole L M f = L.pole M f := by
  rcases (le_top (a := L.pole M f)).eq_or_lt with e | h
  · rw [e]; exact R.degLength.pole_eq_top.mpr e
  obtain ⟨I, hi⟩ := Form.exists_domain h
  rw [hi.pole_eq, R.degLength.pole_rep_eq (Form.pole_lt_iff_rat.mp h),
    TorsionLength.debit, degLength_apply]
  rw [← L.form_rep, ← M.form_rep] at hi
  rw [← hi.shadow_eq]
  have e := R.deg_exact (L.rep.shadow I).short
  rw [L.rep.deg_shadow hi.le] at e
  change L.deg = _ at e
  rw [e, add_sub_cancel_left]

theorem degLength_delta {L M : Form P} (h : edist L M < ⊤) :
    R.degLength.delta L M = L.deg - M.deg := by
  obtain ⟨I, hi⟩ := Form.exists_domain (Form.edist_lt_top.mp h)
  rw [TorsionLength.delta, degLength_pole, degLength_pole, hi.pole_toReal,
    hi.flip.pole_toReal, sub_sub_sub_cancel_right]

@[simp] theorem degLength_deg {L : Form P} (X : L.Component) :
    R.degLength.deg X = X.deg - L.deg :=
  degLength_delta X.finite

/-- Ordinary pole subadditivity for sums follows from the alternate version. -/
theorem Form.pole_add (L : Form P) (M : Form Q) (f g : Mor P Q) :
    L.pole M (f + g) ≤ L.pole M f + L.pole M g := by
  simpa only [degLength_pole] using R.degLength.pole_add L M f g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
