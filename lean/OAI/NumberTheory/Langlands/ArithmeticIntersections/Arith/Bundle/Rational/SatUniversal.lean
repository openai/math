module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds

/-!
# Universal property of the subbundle and quotient bundle
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}
namespace Bundle.Rational

variable {X : R.Bundle} {u : X.Cut} (hu : X.Rational u)

theorem integral_subbundle_iff (Y : R.Bundle) (f : Mor Y.gen u.obj) :
    Y.Integral hu.subbundle f ↔ Y.Integral X (f ≫ₐ u.incl) := by
  constructor
  · intro h
    exact h.seq ⟨_, hu.subbundle_map⟩
  · rintro ⟨g, hg⟩
    have h : g.range ≤ X.sat u := by
      rw [hu.le_sat_iff, fiber_range Y X, hg]
      exact (f.range_seq_le _).trans_eq u.range_incl
    obtain ⟨i, rfl⟩ := (X.sat u).incl_monic.exists_lift g (by simpa using h)
    refine ⟨i, u.incl_monic.cancel.mp ?_⟩
    rwa [map_seq Y hu.subbundle X, hu.subbundle_map] at hg

theorem le_subbundle_iff (L : Form u.obj) :
    L ≤ hu.subbundle.form ↔ L.Integral X.form u.incl := by
  rw [← L.form_rep, Form.le_iff, integral_form, integral_form,
    hu.integral_subbundle_iff, Mor.aid_seq]

theorem integral_quotBundle_iff (Y : R.Bundle) (f : Mor u.quot Y.gen) :
    hu.quotBundle.Integral Y f ↔ X.Integral Y (u.proj ≫ₐ f) := by
  constructor
  · intro h
    have i : X.Integral hu.quotBundle u.proj := ⟨_, hu.quotBundle_map⟩
    exact i.seq h
  · intro h
    apply Bundle.integral_of_epic X _ _ _ (X.sat u).proj_epic
    rwa [hu.quotBundle_map]

theorem quotBundle_le_iff (L : Form u.quot) :
    hu.quotBundle.form ≤ L ↔ X.form.Integral L u.proj := by
  rw [← L.form_rep, Form.le_iff, integral_form, integral_form,
    hu.integral_quotBundle_iff]
  erw [Mor.seq_aid u.proj]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rational
