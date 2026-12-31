module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Saturation and degree after changing lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} {A : R.Bundle} {X : A.Cut} {L : Form A.gen}

theorem rational_rep_iff (h : L ≤ A.form) :
    L.rep.Rational X ↔ A.Rational X := by
  constructor
  · intro k
    simpa only [map_fromForm, Mor.aid_push] using k.push A (A.fromForm h)
  · intro k
    simpa only [map_fromForm, Mor.aid_pull] using k.pull L.rep (A.fromForm h)

theorem Rational.sat_rep (hx : A.Rational X) (h : L ≤ A.form) :
    L.rep.sat X = (A.fromForm h).pull (A.sat X) := by
  simpa only [map_fromForm, Mor.aid_pull] using hx.sat_pull L.rep (A.fromForm h)

theorem Rational.d_form_le_eq (hx : A.Rational X) (h : L ≤ A.form) :
    L.d X = R.deg (A.sat X ⊓ A.shadow L).obj := by
  rw [Form.d, ((rational_rep_iff h).mpr hx).d_eq, ← A.range_fromForm h, ← Mor.push_pull,
    R.deg_push_of_monic (A.fromForm_monic h), hx.sat_rep h]

theorem rational_shift_iff (v : R.Place) (a : ℝ) :
    (A.shift v a).Rational X ↔ A.Rational X := by
  let M := A.form.shift v (min a 0)
  have h : M ≤ A.form := by
    simpa using Form.shift_mono v (le_refl A.form) (min_le_right a 0)
  have k : M ≤ (A.shift v a).form := by
    rw [← shift_form]
    exact Form.shift_mono v le_rfl (min_le_left ..)
  exact (rational_rep_iff k).symm.trans (rational_rep_iff h)

theorem Rational.shift (hx : A.Rational X) (v : R.Place) (a : ℝ) :
    (A.shift v a).Rational X :=
  (rational_shift_iff ..).mpr hx

theorem Rational.sat_shift (hx : A.Rational X) (v : R.Place) (a : ℝ) :
    (A.shift v a).sat X = (v.shift a).sub (A.sat X) := by
  have h := sat_ker (A.shift v a) (hx.quotBundle.shift v a)
    ((v.shift a).map (A.sat X).proj)
  rw [v.map_shift_map, hx.quotBundle_map, Sb.ker_proj] at h
  rw [h, (v.shift_exact a).sub_eq_ker_proj]

theorem Rational.deg_sat_shift (hx : A.Rational X) (v : R.Place) (a : ℝ) :
    R.deg ((A.shift v a).sat X).obj =
      R.deg (A.sat X).obj + R.rank X.obj * (v.weight * a) := by
  rw [hx.sat_shift, AF.sub,
    R.deg_range_of_monic ((v.shift_exact _).map_monic (A.sat X).incl_monic),
    v.deg_shift, ← A.rank_fiber, hx.fiber_sat]

theorem d_shift (A : R.Bundle) (v : R.Place) (a : ℝ) (X : A.Cut) :
    (A.shift v a).d X = A.d X + ↑(R.rank X.obj * (v.weight * a)) := by
  by_cases hx : A.Rational X
  · rw [(hx.shift v a).d_eq, hx.d_eq, hx.deg_sat_shift, EReal.coe_add]
  · rw [d_eq_bot.mpr hx, d_eq_bot.mpr ((rational_shift_iff v a).not.mpr hx), EReal.bot_add]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
