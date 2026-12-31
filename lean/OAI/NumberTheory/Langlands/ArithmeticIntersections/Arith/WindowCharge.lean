module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
import Mathlib.Tactic.Ring

/-!
# Degree after a lattice change at one place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Place

variable (v : R.Place) (a b : ℝ) {A : R.Bundle} {X : A.Cut}

theorem proj_push_sat (hx : A.Rational X) :
    (v.proj a b A.obj).push ((A.shift v b).sat X) = v.spRat a b A X := by
  rw [hx.sat_shift, spRat, AF.sub, AF.sub, ← Mor.range_seq, proj_nat,
    (v.proj_epic _ _ _).range_seq]

theorem deg_sat_inf_part (hx : A.Rational X) (U : Sb (v.reduce a b A.obj)) :
    R.deg ((A.shift v b).sat X ⊓ (v.grow a b A U).part b).obj =
      R.deg ((A.shift v b).sat X).obj +
      (R.deg (v.spRat a b A X ⊓ U).obj - R.deg (v.spRat a b A X).obj) := by
  rw [part_grow, ← v.proj_push_sat a b hx, ← Mor.push_inf_pull, R.deg_push, R.deg_push,
    inf_assoc, inf_eq_right.mpr ((v.proj a b A.obj).ker_le_pull U)]
  ring

theorem Lat.rational_form_iff {v : R.Place} (x : v.Lat A) :
    x.form.rep.Rational X ↔ A.Rational X := by
  obtain ⟨c, hc⟩ := x.exists_le_scalar
  exact (Bundle.rational_rep_iff (A := A.shift v c) (le_scalarLat_iff.mp hc)).trans (Bundle.rational_shift_iff v c)

/-- Degree change from growing a lattice. This works for all cuts (bot + finite = bot).
Only the values of S at rational cuts matter. -/
private theorem d_grow_aux (U S : Sb (v.reduce a b A.obj))
    (h : A.Rational X → S = v.spRat a b A X) :
    (v.grow a b A U).form.d X =
      A.d X + ↑(v.weight * (R.rank X.obj * min a b + v.len (S ⊓ U).obj)) := by
  by_cases hx : A.Rational X
  · rw [h hx, (hx.shift v b).d_form_le_eq
      (Lat.le_scalarLat_iff.mp (v.grow_upper a b A U)), hx.d_eq, ← EReal.coe_add]
    apply congrArg
    refine (v.deg_sat_inf_part a b hx U).trans ?_
    have hw : width a b = b - min a b := by
      rcases le_total a b with k | k
      · rw [min_eq_left k, width, max_eq_left (sub_nonneg.mpr k)]
      · rw [min_eq_right k, sub_self, width, max_eq_right (sub_nonpos.mpr k)]
    rw [hx.deg_sat_shift, v.deg_spRat a b hx, hw, mul_add, len, mul_div_cancel₀ _ v.weight_pos.ne']
    ring
  · rw [Form.d, Bundle.d_eq_bot.mpr ((Lat.rational_form_iff _).not.mpr hx),
      Bundle.d_eq_bot.mpr hx, EReal.bot_add]

theorem d_grow_spRat (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) (X : A.Cut) :
    (v.grow a b A U).form.d X = A.d X +
      ↑(v.weight * (R.rank X.obj * min a b + v.len (v.spRat a b A X ⊓ U).obj)) :=
  d_grow_aux _ _ _ _ _ fun _ => rfl

end Place

namespace Specialization

open Place

variable {v : R.Place} (s : Specialization v) [s.Good]

theorem d_grow (a b : ℝ) (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) (X : A.Cut) :
    (v.grow a b A U).form.d X = A.d X +
      ↑(v.weight * (R.rank X.obj * min a b + v.len (s.sp a b A X ⊓ U).obj)) :=
  d_grow_aux _ _ _ _ _ (s.sp_eq_spRat a b)

theorem d_lat {a b : ℝ} (hab : a ≤ b) (A : R.Bundle) (X : A.Cut)
    (x : v.Lat A) (hl : v.scalarLat A a ≤ x) (hu : x ≤ v.scalarLat A b) :
    x.form.d X =
      A.d X + ↑(v.weight * (Ranked.rk (s.strip a b A X ⊓ x) - (A.rank - R.rank X.obj) * a)) := by
  obtain ⟨U, rfl⟩ : ∃ U, v.grow a b A U = x :=
    ⟨_, (v.grow_push_part a b A x hu).trans (by rw [min_eq_left hab, sup_eq_left.mpr hl])⟩
  rw [s.d_grow, strip, ← grow_inf, rank_grow, min_eq_left hab]
  congr 3
  ring

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
