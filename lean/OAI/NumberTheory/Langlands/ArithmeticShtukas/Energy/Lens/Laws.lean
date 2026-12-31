module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Lens
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy.Stabilize
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Price.Deficit
import OAI.NumberTheory.Langlands.Price.LocalMismatch
import OAI.NumberTheory.Langlands.PriceCost

/-! On stabilization triangles, pay grade mismatch from mass deficit plus a strip fee. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open CategoryTheory Limits MeasureTheory

namespace Lens

variable (ω : Lens)

lemma low : 1 / 4 ≤ ω.a := by unfold a; linarith [ω.left]

lemma le : ω.a ≤ ω.b := add_le_add_left ω.lt.le _

lemma high : ω.b + 2 * ω.ε < 7 / 8 := by unfold b; linarith [ω.right, ω.small]

lemma narrow : |ω.b - ω.a| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr ω.le)]
  linarith [ω.low, ω.high, ω.pos]

variable {C : TriCat.{0}} {P : Price C} {v : C → ℝ}
  (h : P.Capped v 1) {A X Y B : C}
include h

theorem triangle (t : C.ext A X B) :
    ω.bad P v X ≤ ω.bad P v A + ω.bad P v B + 3 * ω.ε^2 * ω.strip P B := by
  let D := P.mass A + P.mass B - P.mass X
  have g : ‖P.bandHigh v ω.a ω.b A + P.bandHigh v ω.a ω.b B -
      P.bandHigh v ω.a ω.b X‖ ≤ 3 * ω.ε * ω.strip P B + ω.ε⁻¹ * D := by
    simp only [Price.bandHigh_eq]
    rw [← intervalIntegral.integral_add (h.int A) (h.int B),
      ← intervalIntegral.integral_sub ((h.int A).add (h.int B)) (h.int X),
      intervalIntegral.integral_of_le ω.le]
    refine norm_integral_le_integral_norm _ |>.trans ?_
    apply (P.integral_mismatch_local h.charge h.nn h.bound t ω.le ω.pos
      (by linarith [ω.small])).trans
    exact (one_mul _).le
  rw [Real.norm_eq_abs] at g
  have k := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans g) ω.pos.le
  rw [mul_add _ _ (_ * D), mul_inv_cancel_left₀ ω.pos.ne'] at k
  unfold bad
  unfold D at k
  linarith only [k]

private theorem lip (t : C.ext A X B) :
    |ω.bad P v A - ω.bad P v X| ≤ 2 * P.mass B := by
  have dm : |P.mass A - P.mass X| ≤ P.mass B := by
    obtain ⟨f, _, r⟩ := t
    rw [abs_sub_comm, ← P.cost_eq r]
    exact P.abs_mass_sub_le_cost f
  rw [bad, bad, add_sub_add_comm, ← mul_sub, two_mul]
  refine (abs_add_le ..).trans (add_le_add dm ?_)
  rw [abs_mul, abs_of_pos ω.pos, ← Real.norm_eq_abs]
  refine (mul_le_mul ω.small (h.bandHigh_dist _ _ t) (norm_nonneg _) (by norm_num)).trans ?_
  nlinarith [P.mass_nonneg B, ω.narrow]

theorem bad_iso (e : X ≅ Y) : ω.bad P v X = ω.bad P v Y := by
  rw [bad, bad, P.mass_iso e, P.bandHigh_iso h.charge _ _ e]

theorem iso {u : A ⟶ B} {z : X ⟶ Y}
    (s : A ≅ X) (t : B ≅ Y) (sq : u ≫ t.hom = s.hom ≫ z) :
    ω.E P v u = ω.E P v z := by
  have eq {f : A ⟶ B} {g : X ⟶ Y} (r : f ≫ t.hom = s.hom ≫ g) :
      ω.bad P v (C.coneObj f) = ω.bad P v (C.coneObj g) := by
    obtain ⟨i, w⟩ := C.coneObj_tri f
    have w' : C.tri g (t.inv ≫ i) := w.of_iso s t (.refl _) r
    exact ω.bad_iso h (w'.cone_iso (C.coneObj_tri _).choose_spec).choose
  exact congrArg₂ _ (eq sq) (eq (by simp))

private theorem sum (X Y : C) :
    ω.bad P v (X ⊞ Y) = ω.bad P v X + ω.bad P v Y := by
  have e : P.bandHigh v ω.a ω.b (X ⊞ Y) =
      P.bandHigh v ω.a ω.b X + P.bandHigh v ω.a ω.b Y := by
    have ep p : v (P.upper p (X ⊞ Y)) = v (P.upper p X) + v (P.upper p Y) :=
      (h.charge.iso (P.upper_biprod p X Y).some).trans (h.charge (C.biprod_tri ..).ext)
    simp only [Price.bandHigh_eq, ep]
    exact intervalIntegral.integral_add (h.int X) (h.int Y)
  unfold bad
  rw [P.mass_biprod, e, mul_add, add_add_add_comm]

private theorem eq (z : X ⟶ Y) :
    ω.E P v z = ω.bad P v (C.coneObj z) - (ω.bad P v Y + ω.bad P v (up X)) := by
  rw [E, ω.bad_iso h cone_zero.some, ω.sum h]

theorem shear {u : A ⟶ B} {z : X ⟶ B} (uz : Under u z) (zu : Under z u) :
    ω.E P v u = ω.E P v z := by
  have e := ω.bad_iso h (Energy.shear uz zu).some
  rw [ω.sum h, ω.sum h] at e
  rw [ω.eq h, ω.eq h]
  linarith only [e]

/-- To increase from u to z, pay energy only on the grade z ≫ p (the arrow followed
by any map killing u), plus a strip error on its cone. Uses an actual triangle
after stabilization; crucial even when adjoining large split summands. -/
theorem step {z : X ⟶ B} {u : A ⟶ B} (uz : Under u z)
    {p : B ⟶ Y} (hz : u ≫ p = 0) :
    ω.E P v z ≤ ω.E P v u + ω.E P v (z ≫ p) +
      3 * ω.ε^2 * ω.strip P (C.coneObj (z ≫ p)) := by
  have e := ω.triangle h (Energy.step uz hz)
  rw [ω.sum h, ω.sum h] at e
  simp only [ω.eq h]
  linarith only [e]

omit h in lemma width : ω.a ≤ ω.b + 2 * ω.ε := by linarith [ω.le, ω.pos]

theorem nonpos (z : X ⟶ Y) (g : P.Ge (-1 / 8) X) :
    ω.E P v z ≤ 0 := by
  have hi : P.High (ω.b + 2 * ω.ε) (up X) :=
    P.high_shift (shifted X) (g (show ω.b + 2 * ω.ε - 1 < _ by linarith [ω.high])) (by linarith)
  have k : ω.strip P (up X) = 0 := by
    rw [strip, P.mass_piece ω.width, P.mass_of_isZero (P.lower_zero hi),
      P.mass_of_isZero (P.lower_zero (P.high_mono hi ω.width)), sub_self]
  have t := ω.triangle h ((C.coneObj_ext z).rot (shifted X))
  rw [k, mul_zero, add_zero] at t
  rwa [ω.eq h, sub_nonpos]

theorem pre (e : X ⟶ X) (z : X ⟶ Y) :
    |ω.E P v z - ω.E P v (e ≫ z)| ≤ 2 * P.cost e := by
  rw [E, E, sub_sub_sub_cancel_right, abs_sub_comm]
  refine (ω.lip h ((C.coneObj_oct e z).rot (shifted _))).trans ?_
  rw [P.mass_susp (shifted _), Price.cost]

end Lens
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
