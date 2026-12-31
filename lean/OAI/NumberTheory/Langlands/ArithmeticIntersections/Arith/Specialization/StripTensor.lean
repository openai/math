module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatOperations
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.Sb.SbTensorLength
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Strips preserve tensor products in equal widths (up to clipping)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]

open Place

@[simp] theorem strip_top (a b : ℝ) (A : R.Bundle) :
    s.strip a b A ⊤ = v.scalarLat A b := by simp [strip]

@[simp] theorem strip_bot (a b : ℝ) (A : R.Bundle) :
    s.strip a b A ⊥ = v.scalarLat A (min a b) := by simp [strip]

theorem strip_tensor_strip (b d h : ℝ) (A B : R.Bundle) (X : A.Cut) (Y : B.Cut) :
    (s.strip (b - h) b A X).tensor (s.strip (d - h) d B Y) ≤
      s.strip (b + d - h) (b + d) (A.tensor B) (X.tensor Y) := by
  have hx := s.strip_upper (b - h) b A X
  have hy := s.strip_upper (d - h) d B Y
  have hz := Lat.tensor_upper hx hy
  rcases le_total 0 h with hh | hh
  · obtain ⟨i, hi⟩ := Lat.shift_tensor_integral v b d A B
    rw [← Lat.part_le_part hz (s.strip_upper _ _ _ _), Lat.part_tensor hx hy i hi,
      part_strip, part_strip, part_strip]
    exact s.star_tensor b d hh A B X Y i hi
  · apply hz.trans
    simpa only [min_eq_right (show b + d ≤ b + d - h by simpa)] using
      s.strip_lower (b + d - h) (b + d) (A.tensor B) (X.tensor Y)

theorem strip_tensor_scalar (a b c : ℝ) (A B : R.Bundle) (X : A.Cut) :
    (s.strip a b A X).tensor (v.scalarLat B c) =
      s.strip (a + c) (b + c) (A.tensor B) (X.tensor ⊤) := by
  have le := s.strip_tensor_strip b c (b - a) A B X ⊤
  rw [show b - (b - a) = a by abel, show b + c - (b - a) = a + c by abel,
    strip_top] at le
  apply eq_of_le_of_rk_ge le
  apply le_of_eq
  rw [Lat.rank_tensor, rank_strip, rank_strip, Lat.rank_eq, form_scalarLat,
    Form.deg_shift, Bundle.deg_form]
  have ht : R.rank (X.tensor (⊤ : B.Cut)).obj = R.rank X.obj * B.rank :=
    (X.len_sb_tensor _).trans (by rw [Length.sb_top]; rfl)
  rw [ht, min_add_add_right, width, width, add_sub_add_right_eq_sub]
  have ht' : (A.tensor B).rank = A.rank * B.rank := R.rank_tensor ..
  rw [ht', ← show B.rank = R.rank B.gen by rfl]
  have := v.weight_pos
  field_simp
  ring

theorem integral_strip_generic (a b : ℝ) (A B : R.Bundle) {X : A.Cut} {Y : B.Cut}
    {f : Mor A.gen B.gen} (h : A.Integral B f) (hf : f.push X ≤ Y) :
    (s.strip a b A X).form.Integral (s.strip a b B Y).form f := by
  obtain ⟨g, rfl⟩ := h
  exact s.integral_strip a b A B g hf

theorem reframe_strip (a b : ℝ) (A B : R.Bundle) (e : IsoA A.gen B.gen)
    (he : A.form.reframe e = B.form) (X : A.Cut) :
    (s.strip a b A X).form.reframe e = (s.strip a b B (e.hom.push X)).form := by
  rw [Form.reframe_eq_iff, Bundle.integral_form, Bundle.integral_form] at he
  rw [Form.reframe_eq_iff]
  exact ⟨s.integral_strip_generic a b A B he.1 le_rfl,
    s.integral_strip_generic a b B A he.2
      (by rw [← Mor.seq_push, e.hom_inv, Mor.aid_push])⟩

theorem scalar_tensor_strip (a b c : ℝ) (A B : R.Bundle) (Y : B.Cut) :
    (v.scalarLat A c).tensor (s.strip a b B Y) =
      s.strip (a + c) (b + c) (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  apply Lat.form_injective
  rw [Lat.form_tensor, ← Form.reframe_tBraid, ← Lat.form_tensor,
    s.strip_tensor_scalar]
  rw [s.reframe_strip _ _ (B.tensor A) (A.tensor B) (tBraid B.gen A.gen),
    Sb.braid_push_tensor]
  rw [← Bundle.tensor_form, ← Bundle.tensor_form, Form.reframe_tBraid]

theorem move_strip (a b c : ℝ) (A : R.Bundle) (X : A.Cut) :
    (s.strip a b A X).move c = s.strip (a + c) (b + c) A X := by
  apply Lat.form_injective
  rw [Lat.form_move]
  have g := s.reframe_strip (a + c) (b + c) (A.tensor R.unit) A (tRUnit A.gen)
    (by rw [← Bundle.tensor_form, Form.reframe_tRUnit]) (X.tensor ⊤)
  rw [← s.strip_tensor_scalar, Sb.runit_push_tensor] at g
  rw [← g, Lat.form_tensor, form_scalarLat, Form.tensor_shift,
    Form.shift_reframe, Form.reframe_tRUnit]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
