module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import Mathlib.Tactic.Linarith

/-!
# Reduction of a strip via a single shadow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem Bundle.shadow_shift (A : R.Bundle) {L : Form A.gen} (h : L ≤ A.form)
    (v : R.Place) (b : ℝ) :
    (A.shift v b).shadow (L.shift v b) = (v.shift b).sub (A.shadow L) := by
  have g := ((A.shift v b).shadow_reframe (L.rep.shift v b) (.refl _)
    ((v.shift b).map (A.fromForm h)) (by rw [v.map_shift_map, map_fromForm]; rfl)).2
  rw [Form.reframe_refl, ← shift_form, Form.form_rep] at g
  rw [← A.range_fromForm h, (v.shift_exact b).sub_range]
  exact g

namespace Place

variable (v : R.Place) (a b : ℝ)

theorem proj_push_shift_sub {X : R.C} (U : Sb X) :
    (v.proj a b X).push ((v.shift b).sub U) = (v.reduce a b).sub U := by
  rw [AF.sub, AF.sub, ← Mor.range_seq, proj_nat, (v.proj_epic _ _ _).range_seq]

theorem reduce_shadow {A : R.Bundle} {x : v.Lat A} (hx : x ≤ 0) :
    (v.reduce a b).sub (A.shadow x.form) = (v.proj a b A.obj).push ((x.move b).part b) := by
  rw [← proj_push_shift_sub, ← A.shadow_shift (show x.form ≤ _ from hx)]
  rfl

theorem grow_of_ge (h : b ≤ a) (A : R.Bundle) (U : Sb (v.reduce a b A.obj)) :
    v.grow a b A U = v.scalarLat A b :=
  (v.grow_upper a b A U).antisymm
    (by simpa only [min_eq_right h] using v.grow_lower a b A U)

end Place

namespace Specialization

open Place

variable {v : R.Place} (s : Specialization v)

theorem strip_nonpos (d : ℝ) (A : R.Bundle) (X : A.Cut) :
    s.strip (-d) 0 A X ≤ 0 := by
  simpa only [scalarLat_zero] using s.strip_upper (-d) 0 A X

variable [s.Good]

theorem reduce_shadow_strip {a b d : ℝ} (h : width a b ≤ d) (A : R.Bundle) (X : A.Cut) :
    (v.reduce a b).sub (A.shadow (s.strip (-d) 0 A X).form) = s.sp a b A X := by
  apply v.grow_injective a b A
  rcases le_total b a with k | k
  · rw [grow_of_ge _ _ _ k, grow_of_ge _ _ _ k]
  have hl : -d + b ≤ a := by
    have : b - a ≤ d := (le_max_left _ _).trans h
    linarith
  rw [reduce_shadow _ _ _ (s.strip_nonpos d A X), move_strip, zero_add,
    grow_push_part _ _ _ _ _ (s.strip_upper (-d + b) b A X),
    min_eq_left k, s.strip_sup_scalar hl k]
  rfl

theorem reduce_shadow_left {a b d : ℝ} (h : width a b ≤ d)
    (A B : R.Bundle) (X : A.Cut) :
    (v.reduce a b).sub ((A.shadow (s.strip (-d) 0 A X).form).tensor (⊤ : Sb B.obj)) =
      s.sp a b (A.tensor B) (X.tensor ⊤) := by
  have hs := s.strip_tensor_scalar (-d) 0 0 A B X
  rw [add_zero, add_zero, scalarLat_zero] at hs
  rw [← s.reduce_shadow_strip h, ← hs, Lat.form_tensor, Lat.form_zero,
    Bundle.shadow_tensor A B (s.strip_nonpos d A X) le_rfl, Bundle.shadow_self]

theorem reduce_shadow_right {a b d : ℝ} (h : width a b ≤ d)
    (A B : R.Bundle) (Y : B.Cut) :
    (v.reduce a b).sub ((⊤ : Sb A.obj).tensor (B.shadow (s.strip (-d) 0 B Y).form)) =
      s.sp a b (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  have hs := s.scalar_tensor_strip (-d) 0 0 A B Y
  rw [add_zero, add_zero, scalarLat_zero] at hs
  rw [← s.reduce_shadow_strip h, ← hs, Lat.form_tensor, Lat.form_zero,
    Bundle.shadow_tensor A B le_rfl (s.strip_nonpos d B Y), Bundle.shadow_self]

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
