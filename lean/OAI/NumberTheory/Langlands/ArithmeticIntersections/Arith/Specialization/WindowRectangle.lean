module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatStructure
import Mathlib.Tactic.Linarith

/-!
# Specialization of rectangles

A strip tensor an arbitrary lattice at the same width consists of two layers:
the lower is the union of columns and the upper is the intersection of columns.
This is purely modular-lattice algebra, using that the strip can be extended
further downwards. Applying it when both are strips yields the rectangle rule,
then the cross rule.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]

open Place

theorem shift_strip (a b c : ℝ) (A : R.Bundle) (X : A.Cut) :
    BT.shift (s.strip a b A X) c = s.strip (a + c) (b + c) A X :=
  s.move_strip ..

theorem strip_tensor_zero (a b : ℝ) (A B : R.Bundle) (X : A.Cut) :
    (s.strip a b A X).tensor (0 : v.Lat B) =
      s.strip a b (A.tensor B) (X.tensor ⊤) := by
  simpa only [add_zero, scalarLat_zero] using s.strip_tensor_scalar a b 0 A B X

theorem zero_tensor_strip (a b : ℝ) (A B : R.Bundle) (Y : B.Cut) :
    (0 : v.Lat A).tensor (s.strip a b B Y) =
      s.strip a b (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  simpa only [add_zero, scalarLat_zero] using s.scalar_tensor_strip a b 0 A B Y

omit [s.Good] in
theorem strip_nonneg {h : ℝ} (hh : 0 ≤ h) (A : R.Bundle) (X : A.Cut) :
    0 ≤ s.strip 0 h A X := by
  simpa only [min_eq_left hh, scalarLat_zero] using s.strip_lower 0 h A X

section
variable {h : ℝ} (hh : 0 ≤ h) (A : R.Bundle) {B : R.Bundle} (X : A.Cut) {y : v.Lat B}
  (yl : 0 ≤ y) (yu : y ≤ v.scalarLat B h)

include hh yl yu

theorem inf_tensor_strip :
    (s.strip 0 h A X).tensor y ⊓ v.scalarLat (A.tensor B) h =
      (s.strip 0 h A X).tensor (0 : v.Lat B) ⊔ (0 : v.Lat A).tensor y := by
  have by' := Lat.tensor_upper (le_refl (v.scalarLat A 0)) yu
  rw [zero_add, scalarLat_zero] at by'
  apply le_antisymm
  · have ex : s.strip 0 h A X = 0 ⊔ s.strip (-h) h A X := by
      rw [← v.scalarLat_zero, sup_comm, s.strip_sup_scalar (neg_nonpos.mpr hh) hh]
    conv_lhs => rw [ex, Lat.sup_tensor, sup_inf_assoc_of_le _ by']
    refine sup_le le_sup_right (le_sup_of_le_left ?_)
    apply le_trans (inf_le_inf_right _ (Lat.tensor_mono le_rfl yu))
    rw [s.strip_tensor_scalar, neg_add_cancel, s.strip_inf_scalar hh (by linarith),
      s.strip_tensor_zero]
  · exact sup_le (le_inf (Lat.tensor_mono le_rfl yl)
      (by rw [s.strip_tensor_zero]; exact s.strip_upper 0 h _ _))
      (le_inf (Lat.tensor_mono (s.strip_nonneg hh A X) le_rfl) by')

theorem sup_tensor_strip :
    (s.strip 0 h A X).tensor y ⊔ v.scalarLat (A.tensor B) h =
      BT.shift ((s.strip 0 h A X).tensor (0 : v.Lat B) ⊓ (0 : v.Lat A).tensor y) h := by
  have xl := s.strip_nonneg hh A X
  have xu := s.strip_upper 0 h A X
  apply eq_of_le_of_rk_ge
  · apply sup_le
    · rw [shift_inf, ← Lat.tensor_shift, ← Lat.shift_tensor]
      exact le_inf (Lat.tensor_mono le_rfl yu) (Lat.tensor_mono xu le_rfl)
    · apply shift_mono_left h
      rw [← Lat.zero_tensor_zero (U := A) (V := B)]
      exact le_inf (Lat.tensor_mono xl le_rfl) (Lat.tensor_mono le_rfl yl)
  · have he := rk_sup_add_rk_inf ((s.strip 0 h A X).tensor y) (v.scalarLat (A.tensor B) h)
    rw [s.inf_tensor_strip hh A X yl yu] at he
    have hm := rk_sup_add_rk_inf ((s.strip 0 h A X).tensor (0 : v.Lat B)) ((0 : v.Lat A).tensor y)
    simp only [Lat.rank_tensor, Lat.rank_zero, Lat.scalarLat_eq, rk_shift] at hm he ⊢
    linarith only [hm, he]

end

variable (a b : ℝ) (A B : R.Bundle) (X : A.Cut) (Y : B.Cut)

private theorem rect_bound {h : ℝ} (hh : 0 ≤ h) :
    s.strip 0 h (A.tensor B) (X.tensor ⊤) ⊓
      s.strip 0 h (A.tensor B) ((⊤ : A.Cut).tensor Y) ≤
      s.strip 0 h (A.tensor B) (X.tensor Y) := by
  have hp := s.sup_tensor_strip hh A X (s.strip_nonneg hh B Y) (s.strip_upper 0 h B Y)
  rw [s.strip_tensor_zero, s.zero_tensor_strip] at hp
  have hl := s.strip_lower h (h + h) (A.tensor B) (X.tensor Y)
  rw [min_eq_left (by linarith)] at hl
  have ht := s.strip_tensor_strip h h h A B X Y
  rw [sub_self, add_sub_cancel_right] at ht
  have he := shift_mono_left (-h) (hp ▸ sup_le ht hl : BT.shift _ h ≤ _)
  simpa [s.shift_strip] using he

omit [s.Good] in
theorem strip_of_ge (h : b ≤ a) :
    s.strip a b A X = v.scalarLat A b :=
  le_antisymm (s.strip_upper a b A X)
    (by simpa only [min_eq_right h] using s.strip_lower a b A X)

theorem strip_rect :
    s.strip a b (A.tensor B) (X.tensor Y) =
      s.strip a b (A.tensor B) (X.tensor ⊤) ⊓
      s.strip a b (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  apply le_antisymm
  · exact le_inf (s.monotone_strip a b _ (Sb.tensor_mono le_rfl le_top))
      (s.monotone_strip a b _ (Sb.tensor_mono le_top le_rfl))
  rcases le_total a b with h | h
  · have := shift_mono_left a (s.rect_bound A B X Y (sub_nonneg.mpr h))
    simpa only [shift_inf, shift_strip, zero_add, sub_add_cancel] using this
  · rw [s.strip_of_ge a b _ _ h, s.strip_of_ge a b _ _ h, s.strip_of_ge a b _ _ h]
    exact inf_le_left

theorem strip_sup_of_inf (X Y : A.Cut)
    (h : s.strip a b A (X ⊓ Y) = s.strip a b A X ⊓ s.strip a b A Y) :
    s.strip a b A (X ⊔ Y) = s.strip a b A X ⊔ s.strip a b A Y := by
  symm
  apply eq_of_le_of_rk_ge (sup_le (s.monotone_strip a b A le_sup_left)
    (s.monotone_strip a b A le_sup_right))
  have hp := rk_sup_add_rk_inf (s.strip a b A X) (s.strip a b A Y)
  rw [← h] at hp
  have hq : R.rank (X ⊔ Y).obj + R.rank (X ⊓ Y).obj = R.rank X.obj + R.rank Y.obj :=
    rk_sup_add_rk_inf X Y
  simp only [rank_strip] at hp ⊢
  linarith only [hp, congrArg (width a b * ·) hq]

theorem strip_cross :
    s.strip a b (A.tensor B) (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) =
      s.strip a b (A.tensor B) (X.tensor ⊤) ⊔
      s.strip a b (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  apply strip_sup_of_inf
  have e := X.tensor_eq_inf Y
  rw [← Sb.tensor_top, ← Sb.top_tensor] at e
  rw [← e, s.strip_rect]

theorem sp_rect :
    s.sp a b (A.tensor B) (X.tensor Y) =
      s.sp a b (A.tensor B) (X.tensor ⊤) ⊓
      s.sp a b (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  apply v.grow_injective a b (A.tensor B)
  rw [grow_inf]
  exact s.strip_rect ..

theorem sp_cross :
    s.sp a b (A.tensor B) (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) =
      s.sp a b (A.tensor B) (X.tensor ⊤) ⊔
      s.sp a b (A.tensor B) ((⊤ : A.Cut).tensor Y) := by
  apply v.grow_injective a b (A.tensor B)
  rw [grow_sup]
  exact s.strip_cross ..

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
