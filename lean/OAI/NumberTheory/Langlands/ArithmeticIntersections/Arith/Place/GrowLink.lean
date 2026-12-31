module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac
variable {R : Arith} (v : R.Place)

theorem grow_prefix_slide {a b c : ℝ} (hab : a ≤ b) (h : b ≤ c) {Y : R.Bundle}
    (z : Sb (v.reduce a b Y.obj)) :
    v.grow a c Y ((v.slide a b a c _).push z) = v.grow a b Y z := by
  have hlo := v.grow_lower a b Y z
  rw [min_eq_left hab] at hlo
  have hhi := v.grow_upper a b Y z
  have e : (v.slide a b a c _).push z =
      (v.proj a c Y.obj).push ((v.grow a b Y z).part c) := by
    rw [← Lat.trans_push_part h hhi, v.part_grow, ← Mor.seq_push,
      ← v.proj_slide le_rfl h, Mor.seq_push, (v.proj_epic _ _ _).push_pull]
  rw [e, v.grow_push_part _ _ _ _ (hhi.trans (Lat.scalar_mono h)),
    min_eq_left (hab.trans h), sup_eq_left.mpr hlo]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
