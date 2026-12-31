module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Strips of a specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v)

open Place

variable (a b : ℝ) (A : R.Bundle)

/-- The lattice of a specialized cut over a window. -/
def strip (X : A.Cut) : v.Lat A :=
  v.grow a b A (s.sp a b A X)

@[simp] theorem part_strip (X : A.Cut) :
    (s.strip a b A X).part b = s.star a b A X :=
  v.part_grow ..

theorem strip_lower (X : A.Cut) : v.scalarLat A (min a b) ≤ s.strip a b A X :=
  v.grow_lower a b A _

theorem strip_upper (X : A.Cut) : s.strip a b A X ≤ v.scalarLat A b :=
  v.grow_upper a b A _

variable [h : s.Good]

theorem rank_strip (X : A.Cut) :
    Ranked.rk (s.strip a b A X) = A.rank * min a b + width a b * R.rank X.obj := by
  rw [strip, rank_grow, h.len_sp']

theorem integral_strip (B : R.Bundle) (f : Mor A.obj B.obj) {X : A.Cut} {Y : B.Cut}
    (hf : (A.map B f).push X ≤ Y) :
    (s.strip a b A X).form.Integral (s.strip a b B Y).form (A.map B f) :=
  (v.integral_grow_iff ..).mpr (h.push_sp_le' a b A B f hf)

theorem monotone_strip : Monotone (s.strip a b A) := by
  intro X Y h
  rw [← Lat.form_le_form, Form.le_iff, ← A.map_aid]
  apply integral_strip
  simpa

variable {a b A} {c : ℝ}

theorem strip_sup_scalar (hab : a ≤ b) (hbc : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    s.strip a c A X ⊔ v.scalarLat A b = s.strip b c A X := by
  rw [← Lat.part_inj (sup_le (s.strip_upper _ _ _ _) (Lat.scalar_mono hbc))
    (s.strip_upper _ _ _ _), Lat.part_sup (s.strip_upper _ _ _ _) (Lat.scalar_mono hbc),
    Lat.part_scalarLat hbc, part_strip, part_strip, h.star_sup_range' hab hbc]

theorem strip_inf_scalar (hab : a ≤ b) (hbc : b ≤ c) (A : R.Bundle) (X : A.Cut) :
    s.strip a c A X ⊓ v.scalarLat A b = s.strip a b A X := by
  have ha := s.strip_upper a c A X
  have hb := s.strip_upper a b A X
  have hc : v.scalarLat A b ≤ v.scalarLat A c := Lat.scalar_mono hbc
  rw [← Lat.part_inj (inf_le_left.trans ha) (hb.trans hc), Lat.part_inf ha hc,
    Lat.part_scalarLat hbc, ← Lat.trans_push_part hbc hb, part_strip, part_strip,
    ← h.pull_star' hab hbc, Mor.push_pull]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
