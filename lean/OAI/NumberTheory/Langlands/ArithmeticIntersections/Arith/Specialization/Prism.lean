module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatBT
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.Prism.Sheet.PrismSheet

/-!
# Arithmetic prisms

The strips of a specialization make a prism. In the specialization
theorem one passes to local completion if necessary.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} [LengthComplete R.G]
  {v : R.Place} (s : Specialization v) [s.Good] (A : R.Bundle)

lemma strip_sheet :
    Prism.Sheet (0 : v.Lat A) (fun a b => s.strip a b A) where
  lower {a b} h u := by
    simpa only [min_eq_left h, Place.Lat.scalarLat_eq] using s.strip_lower a b A u
  upper _ _ := s.strip_upper _ _ A _
  mono _ := s.monotone_strip _ _ A
  rank h u := by
    rw [s.rank_strip, min_eq_left h, width, max_eq_left (sub_nonneg.mpr h),
      rk_shift, Place.Lat.rank_zero, zero_add, Place.Lat.mass]
    rfl
  clip_sup h k u := s.strip_sup_scalar h k A u
  clip_inf h k u := s.strip_inf_scalar h k A u
  mass := by rw [Sb.rk_top]; rfl

/-- The prism of a specialization on a bundle (total units). -/
def prism : Prism A.Cut (0 : v.Lat A) := (s.strip_sheet A).prism

lemma strip_prism {a b : ℝ} (h : a ≤ b) (u : A.Cut) :
    (s.prism A).strip a b u = s.strip a b A u :=
  (s.strip_sheet A).strip_prism h u

lemma rect_prism (w : PosReal) (u : A.Cut) :
    ((s.prism A).rect w u).val.val = s.strip 0 w A u := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
