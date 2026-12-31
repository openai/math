module

public import OAI.NumberTheory.Langlands.CAT0RadialCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination

/-! # A CAT0Cone is a Euclidean cone

Link metric and explicit conical representation, including the case
that the link is empty (we include an apex then too).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.CAT0Cone

open Real

@[ext]
structure Link (X : Type*) [MetricSpace X] [Zero X] where
  dir : X
  unit : dist dir 0 = 1

namespace Link

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]

def angle (x y : Link X) := Real.arccos (pairing x.dir y.dir)

lemma cos_angle (x y : Link X) :
    Real.cos (angle x y) = pairing x.dir y.dir := by
  have h := abs_pairing_le x.dir y.dir
  rw [x.unit, y.unit, mul_one, abs_le] at h
  exact Real.cos_arccos h.1 h.2

omit [CAT0Cone X] in
lemma angle_self (x : Link X) : angle x x = 0 := by
  rw [angle, pairing_self, x.unit, one_pow, Real.arccos_one]

lemma angle_sep (x y : Link X) (he : angle x y = 0) : x = y := by
  have h := dist_sq_eq x.dir y.dir
  rw [x.unit,y.unit,←cos_angle,he,Real.cos_zero] at h
  apply Link.ext
  rw [← dist_eq_zero]
  nlinarith only [h]

lemma angle_triangle (x y z : Link X) :
    angle x z ≤ angle x y + angle y z := by
  have nn (x y : Link X) : 0 ≤ angle x y := Real.arccos_nonneg _
  rcases (nn x y).eq_or_lt with h | a
  · rw [← h, zero_add, angle_sep _ _ h.symm]
  rcases (nn y z).eq_or_lt with h | b
  · rw [← h, add_zero, angle_sep _ _ h.symm]
  by_cases hab : π ≤ angle x y + angle y z
  · exact (Real.arccos_le_pi _).trans hab
  replace hab := lt_of_not_ge hab
  by_contra! h
  have hc := Real.strictAntiOn_cos
    ⟨add_nonneg a.le b.le, hab.le⟩
    ⟨nn x z, Real.arccos_le_pi _⟩ h
  have tri (u v w : X) :
      dist u w ^ 2 ≤ 2 * dist u v ^ 2 + 2 * dist v w ^ 2 := by
    nlinarith only [pow_le_pow_left₀ dist_nonneg (dist_triangle u v w) 2,
      sq_nonneg (dist u v - dist v w)]
  have sa := Real.sin_pos_of_pos_of_lt_pi a (by linarith)
  have sb := Real.sin_pos_of_pos_of_lt_pi b (by linarith)
  have sr := half_pos (Real.sin_pos_of_pos_of_lt_pi (add_pos a b) hab)
  have d := tri (dilate (Real.sin (angle y z)) x.dir)
    (dilate (Real.sin (angle x y + angle y z) / 2) y.dir)
    (dilate (Real.sin (angle x y)) z.dir)
  rw [dist_dilate_sq _ _ sb.le sa.le,dist_dilate_sq _ _ sb.le sr.le,
    dist_dilate_sq _ _ sr.le sa.le,x.unit,y.unit,z.unit,
    ← cos_angle,← cos_angle,← cos_angle,Real.sin_add] at d
  have neg := mul_neg_of_pos_of_neg (mul_pos (mul_pos zero_lt_two sa) sb) (sub_neg.mpr hc)
  apply neg.not_ge
  rw [Real.cos_add]
  linear_combination d - Real.sin (angle y z)^2 * Real.sin_sq_add_cos_sq (angle x y)
    - Real.sin (angle x y)^2 * Real.sin_sq_add_cos_sq (angle y z)

instance : MetricSpace (Link X) where
  dist := angle
  dist_self := angle_self
  dist_comm x y := by rw [angle,angle,pairing_comm]
  dist_triangle := angle_triangle
  eq_of_dist_eq_zero := angle_sep _ _

lemma dist_le_pi (x y : Link X) : dist x y ≤ π := Real.arccos_le_pi _

end Link

variable {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X]

/-- Parametrization outside apex. -/
def polar : Set.Ioi (0 : ℝ) × Link X → X :=
  fun p => dilate p.1.val p.2.dir

lemma polar_radius (p : Set.Ioi (0 : ℝ) × Link X) :
    dist (polar p) 0 = p.1.val := by
  unfold polar
  rw [dist_dilate_zero _ (le_of_lt p.1.2),p.2.unit,mul_one]

lemma polar_injective : Function.Injective (polar (X := X)) := by
  rintro ⟨r,x⟩ ⟨s,y⟩ h
  have eq := congrArg (dist · 0) h
  rw [polar_radius,polar_radius] at eq
  have : r = s := Subtype.ext eq
  subst s
  have rpos : 0 < r.val := r.2
  have hp := dist_dilate x.dir y.dir rpos.le
  change dilate _ _ = dilate _ _ at h
  rw [h, dist_self] at hp
  exact Prod.ext rfl (Link.ext (dist_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_left rpos.ne')))

lemma polar_covers {x : X} (h : x ≠ 0) : x ∈ Set.range polar := by
  have hx := dist_pos.mpr h
  have hi := inv_nonneg.mpr hx.le
  refine ⟨(⟨_,hx⟩, ⟨dilate (dist x 0)⁻¹ x,?_⟩), ?_⟩
  · rw [dist_dilate_zero _ hi, inv_mul_cancel₀ hx.ne']
  · change dilate _ (dilate _ _) = _
    rw [dilate_dilate _ hx.le hi,mul_inv_cancel₀ hx.ne',one_dilate]

lemma polar_dist (p q : Set.Ioi (0 : ℝ) × Link X) :
    dist (polar p) (polar q) ^ 2 =
    p.1.val ^ 2 + q.1.val ^ 2 - 2 * p.1.val * q.1.val * Real.cos (dist p.2 q.2) := by
  unfold polar
  rw [dist_dilate_sq _ _ (le_of_lt p.1.2) (le_of_lt q.1.2),
    ← Link.cos_angle, p.2.unit, q.2.unit, one_pow, mul_one, mul_one]
  rfl

end OAI.NumberTheory.Langlands.CAT0Cone

