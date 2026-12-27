module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp

/-!
## Constructing the metric from shifted lattice data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open Set _root_.Filter Filter Topology MeasureTheory

variable {X : Type*} [Lattice X] [Shifted X] [FiniteArea X]
variable {x y z w : X} {r s t : ℝ}


lemma area_sort (x y z w : X) :
    area (x ⊓ y) (z ⊓ w) + area (x ⊔ y) (z ⊔ w) ≤ area x z + area y w := by
  unfold area
  rw [← mul_add, ← mul_add, ← integral_add (integrable_gap ..) (integrable_gap ..),
    ← integral_add (integrable_gap ..) (integrable_gap ..)]
  refine mul_le_mul_of_nonneg_left (integral_mono
    ((integrable_gap ..).add (integrable_gap ..))
    ((integrable_gap ..).add (integrable_gap ..)) (fun t => ?_)) (by norm_num)
  simp only [shift_inf,shift_sup]
  exact gap_sort ..

lemma gap_eq_zero_of_area (h : area x y = 0) : gap x y = 0 := by
  rw [← disp_sq_pos y x, integral_eq_zero_iff_of_nonneg (f := fun t : ℝ => t⁺ ^ 2)
    (fun _ => sq_nonneg _) (sq_pos_aux ..).1] at h
  rw [← disp_pos]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with t ht
  simpa using ht

lemma area_triangle (x y z : X) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    area x z / (a+b) ≤ area x y / a + area y z / b := by
  have hab := add_pos ha hb
  have e (x y : X) {a : ℝ} (ha : 0 < a) :
      area x y / a = 2 * ∫ t in Ioi (0:ℝ), gap x (shift (a*t) y) := by
    rw [integral_comp_mul_left_Ioi (fun t => gap x (shift t y)) 0 ha,mul_zero,area,smul_eq_mul]
    ring
  have i (x y : X) {a : ℝ} (ha : 0 < a) :
      IntegrableOn (fun t => gap x (shift (a*t) y)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t => gap x (shift t y)) 0 ha).mpr
      (by rw [mul_zero]; exact integrable_gap ..)
  rw [e _ _ hab,e _ _ ha,e _ _ hb,← mul_add,
    ← integral_add (i _ _ ha) (i _ _ hb)]
  refine mul_le_mul_of_nonneg_left (integral_mono (i _ _ hab)
    ((i _ _ ha).add (i _ _ hb)) (fun t => ?_)) (by norm_num)
  simp only [add_mul, ← shift_shift]
  rw [← gap_shift_shift (a*t) y]
  exact gap_triangle ..

lemma area_sum_shift (s : ℝ) (x y : X) :
    area (shift s x) y + area y (shift s x) =
      area x y + area y x + 2*s*(vol x - vol y) + s^2 * mass X := by
  rw [← disp_sq_area, ← disp_sq_area, disp_shift_left, integral_map (by fun_prop) (by fun_prop)]
  have hi := disp_integrable_sq x y
  have hj := (disp_integrable x y).const_mul (2*s)
  calc
    _ = ∫ t, t^2 - (2*s)*t + s^2 ∂disp x y :=
      integral_congr_ae (Eventually.of_forall fun t => by ring)
    _ = _ := by
      rw [integral_add (f := fun t => t^2 - (2*s)*t) (hi.sub hj) (integrable_const _),
        integral_sub hi hj, integral_const_mul, disp_mean, integral_const,disp_real_univ,
        smul_eq_mul]
      ring

/-- Distance defined by displacement area. -/
def areaDist (x y : X) := √(area x y + area y x)

omit [FiniteArea X] in
lemma areaDist_sq (x y : X) :
    areaDist x y ^ 2 = area x y + area y x :=
  Real.sq_sqrt (add_nonneg (area_nonneg ..) (area_nonneg ..))

omit [FiniteArea X] in
@[simp] lemma areaDist_self (x : X) : areaDist x x = 0 := by simp [areaDist]

variable (hv : StrictMono (vol : X → ℝ))
include hv

lemma le_of_area_zero (h : area x y = 0) : x ≤ y := by
  by_contra k
  exact (sub_pos.mpr (hv (lt_of_le_of_ne le_sup_right
    (Ne.symm (mt sup_eq_right.mp k))))).ne' (gap_eq_zero_of_area h)

lemma eq_of_areaDist_zero (h : areaDist x y = 0) : x = y := by
  have e := (areaDist_sq x y).symm
  rw [h] at e
  obtain ⟨l,r⟩ := (add_eq_zero_iff_of_nonneg (area_nonneg ..) (area_nonneg ..)).mp
    (e.trans (by norm_num))
  exact le_antisymm (le_of_area_zero hv l) (le_of_area_zero hv r)

lemma areaDist_triangle (x y z : X) : areaDist x z ≤ areaDist x y + areaDist y z := by
  rcases (show 0 ≤ areaDist x y from Real.sqrt_nonneg _).eq_or_lt with h|ha
  · simp [eq_of_areaDist_zero hv h.symm]
  rcases (show 0 ≤ areaDist y z from Real.sqrt_nonneg _).eq_or_lt with h|hb
  · simp [eq_of_areaDist_zero hv h.symm]
  have hz := area_triangle z y x hb ha
  rw [add_comm (areaDist y z), add_comm (_ / areaDist y z)] at hz
  have h := add_le_add (area_triangle x y z ha hb) hz
  rw [add_add_add_comm (area x y / _), ← add_div, ← add_div, ← add_div,
    ← areaDist_sq, ← areaDist_sq, ← areaDist_sq,
    sq (areaDist x y), sq (areaDist y z), mul_div_cancel_right₀ _ ha.ne',
    mul_div_cancel_right₀ _ hb.ne', div_le_iff₀ (add_pos ha hb), ← sq] at h
  exact le_of_sq_le_sq h (by positivity)

/-- Raw metric construction for shifted lattice with strictly monotone volume
and integrable forward gaps (`FiniteArea`). -/
@[instance_reducible] def areaMetric : MetricSpace X where
  dist := areaDist
  dist_self := areaDist_self
  dist_comm x y := by rw [areaDist,areaDist,add_comm]
  dist_triangle := areaDist_triangle hv
  eq_of_dist_eq_zero := eq_of_areaDist_zero hv

omit hv

lemma loose_of_area [MetricSpace X]
    (he : ∀ x y : X, dist x y ^ 2 = area x y + area y x) : Loose X where
  dist_sq_shift t x y := by rw [he,he]; exact area_sum_shift ..
  dist_sq_sort x y z w := by
    simp only [he]
    linarith only [area_sort x y z w, area_sort z w x y]

lemma tight_of_area [MetricSpace X]
    (he : ∀ x y : X, dist x y ^ 2 = area x y + area y x) : Tight X := by
  have := loose_of_area he
  exact ⟨fun x y => near_iff_area_sum.mpr (he x y).symm⟩

include hv

theorem areaLoose : letI := areaMetric hv; Loose X := by
  let := areaMetric hv
  exact loose_of_area areaDist_sq

theorem areaTight : letI := areaMetric hv; Tight X := by
  let := areaMetric hv
  exact tight_of_area areaDist_sq

omit hv

variable [MetricSpace X]

theorem loose_tight_iff_area :
    Loose X ∧ Tight X ↔ ∀ x y : X, dist x y ^ 2 = area x y + area y x := by
  constructor
  · rintro ⟨_,_⟩ x y
    exact (near x y).area_sum.symm
  exact fun h => ⟨loose_of_area h,tight_of_area h⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
