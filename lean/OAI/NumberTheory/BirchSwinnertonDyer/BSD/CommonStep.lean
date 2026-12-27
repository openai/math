module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Smooth transition functions

`trStep a b` is smooth, nondecreasing, zero on `x ≤ a`, one on `b ≤ x`
(when `a < b`), and has derivative bounds uniform after rescaling. `trPlateau`
combines two such steps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Real Filter
open scoped Topology ContDiff

namespace BSD

/-- Smooth transition on the interval `[a,b]`, or zero if `b ≤ a`. -/
def trStep (a b : ℝ) : ℝ → ℝ :=
  if a < b then fun x => smoothTransition ((x - a) / (b - a)) else fun _ => 0

namespace trStep
variable {a b x y : ℝ}

lemma of_not_lt (hab : ¬ a < b) : trStep a b = fun _ => 0 := _root_.ite_eq_right hab
lemma of_lt (hab : a < b) :
    trStep a b = fun x => smoothTransition ((x - a) / (b - a)) :=
  _root_.ite_eq_left hab

variable (a b x)

lemma nonneg : 0 ≤ trStep a b x := by
  unfold trStep
  split
  · exact smoothTransition.nonneg _
  · exact le_rfl

lemma le_one : trStep a b x ≤ 1 := by
  unfold trStep
  split
  · exact smoothTransition.le_one _
  · exact zero_le_one

variable {a b x}

lemma eq_zero_iff (hab : a < b) : trStep a b x = 0 ↔ x ≤ a := by
  rw [of_lt hab, smoothTransition.zero_iff_nonpos, div_le_iff₀ (sub_pos.mpr hab),
    zero_mul, sub_nonpos]

lemma pos_iff (hab : a < b) : 0 < trStep a b x ↔ a < x := by
  rw [lt_iff_le_and_ne, and_iff_right (nonneg ..), ne_comm, Ne, eq_zero_iff hab, not_le]

lemma eq_one_iff (hab : a < b) : trStep a b x = 1 ↔ b ≤ x := by
  rw [of_lt hab, smoothTransition.eq_one_iff_one_le, le_div_iff₀ (sub_pos.mpr hab), one_mul,
    sub_le_sub_iff_right]

lemma lt_one_iff (hab : a < b) : trStep a b x < 1 ↔ x < b := by
  rw [lt_iff_le_and_ne, and_iff_right (le_one ..), Ne, eq_one_iff hab, not_le]

lemma zero (h : x ≤ a) : trStep a b x = 0 := by
  by_cases hab : a < b
  · exact (eq_zero_iff hab).mpr h
  · rw [of_not_lt hab]

lemma one (hab : a < b) (h : b ≤ x) : trStep a b x = 1 :=
  (eq_one_iff hab).mpr h

@[simp] lemma left (a b : ℝ) : trStep a b a = 0 := zero le_rfl
lemma right (hab : a < b) : trStep a b b = 1 := one hab le_rfl

lemma mono (a b : ℝ) : Monotone (trStep a b) := by
  by_cases h : a < b
  · rw [of_lt h]
    intro x y hxy
    exact smoothTransition.monotone <| div_le_div_of_nonneg_right
      (sub_le_sub_right hxy _) (sub_nonneg.mpr h.le)
  · rw [of_not_lt h]
    exact monotone_const


private lemma lt (hx : x < 1) (hy : 0 < y) (hxy : x < y) :
    smoothTransition x < smoothTransition y := by
  have h : expNegInvGlue x < expNegInvGlue y := by
    by_cases hx0 : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx0]
      exact expNegInvGlue.pos_of_pos hy
    rw [expNegInvGlue, expNegInvGlue, _root_.ite_eq_right hx0, _root_.ite_eq_right hy.not_ge, exp_lt_exp, neg_lt_neg_iff]
    exact (inv_lt_inv₀ hy (not_le.mp hx0)).mpr hxy
  rw [smoothTransition, smoothTransition,
      div_lt_div_iff₀ (smoothTransition.pos_denom _) (smoothTransition.pos_denom _),
      mul_add, mul_add, mul_comm (expNegInvGlue y) (expNegInvGlue x), add_lt_add_iff_left]
  apply lt_of_le_of_lt (b := expNegInvGlue x * expNegInvGlue (1 - x))
  · exact mul_le_mul_of_nonneg_left (expNegInvGlue.monotone (by linarith))
      (expNegInvGlue.nonneg _)
  · exact mul_lt_mul_of_pos_right h (expNegInvGlue.pos_of_pos (sub_pos.mpr hx))

lemma lt_of_lt (hab : a < b) (hx : x < b) (hy : a < y) (hxy : x < y) :
    trStep a b x < trStep a b y := by
  rw [of_lt hab]
  have hp := sub_pos.mpr hab
  exact lt ((div_lt_one hp).mpr (by linarith))
    (div_pos (sub_pos.mpr hy) hp) ((div_lt_div_iff_of_pos_right hp).mpr (by linarith))

lemma strictMonoOn (hab : a < b) : StrictMonoOn (trStep a b) (Icc a b) :=
  fun _ hx _ hy h => lt_of_lt hab (lt_of_lt_of_le h hy.2) (lt_of_le_of_lt hx.1 h) h


lemma shift (a b x z : ℝ) : trStep (a + z) (b + z) (x + z) = trStep a b x := by
  by_cases h : a < b
  · simp only [of_lt h, of_lt (add_lt_add_left h z), add_sub_add_right_eq_sub]
  · rw [of_not_lt h, of_not_lt (by simpa using h)]

lemma flip (hab : a < b) (x : ℝ) :
    trStep (-b) (-a) (-x) = 1 - trStep a b x := by
  have hw : 0 < b - a := by linarith
  have : (-x - -b) / (-a - -b) = 1 - (x - a) / (b - a) := by
    rw [show -a - -b = b - a by ring]
    field_simp
    ring
  simp only [of_lt (neg_lt_neg hab), of_lt hab, this]
  set y := (x - a) / (b - a)
  rw [smoothTransition, smoothTransition, sub_sub_cancel, add_comm (expNegInvGlue (1 - y))]
  have := smoothTransition.pos_denom y
  field_simp
  ring

variable (a b : ℝ)

@[fun_prop] lemma contDiff {n : ℕ∞} : ContDiff ℝ n (trStep a b) := by
  unfold trStep
  split
  · exact smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  · exact contDiff_const

@[fun_prop] lemma continuous : Continuous (trStep a b) :=
  (contDiff (n := 0) a b).continuous


lemma exists_bound (j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, |iteratedDeriv j smoothTransition x| ≤ C := by
  by_cases hj : j = 0
  · refine ⟨1, le_rfl, fun x => ?_⟩
    simpa [hj, abs_of_nonneg (smoothTransition.nonneg x)] using smoothTransition.le_one x
  have hc : Continuous (iteratedDeriv j smoothTransition) :=
    (show ContDiff ℝ j smoothTransition from smoothTransition.contDiff).continuous_iteratedDeriv j le_rfl
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hc.abs).bddAbove
  refine ⟨max 1 C, le_max_left .., fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hC (mem_image_of_mem _ hx)).trans (le_max_right ..)
  have : ∃ c, smoothTransition =ᶠ[𝓝 x] fun _ => c := by
    simp only [mem_Icc, not_and, not_le] at hx
    rcases le_or_gt 0 x with hx0|hx0
    · exact ⟨1, (lt_mem_nhds (hx hx0)).mono fun y hy => smoothTransition.one_of_one_le hy.le⟩
    · exact ⟨0, (gt_mem_nhds hx0).mono fun y hy => smoothTransition.zero_of_nonpos hy.le⟩
  obtain ⟨c, hc⟩ := this
  rw [hc.iteratedDeriv_eq, iteratedDeriv_const]
  simp [hj]

/-- A fixed derivative-bound constant at each order. -/
def bound (j : ℕ) : ℝ := (exists_bound j).choose

lemma one_le_bound (j : ℕ) : 1 ≤ bound j :=
  (exists_bound j).choose_spec.1


lemma bound_pos (j : ℕ) : 0 < bound j :=
  lt_of_lt_of_le zero_lt_one (one_le_bound j)

lemma deriv_le' (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (trStep a b) x| ≤ |(b-a)⁻¹| ^ j * bound j := by
  by_cases h : a < b
  · let c := (b-a)⁻¹
    have he : trStep a b = fun x => smoothTransition (c * (x-a)) := by
      ext
      simp only [of_lt h, c, div_eq_mul_inv, mul_comm]
    rw [he,
      iteratedDeriv_comp_sub_const j (fun y => smoothTransition (c * y)) a,
      iteratedDeriv_comp_const_mul (show ContDiff ℝ j _ from smoothTransition.contDiff)]
    simp only [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left ((exists_bound j).choose_spec.2 _) (by positivity)
  · have hb := bound_pos j
    simpa [of_not_lt h, iteratedDeriv_const] using
      show 0 ≤ |(b-a)⁻¹| ^ j * bound j by positivity

lemma deriv_le {a b : ℝ} (hab : a < b) (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (trStep a b) x| ≤ (b-a)⁻¹ ^ j * bound j := by
  simpa only [abs_of_pos (inv_pos_of_pos (sub_pos.mpr hab))] using deriv_le' a b j x

end trStep


/-- Plateau via two smooth transitions; zero if either is reversed. -/
def trPlateau (a b c d : ℝ) (x : ℝ) : ℝ :=
  trStep a b x * trStep (-d) (-c) (-x)

namespace trPlateau
variable (a b c d x : ℝ)

lemma nonneg : 0 ≤ trPlateau a b c d x :=
  mul_nonneg (trStep.nonneg ..) (trStep.nonneg ..)

lemma le_one : trPlateau a b c d x ≤ 1 :=
  (mul_le_of_le_one_right (trStep.nonneg ..) (trStep.le_one ..)).trans
    (trStep.le_one ..)

lemma flip : trPlateau (-d) (-c) (-b) (-a) (-x) = trPlateau a b c d x := by
  simp [trPlateau, mul_comm]

@[fun_prop] lemma contDiff {n : ℕ∞} : ContDiff ℝ n (trPlateau a b c d) :=
  (trStep.contDiff a b).mul ((trStep.contDiff _ _).comp contDiff_id.neg)

@[fun_prop] lemma continuous : Continuous (trPlateau a b c d) :=
  (contDiff (n := 0) ..).continuous

variable {a b c d x}

lemma mul (hcd : c < d) : trPlateau a b c d x = trStep a b x * (1 - trStep c d x) := by
  rw [trPlateau, trStep.flip hcd]

lemma zero (h : x ∉ Ioo a d) : trPlateau a b c d x = 0 := by
  simp only [mem_Ioo, not_and, not_lt] at h
  rcases lt_or_ge a x with hx|hx
  · rw [trPlateau, trStep.zero (neg_le_neg (h hx)), mul_zero]
  · rw [trPlateau, trStep.zero hx, zero_mul]

lemma support_subset :
    Function.support (trPlateau a b c d) ⊆ Ioo a d :=
  fun _ h => by_contra fun hn => h (zero hn)


lemma hasCompactSupport : HasCompactSupport (trPlateau a b c d) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_subset.trans Ioo_subset_Icc_self)

lemma pos_iff (hab : a < b) (hcd : c < d) :
    0 < trPlateau a b c d x ↔ x ∈ Ioo a d := by
  constructor
  · intro hx
    exact support_subset (Function.mem_support.mpr hx.ne')
  · rintro ⟨h, k⟩
    exact mul_pos ((trStep.pos_iff hab).mpr h)
      ((trStep.pos_iff (neg_lt_neg hcd)).mpr (neg_lt_neg k))

lemma one (hab : a < b) (hcd : c < d) (hx : x ∈ Icc b c) :
    trPlateau a b c d x = 1 := by
  rw [mul hcd, trStep.one hab hx.1, trStep.zero hx.2, sub_zero, mul_one]

lemma sub (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    trPlateau a b c d = trStep a b - trStep c d := by
  funext x
  rw [Pi.sub_apply, mul hcd]
  rcases le_total x c with hx|hx
  · rw [trStep.zero hx, sub_zero, sub_zero, mul_one]
  · rw [trStep.one hab (hbc.trans hx), one_mul]


lemma deriv_le (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (j : ℕ) (x : ℝ) :
    |iteratedDeriv j (trPlateau a b c d) x| ≤
      ((b-a)⁻¹ ^ j + (d-c)⁻¹ ^ j) * trStep.bound j := by
  rw [sub hab hbc hcd, iteratedDeriv_sub (trStep.contDiff ..).contDiffAt
    (trStep.contDiff ..).contDiffAt, add_mul]
  exact (abs_sub _ _).trans (add_le_add (trStep.deriv_le hab j x) (trStep.deriv_le hcd j x))

end trPlateau

end BSD

end OAI.NumberTheory.BirchSwinnertonDyer
