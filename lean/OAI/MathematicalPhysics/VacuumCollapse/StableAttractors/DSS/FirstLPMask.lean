module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.FirstLPBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Properties of the kernel cutoff

Also packages the localized input `snippet`: useful for analyzing
`op` at a point.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS

set_option autoImplicit false

open Filter Topology
open scoped ContDiff

variable {d : ℕ}

lemma bump_one {t : ℝ} (h : t ≤ 1) : bump t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma bump_zero {t : ℝ} (h : 2 ≤ t) : bump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma bump_len (t : ℝ) : ContDiff ℝ ∞ (fun z : X d => bump (t * len z)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain rfl | h := eq_or_ne z 0
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    have hc : Continuous (fun z : X d => t * len z) := by fun_prop
    exact (hc.continuousAt.eventually (gt_mem_nhds (show t * len (0 : X d) < 1 by simp))).mono
      fun _ h => bump_one h.le
  · exact bump_smooth.contDiffAt.comp z (contDiffAt_const.mul (contDiffAt_len h))

lemma mask_smooth : ContDiff ℝ ∞ (mask (d := d)) := bump_len _

lemma mask_nonneg (z : X d) : 0 ≤ mask z := Real.smoothTransition.nonneg _

lemma mask_le_one (z : X d) : mask z ≤ 1 := Real.smoothTransition.le_one _

lemma mask_inner {z : X d} (h : len z ≤ 1/2000) : mask z = 1 :=
  bump_one (by linarith)

lemma mask_outer {z : X d} (h : 1/1000 ≤ len z) : mask z = 0 :=
  bump_zero (by linarith)

lemma mask_one : mask (d := d) =ᶠ[𝓝 0] fun _ => 1 :=
  (continuous_len.continuousAt.eventually
    (gt_mem_nhds (show len (0 : X d) < 1/2000 by norm_num))).mono fun _ hz =>
      mask_inner hz.le

lemma mask_len {z : X d} (hz : mask z ≠ 0) : len z ≤ 1/1000 :=
  (lt_of_not_ge fun h => hz (mask_outer h)).le

lemma mask_compact : HasCompactSupport (mask (d := d)) :=
  .of_support_subset_isCompact (isCompact_closedBall 0 _) fun z hz =>
    mem_closedBall_zero_iff.mpr ((norm_le_len z).trans (mask_len hz))

lemma mask_shift (x : X d) {z : X d} (hz : len z ≤ 1/1000) :
    len (x + len x • z - x) ≤ len x / 1000 := by
  rw [add_sub_cancel_left, len_smul, abs_of_nonneg (len_nonneg _), div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hz (len_nonneg _)

lemma mask_shift_ne {x : X d} (hx : x ≠ 0) {z : X d} (hz : len z ≤ 1/1000) :
    x + len x • z ≠ 0 := by
  intro e
  have := mask_shift x hz
  rw [e, zero_sub, len_neg] at this
  linarith [len_pos.mpr hx]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The masked local input to quantization at x. -/
def snippet (x : X d) (f : X d → E) (z : X d) : E :=
  mask z • f (x + len x • z)

lemma snippet_compact (x : X d) (f : X d → E) : HasCompactSupport (snippet x f) :=
  mask_compact.smul_right

lemma snippet_reg {k : ℕ∞} {f : X d → E} {x : X d} (hx : x ≠ 0)
    (hf : ∀ y, y ≠ 0 → CAt k f y) : ContDiff ℝ k (snippet x f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases le_or_gt (len z) (1/1000) with hz | hz
  · exact (mask_smooth.of_le (by simp)).contDiffAt.smul
      ((hf _ (mask_shift_ne hx hz)).comp (f := fun z => x + len x • z) _ (by fun_prop))
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [continuous_len.continuousAt.eventually (lt_mem_nhds hz)] with y hy
  rw [snippet, mask_outer hy.le, zero_smul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS
