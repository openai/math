module

public import OAI.NumberTheory.Langlands.Concave.Moreau
public import Mathlib.Topology.MetricSpace.Lipschitz
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Envelope support and Lipschitz continuity

The proximal gap and quadrilateral inequality also give a joint space-time support.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.Concave

variable {X : Type*} [PseudoMetricSpace X] [CAT0 X] [CompleteSpace X]
variable (f : Concave X) {s t : ℝ}

lemma lipschitz_prox (ht : 0 < t) : LipschitzWith 1 (f.prox t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using f.dist_prox ht x y

lemma M_support (hs : 0 < s) (ht : 0 < t) (x y : X) :
    f.M t y - f.M s x ≤
      (dist x (f.prox s x)^2 + dist x y^2 - dist y (f.prox s x)^2) / (2*s) +
      (t-s) * (dist x (f.prox s x) / s)^2 / 2 := by
  rw [f.M_eq ht]
  have h := f.gap hs x (f.prox_mem ht y)
  field_simp at h ⊢
  have q := CAT0.quadrilateral x (f.prox s x) y (f.prox t y)
  rw [dist_comm _ y] at q
  linear_combination s*t*h + s*t*q + sq_nonneg (s * dist y (f.prox t y) - t * dist x (f.prox s x))

lemma M_lower (hs : 0 < s) (ht : 0 < t) (x y : X) :
    dist x (f.prox s x)^2 / (2*s) - dist y (f.prox s x)^2 / (2*t)
      ≤ f.M t y - f.M s x := by
  rw [f.M_eq hs]
  linear_combination f.le_M ht y (f.prox_mem hs x)

lemma M_sub_le (hs : 0 < s) (ht : 0 < t) (x y : X) :
    f.M t y - f.M s x ≤
      dist x (f.prox s x) / s * dist x y + (t-s) * (dist x (f.prox s x) / s)^2 / 2 := by
  apply (f.M_support hs ht x y).trans
  gcongr
  field_simp
  have q := CAT0.quadrilateral x (f.prox s x) x y
  rw [dist_self, dist_comm _ x, dist_comm (f.prox s x)] at q
  linear_combination q

lemma M_space_le (ht : 0 < t) (x y : X) :
    f.M t y - f.M t x ≤ dist x (f.prox t x) / t * dist x y := by
  simpa using f.M_sub_le ht ht x y

lemma M_time_le (hs : 0 < s) (ht : 0 < t) (x : X) :
    f.M t x - f.M s x ≤ (t-s) * (dist x (f.prox s x) / s)^2 / 2 := by
  simpa using f.M_sub_le hs ht x x

lemma M_mono (hs : 0 < s) (hst : s ≤ t) (x : X) : f.M s x ≤ f.M t x :=
  sub_nonpos.mp <| (f.M_time_le (hs.trans_le hst) hs x).trans
    (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hst) (sq_nonneg _)) (by norm_num))

lemma firm (ht : 0 < t) (x y : X) :
    dist (f.prox t x) (f.prox t y)^2 +
      (dist x (f.prox t x) - dist y (f.prox t y))^2 ≤ dist x y^2 := by
  have h := f.gap' ht y (f.prox_mem ht x)
  rw [dist_comm (f.prox t y)] at h
  have q := CAT0.quadrilateral x (f.prox t x) y (f.prox t y)
  rw [dist_comm _ y] at q
  linear_combination h + f.gap' ht x (f.prox_mem ht y) + q

lemma displacement_le (ht : 0 < t) (x y : X) :
    dist x (f.prox t x) - dist y (f.prox t y) ≤ dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans (f.firm ht x y)) dist_nonneg

lemma lipschitzOn_M (ht : 0 < t) (o : X) {r : ℝ} (hr : 0 ≤ r) :
    LipschitzOnWith ⟨(dist o (f.prox t o) + r) / t, by positivity⟩
      (f.M t) (Metric.closedBall o r) := by
  have h (x y : X) (hx : x ∈ Metric.closedBall o r) :
      f.M t y - f.M t x ≤ (dist o (f.prox t o) + r) / t * dist x y := by
    apply (f.M_space_le ht x y).trans
    gcongr
    exact sub_le_iff_le_add'.mp ((f.displacement_le ht x o).trans hx)
  erw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨by rw [dist_comm x y]; exact h _ _ hy, h _ _ hx⟩

lemma locallyLipschitz_M (ht : 0 < t) : LocallyLipschitz (f.M t) :=
  fun x ↦ ⟨_, _, Metric.closedBall_mem_nhds x zero_lt_one, f.lipschitzOn_M ht x zero_le_one⟩

lemma continuous_M (ht : 0 < t) : Continuous (f.M t) :=
  (f.locallyLipschitz_M ht).continuous

lemma M_joint_concave (hs : 0 < s) (ht : 0 < t) (x y : X) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1-u) * f.M s x + u * f.M t y ≤ f.M ((1-u)*s + u*t) (interp x y u) := by
  let r := (1-u)*s + u*t
  have hu'' := sub_nonneg.mpr hu'
  have hr : 0 < r := by
    rcases hu.eq_or_lt with h|h
    · unfold r
      rw [← h]
      simpa
    · unfold r
      positivity
  let p := f.prox r (interp x y u)
  have h₁ := f.M_support hr hs (interp x y u) x
  have h₂ := f.M_support hr ht (interp x y u) y
  rw [dist_interp_left x y hu hu'] at h₁
  rw [dist_interp_right x y hu hu'] at h₂
  have q := div_le_div_of_nonneg_right (dist_interp_sq_le x y p hu hu')
    (show 0 ≤ 2*r by positivity)
  have hr' : r = (1-u)*s + u*t := rfl
  change _ ≤ f.M r _
  unfold p at q
  linear_combination (1-u) * h₁ + u * h₂ + q -
    hr' * (dist (interp x y u) (f.prox r (interp x y u)) / r)^2 / 2

lemma geoConcaveOn_M (ht : 0 < t) : GeoConcaveOn univ (f.M t) := by
  refine ⟨fun _ _ _ _ _ _ _ ↦ mem_univ _, ?_⟩
  intro x _ y _ u hu hu'
  simpa only [show (1-u)*t + u*t = t by ring] using f.M_joint_concave ht ht x y hu hu'

/-- The envelope as a bundled proper closed concave function. -/
noncomputable def envelope (ht : 0 < t) : Concave X where
  dom := univ
  val := f.M t
  nonempty := f.nonempty.mono (subset_univ _)
  concave := f.geoConcaveOn_M ht
  isClosed a := by
    simp only [mem_univ, true_and]
    exact isClosed_le continuous_const (f.continuous_M ht)

lemma slopeLe_envelope (ht : 0 < t) (x : X) :
    (f.envelope ht).SlopeLe x (dist x (f.prox t x) / t) :=
  ⟨mem_univ _, by positivity, fun _ _ ↦ f.M_space_le ht _ _⟩

end OAI.NumberTheory.Langlands.Concave
