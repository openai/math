module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Cross
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# Gain from the mixed increment

We obtain the truncated-cone integral bound of the manuscript (`t:mirrorgain`).
To compare this with the integral over the full cone, we bypass the exact integral
evaluation: bound the relevant tail by the angular measure in a vertical strip.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor Flat.Cap MeasureTheory
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

variable {T : ℝ} {K₀ K₁ S : Finset Plane}

def cone := {P : Plane | 0 < P 0 ∧ P 0 < P 1}

def cut (T : ℝ) := cone ∩ {P | P 1 ≤ T * P 0}

def gain (P : Plane) := P 1 - P 0

lemma meas_cone : MeasurableSet cone := by
  rw [cone, Set.ofPred_and]
  exact MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
    (measurableSet_lt (by fun_prop) (by fun_prop))

lemma meas_cut (T : ℝ) : MeasurableSet (cut T) :=
  meas_cone.inter (measurableSet_le (by fun_prop) (by fun_prop))

lemma int_gain : Integrable gain angular :=
  Continuous.integrable_angular (by unfold gain; fun_prop)

/-- Support difference at `reflY P` from adding `axisSite T`. -/
def inc (T : ℝ) (K : Finset Plane) (P : Plane) :=
  support (insert (axisSite T) K) (reflY P) - support K (reflY P)

/-- The pointwise inequality. Here `s=P₀`, `r=P₁`, and `a` and `b` are the supports of
`K₀` and `K₁` at `reflY P`. On the retained arc (`0 < s < r ≤ T*s`), both
supports are at most zero; above the arc, the reflected reveal site already dominates
the added axis site, hence vanishing second increment. -/
lemma pointwise {s r a b : ℝ} (ha : 0 ≤ a)
    (hs : 0 < s → r ≤ T * s → b ≤ a)
    (hz : 0 < s → s < r → a ≤ 0) (hT : 1 ≤ T) :
    (if (0 < s ∧ s < r) ∧ r ≤ T * s then r - s else 0) ≤
      max ((T - 1) * s) b - b -
      (max ((T - 1) * s) (max (r - s) a) - max (r - s) a) := by
  rcases le_or_gt s 0 with hs' | hs'
  · have : (T - 1) * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hT) hs'
    grind
  grind

lemma integrand (h : MirrorData T K₀ K₁ S) (P : Plane) :
    (cut T).indicator gain P ≤ inc T K₁ P - inc T (insert reflected K₀) P := by
  have ne₀ : K₀.Nonempty := ⟨0, h.origin⟩
  have ne₁ := ne₀.mono h.subset
  have hax : ⟪axisSite T, reflY P⟫ = (T - 1) * P 0 := by
    simp [axisSite, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have href : ⟪reflected, reflY P⟫ = gain P := by
    simp [reflected, PiLp.inner_apply, Fin.sum_univ_two, gain]; ring
  rw [inc, inc, ins ne₁, ins (Finset.insert_nonempty ..), ins ne₀, hax, href]
  simp only [Set.indicator, cut, Set.mem_inter_iff, cone, Set.mem_ofPred_eq, gain]
  apply pointwise _ _ _ h.one_le
  · simpa using le_support h.origin (reflY P)
  · intro hs hr
    rw [support, dite_eq_left ne₁]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨y, hy, hxy⟩ := h.same_support (reflY P) hs (by simpa [neg_mul]) x hx
    rw [real_inner_comm x, real_inner_comm y] at hxy
    exact hxy.trans (le_support hy _)
  · intro hs hr
    rw [support, dite_eq_left ne₀]
    apply Finset.sup'_le
    intro x hx
    rw [real_inner_comm]
    exact h.zero_cone (reflY P) hs (by simpa using hr.le) x hx

lemma increment (T : ℝ) {K : Finset Plane} (hne : K.Nonempty) :
    Flat.width (insert (axisSite T) K) - Flat.width K = (∫ P, inc T K P ∂angular) ∧
    Integrable (inc T K) angular := by
  have hw {A : Finset Plane} (h : A.Nonempty) :
      Flat.width A = ∫ P, support A (reflY P) ∂angular := by
    rw [width_eq_angular h,
      (measurePreserving_angular reflY).integral_comp
        reflY.toHomeomorph.measurableEmbedding (support A)]
    simp [support, h]
  have hi {A : Finset Plane} (h : A.Nonempty) :
      Integrable (fun P => support A (reflY P)) angular := by
    apply Continuous.integrable_angular
    simp only [support, dite_eq_left h]
    exact Continuous.finset_sup'_apply _ fun _ _ => by fun_prop
  rw [hw (Finset.insert_nonempty ..), hw hne]
  exact ⟨(integral_sub (hi (Finset.insert_nonempty ..)) (hi hne)).symm,
    (hi (Finset.insert_nonempty ..)).sub (hi hne)⟩

/-- The truncated integral is bounded by the mixed increment. -/
public theorem truncated_le_mixed (h : MirrorData T K₀ K₁ S) :
    (∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular)
      ≤ mixed T K₀ K₁ := by
  change (∫ P in cut T, gain P ∂angular) ≤ _
  obtain ⟨w, i⟩ := increment T ⟨0, h.subset h.origin⟩
  obtain ⟨w', i'⟩ := increment T (Finset.insert_nonempty reflected K₀)
  rw [mixed, w, w', ← integral_sub i i', ← integral_indicator (meas_cut T)]
  exact integral_mono (int_gain.indicator (meas_cut _)) (i.sub i') (integrand h)

/-- Compare the full and truncated integrals, via a vertical strip bound. -/
public theorem full_le_truncated (hT : 0 < T) :
    (∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 4 / T ≤
      ∫ P in {P : Plane | (0 < P 0 ∧ P 0 < P 1) ∧ P 1 ≤ T * P 0}, (P 1 - P 0) ∂angular := by
  let e : Plane := !₂[1, 0]
  let strip := {P | |⟪e, P⟫| ≤ 1 / T}
  have me : MeasurableSet strip :=
    measurableSet_le (by fun_prop) measurable_const
  have mw : MeasurableSet (cone \ cut T) :=
    meas_cone.diff (meas_cut T)
  have hi := int_gain

  change (∫ P in cone, gain P ∂angular) - 4 / T ≤ ∫ P in cut T, gain P ∂angular
  rw [sub_le_comm, ← setIntegral_sdiff (meas_cut _) hi.integrableOn Set.inter_subset_left]
  calc
    _ ≤ ∫ _ in strip, (1 : ℝ) ∂angular := by
      rw [← integral_indicator mw, ← integral_indicator me]
      apply integral_mono_ae (hi.indicator mw) ((integrable_const _).indicator me)
      filter_upwards [ae_norm_angular] with P hnorm
      by_cases hm : P ∈ cone \ cut T
      · have hs : 0 < P 0 := hm.1.1
        have hex : T * P 0 < P 1 := lt_of_not_ge fun h => hm.2 ⟨hm.1, h⟩
        have hy : P 1 ≤ 1 := (le_abs_self _).trans (by
          simpa [hnorm] using PiLp.norm_apply_le P 1)
        have hm' : P ∈ strip := by
          have xe : ⟪e, P⟫ = P 0 := by simp [e, PiLp.inner_apply, Fin.sum_univ_two]
          change |⟪e, P⟫| ≤ 1 / T
          rw [xe, abs_of_pos hs, le_div_iff₀' hT]
          exact hex.le.trans hy
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        exact (sub_le_self _ hs.le).trans hy
      · rw [Set.indicator_of_notMem hm]
        simp only [Set.indicator]
        split <;> norm_num
    _ ≤ 4 / T := by
      rw [setIntegral_const, smul_eq_mul, mul_one, div_eq_mul_one_div]
      exact angular_real_strip_le
        (by simp [e, EuclideanSpace.norm_eq, Fin.sum_univ_two]) (by positivity)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
