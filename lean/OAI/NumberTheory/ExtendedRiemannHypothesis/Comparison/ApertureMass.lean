module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.Aperture
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Width
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry.Axis

/-!
# Bounds on the aperture mass

Rather than computing the numerical value, we use positivity of angular
measure on the interior, which contains a point on the unit circle.
-/

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

public lemma measurableSet_aperture : MeasurableSet aperture := by
  unfold aperture
  simp only [Set.ofPred_and]
  refine (measurableSet_lt ?_ ?_).inter
    ((measurableSet_le ?_ ?_).inter (measurableSet_le ?_ ?_)) <;> fun_prop

public lemma apertureMass_pos : 0 < apertureMass := by
  have hc : Integrable (fun P : Plane => P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  unfold apertureMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hc.integrableOn]
  · let s := {P : Plane | 0 < P 0 ∧ 2 * P 0 < P 1 ∧ P 1 < 3 * P 0}
    have ho : IsOpen s := by
      simp only [s, Set.ofPred_and]
      refine (isOpen_lt ?_ ?_).inter ((isOpen_lt ?_ ?_).inter (isOpen_lt ?_ ?_)) <;> fun_prop
    let P : Plane := !₂[5 / 13, 12 / 13]
    have hP : P ∈ s := by norm_num [P, s]
    have hn : ‖P‖ = 1 := by
      have : ‖P‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        norm_num [P]
      nlinarith [norm_nonneg P]
    refine (angular_pos ho hP hn).trans_le (measure_mono ?_)
    exact fun _ h => ⟨h.1.ne', h.1, h.2.1.le, h.2.2.le⟩
  · filter_upwards [ae_restrict_mem measurableSet_aperture] with P hP
    exact hP.1.le

/-- A convenient lower bound from restricting to the aperture. -/
public lemma mul_apertureMass_le (c : ℝ) {f : Plane → ℝ} (hf : Integrable f angular)
    (hn : ∀ P, 0 ≤ f P) (h : ∀ P ∈ aperture, c * P 0 ≤ f P) :
    c * apertureMass ≤ ∫ P, f P ∂angular := by
  have hc : Integrable (fun P : Plane => c * P 0) angular :=
    Continuous.integrable_angular (by fun_prop)
  rw [apertureMass, ← integral_const_mul]
  exact (setIntegral_mono_on hc.integrableOn hf.integrableOn measurableSet_aperture h).trans
    (setIntegral_le_integral hf (.of_forall hn))

private lemma horizontal_mass : ∫ x : Plane, max (x 0) 0 ∂angular = 1 := by
  simpa only [axis_inner, norm_axis] using integral_posPart_inner_angular axis

public lemma ApertureProfile.integral_le_one {F : Plane → ℝ}
    (h : ApertureProfile F) (hF : Integrable F angular) :
    ∫ P, F P ∂angular ≤ 1 := by
  rw [← horizontal_mass]
  exact integral_mono hF (Continuous.integrable_angular (by fun_prop)) h.le

public lemma apertureMass_le_one : apertureMass ≤ 1 := by
  calc
    apertureMass = 1 * apertureMass := (one_mul _).symm
    _ ≤ ∫ x : Plane, max (x 0) 0 ∂angular := by
      apply mul_apertureMass_le
      · exact Continuous.integrable_angular (by fun_prop)
      · exact fun _ => le_max_right ..
      · simp
    _ = 1 := horizontal_mass

end OAI.NumberTheory.ExtendedRiemannHypothesis
