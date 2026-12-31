module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Request
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Receiver
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Angular
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Angular interpretation of slope moments

Companion result for measurements:N:pf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace
open Real (sqrt exp log)

open Real (arctan sin cos)

set_option autoImplicit false

namespace Thin

/-- Unit direction parametrized by angle from selected vertical pole. -/
def bearing (s : Pole) (θ : ℝ) : Plane := ⟨sin θ, s.sign * cos θ⟩


lemma bearing_arctan (s : Pole) (x : ℝ) :
    bearing s (arctan x) = (1/sqrt (1+x^2)) • s.slice x := by
  apply Complex.ext <;> simp [bearing,Real.sin_arctan,Real.cos_arctan] <;> ring

/-- Ω(f₊) in angular coordinates, as a nonnegative integral. -/
theorem bearing_integral (s : Pole) {S : Set ℝ} (h : MeasurableSet S) (v : Plane) :
    Clears (∫⁻ θ in arctan '' S, ENNReal.ofReal (⟪v,bearing s θ⟫ / 2))
      (omega s S v) := by
  suffices (∫⁻ θ in arctan '' S, ENNReal.ofReal (⟪v,bearing s θ⟫ / 2)) =
      s.moment S (fun q => ENNReal.ofReal ⟪v,q⟫) from this.symm ▸ clears_omega ..
  rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn h
      (fun x _ => (Real.hasDerivAt_arctan x).hasDerivWithinAt)
      (Real.arctan_strictMono.monotone.monotoneOn _),
    Pole.moment,slopeMeasure,restrict_withDensity h,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  refine lintegral_congr (fun x => ?_)
  simp only [bearing_arctan,real_inner_smul_right,Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- Ω(f₊) in angular coordinates. -/
theorem omega_angle (s : Pole) {S : Set ℝ} (h : MeasurableSet S) (v : Plane) :
    omega s S v = 1/2 * ∫ θ in arctan '' S, ⟪v,bearing s θ⟫⁺ := by
  rw [← integral_const_mul,integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => by dsimp; positivity) ?_,
    ← (bearing_integral s h v).toReal]
  · congr 1; refine lintegral_congr (fun θ => ?_)
    rw [div_eq_inv_mul,one_div,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    rw [show ∀ x : ℝ, x⁺ = max x 0 from fun _ => rfl, ENNReal.ofReal_max]; simp
  · have hb : Continuous (bearing s) := by
      have k : bearing s = fun θ => sin θ + (↑(s.sign * cos θ) : ℂ) * Complex.I :=
        funext fun _ => (Complex.re_add_im _).symm
      rw [k]; fun_prop
    exact (show Continuous (fun θ => (1:ℝ)/2 * ⟪v,bearing s θ⟫⁺) by
      fun_prop).aestronglyMeasurable

theorem arch_omega (s : Pole) (C : Cone) :
    omega s (Ioo C.l C.h) s.axis = C.arch := by
  simp [omega,s.inner_axis,s.moment_v,C.clears.toReal]

/-- Fill boundary seams: the open-set inclusions or inequalities
here need only hold ae. -/
lemma seam {U C : Set ℝ} (o : IsOpen U) (c : IsClosed C)
    (h : ∀ᵐ x, x ∈ U → x ∈ C) :
    closure U ⊆ C := by
  refine closure_minimal (fun x hx => ?_) c
  by_contra g
  exact ((o.sdiff c).measure_pos volume ⟨x,hx,g⟩).ne'
    (measure_mono_null (fun _ t => fun k => t.2 (k t.1)) (ae_iff.mp h))

open PF

/-- Use wedge of slopes given by closed C cut to positive slopes.
Then it suffices to count off-wedge dominance disregarding any null set. -/
lemma off {w : Finset Plane} (hw : 0 ∈ w) {v : Plane} {C : Set ℝ} (c : IsClosed C) (s : Pole)
    (h : ∀ᵐ x, x ∉ C ∩ Ioi 0 → ⟪v,s.slice x⟫ ≤ roof w (s.slice x)) :
    ∀ x ∉ C ∩ Ioi 0, ⟪v,s.slice x⟫ ≤ roof w (s.slice x) := by
  have : Nonempty ↥w := ⟨⟨0,hw⟩⟩
  have closed := isClosed_le ((continuous_const (y := v)).inner s.continuous_slice)
    (show Continuous (fun x => roof w (s.slice x)) by
      simp_rw [roof, ← Finset.sup'_univ_eq_ciSup]
      exact Continuous.finset_sup'_apply _ (fun _ _ => by fun_prop))
  intro x hx
  rcases le_or_gt x 0 with z | z
  · refine seam isOpen_Iio closed (h.mono ?_) (show x ∈ closure (Iio 0) by rwa [closure_Iio])
    exact fun x g hi => g (fun t => not_lt_of_gt (show x < 0 from hi) t.2)
  exact seam c.isOpen_compl closed (h.mono fun _ g k => g (fun t => k t.1))
    (subset_closure (fun t => hx ⟨t,z⟩))

lemma omega_congr (s : Pole) (v : Plane) {U W : Set ℝ} (h : U =ᵐ[volume] W) :
    omega s U v = omega s W v := by
  have hac : slopeMeasure ≪ volume := withDensity_absolutelyContinuous ..
  rw [omega,Pole.moment,Measure.restrict_congr_set (hac.ae_le h)]; rfl

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
