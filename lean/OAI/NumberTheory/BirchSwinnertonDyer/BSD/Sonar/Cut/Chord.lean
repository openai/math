module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Banker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Ladder
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Rigidity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Distribution inversion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Sonar MeasureTheory Filter
open scoped ContDiff Topology ComplexConjugate
open Real

variable {ι : Type} {u c : ι → ℝ} {m : ℂ → ℝ} {δ : ℝ}

structure Chord (u c : ι → ℝ) (m : ℂ → ℝ) (δ : ℝ) : Prop extends Ladder u where
  shoal : Shoal m δ
  echo (φ : ℝ → ℝ) (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ)
      (s : tsupport φ ⊆ Set.Ioi 0) :
    HasSum (fun z => (m z * ∫ y : ℝ, Complex.exp (z*y) * φ y).re)
      (∑ᶠ i, u i * c i * φ (u i))

/-- Right representative with integration constant C. -/
def wake (u c : ι → ℝ) (r C y : ℝ) : ℝ :=
  front u (u*c) y - r*y + C

lemma deriv_slice (m : ℂ → ℝ) {z : ℂ} (hz : z ≠ 0) (y : ℝ) :
    HasDerivAt (slice m z) (m z * Complex.exp (z*y)) y := by
  have d := (((hasDerivAt_id' y).ofReal_comp.const_mul z).cexp.const_mul ((m z : ℂ)/z))
  convert! d using 1
  push_cast; field_simp

private def pipe (m : ℂ → ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  if z = 0 then (m 0 : ℂ)*y else slice m z y

private lemma deriv_pipe (m : ℂ → ℝ) (z : ℂ) (y : ℝ) :
    HasDerivAt (pipe m z) (m z * Complex.exp (z*y)) y := by
  unfold pipe
  split_ifs with hz
  · subst z
    simpa using (hasDerivAt_id' y).ofReal_comp.const_mul (m 0 : ℂ)
  · exact deriv_slice m hz y

variable {a b : ℝ} {φ : ℝ → ℝ}

private lemma pipe_parts (hab : a ≤ b) (d : ContDiff ℝ ∞ φ)
    (s : Function.support φ ⊆ Set.Ioo a b) (m : ℂ → ℝ) (z : ℂ) :
    (∫ y in a..b, pipe m z y * deriv φ y) = -(m z * ∫ y : ℝ, Complex.exp (z*y) * φ y) := by
  have da : φ a = 0 := by by_contra h; exact (s h).1.false
  have db : φ b = 0 := by by_contra h; exact (s h).2.false
  have dc := d.continuous_deriv (by simp)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ => deriv_pipe m z y)
    (fun y _ => (d.differentiable (by simp) y).hasDerivAt.ofReal_comp)
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),
    da, db, Complex.ofReal_zero, mul_zero,mul_zero,sub_zero,zero_sub]
  simp_rw [mul_assoc (m z : ℂ)]
  rw [intervalIntegral.integral_const_mul, integral_frame hab]
  intro y hy
  exact s (Complex.ofReal_ne_zero.mp (right_ne_zero_of_mul hy))

private lemma pipe_integral (h : Shoal m δ) (ha : 0 < a) (hab : a ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    HasSum (fun z => (∫ y in a..b, pipe m z y * g y).re)
      ((∫ y in a..b, h.ocean y * g y) + ∫ y in a..b, m 0 * y * g y) := by
  have f := (render_ocean h).integral ha hab (g := fun y => (g y : ℂ)) (by fun_prop)
  simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at f
  have r := f.map Complex.reCLM Complex.reCLM.continuous
  change HasSum _ (∫ y in a..b, h.ocean y * g y) at r
  refine (r.add (hasSum_ite_eq 0 _)).congr_fun ?_
  intro z
  simp only [pipe, Function.comp_apply, Complex.reCLM_apply]
  split_ifs with hz
  · subst z
    simp_rw [← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    simp [slice]
  · rw [add_zero]

namespace Chord
variable (h : Chord u c m δ)
include h

private lemma pulse_right (ha : 0 < a) (hab : a ≤ b)
    (d : ContDiff ℝ ∞ φ) (s : Function.support φ ⊆ Set.Ioo a b) :
    ((∫ y in a..b, h.shoal.ocean y * deriv φ y) +
      ∫ y in a..b, m 0 * y * deriv φ y) = -(∑ᶠ i, u i * c i * φ (u i)) := by
  apply (pipe_integral _ ha hab (d.continuous_deriv (by simp))).unique
  have k : tsupport φ ⊆ Set.Icc a b :=
    closure_minimal (s.trans Set.Ioo_subset_Icc_self) isClosed_Icc
  simp_rw [pipe_parts hab d s, Complex.neg_re]
  exact (h.echo φ d (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) k)
    (fun _ hy => ha.trans_le (k hy).1)).neg

private lemma representative : ∃ C, Render h.shoal (wake u c (m 0) C) := by
  let D y := front u (u*c) y
  let L (y : ℝ) := m 0 * y
  have o a b ha hab := ((render_ocean h.shoal).eval (a:=a) (b:=b) ha hab).1
  have j a b hab : IntervalIntegrable D volume a b := h.int_front _ hab
  have k a b : IntervalIntegrable L volume a b :=
    Continuous.intervalIntegrable (by unfold L; fun_prop) ..
  obtain ⟨C,e⟩ := rigid
    (fun a b ha hab => ((o a b ha hab).add (k a b)).sub (j a b hab)) (by
      intro a b ha hab φ d s
      have p := (d.continuous_deriv (by simp)).continuousOn (s:=Set.uIcc a b)
      have q := (o a b ha hab).mul_continuousOn p
      have r := (k a b).mul_continuousOn p
      have t := (j a b hab).mul_continuousOn p
      have z := h.abel_test (u*c) hab
        (fun y _ => (d.differentiable (by simp) y).hasDerivAt) p s
      simp only [sub_mul,add_mul]
      rw [intervalIntegral.integral_sub (q.add r) t, intervalIntegral.integral_add q r]
      unfold D L
      rw [z,h.pulse_right ha hab d s]
      exact sub_self _)
  refine ⟨C,e.mono (fun y ey hy => ?_)⟩
  have : h.shoal.ocean y + L y - D y = C := ey hy
  unfold D L at this
  rw [wake, ← this]
  ring

lemma banker : ∃ C, Banker h.shoal (wake u c (m 0) C) := by
  obtain ⟨C,e⟩ := h.representative
  let f y := m 0 * y - C
  have fc : Continuous f := by unfold f; fun_prop
  refine ⟨C,e,?_,?_⟩
  · exact ((h.measurable_front _).sub (by fun_prop)).add measurable_const
  · intro b
    obtain ⟨K,hK⟩ := h.bounded_front (u*c) b
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s:=Set.Icc 0 b) fc.continuousOn
    refine ⟨K+D,fun y hy => ?_⟩
    rw [wake, show _ - m 0*y + C = front u (u*c) y - f y by dsimp [f];ring]
    exact (norm_sub_le ..).trans (add_le_add (hK y hy.2) (hD y hy))

end Chord

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
