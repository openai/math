module

public import OAI.NumberTheory.Langlands.ArchBasic
import OAI.NumberTheory.Langlands.ArchMeasure
import OAI.NumberTheory.Langlands.ExplicitDigamma

/-!
# Subtraction formula at the center
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


variable {μ : ℂ} {h : ℝ → ℂ} {C : ℝ}

lemma archIntegrable_iff (ha : 0 < (1/2+μ).re) :
    ArchIntegrable μ h ↔
      IntegrableOn (fun x ↦ archKernel (1/2+μ) x * (h x - h 0)) (Ioi 0) := by
  have he : archIntegrand μ h =
      (fun x ↦ archKernel (1/2+μ) x * (h x - h 0)) +
        (fun x ↦ (archKernel (1/2+μ) x - archKernel 1 x) * h 0) := by
    ext x : 1
    rw [archIntegrand_eq, Pi.add_apply]
    ring
  rw [ArchIntegrable, he]
  exact integrable_add_iff_integrable_left
    ((integrable_archKernel_sub ha (by simp)).integrable.mul_const _)

/-- For shifts as in P1, this identifies the archimedean term with U. -/
lemma archDist_eq (ha : 0 < (1/2+μ).re) (hi : ArchIntegrable μ h) :
    archDist μ h =
      -digammaℝ (1/2+μ) * h 0 +
        ∫ x in Ioi (0 : ℝ), archKernel (1/2+μ) x * (h x - h 0) := by
  have h1 : 0 < (1:ℂ).re := by simp
  have he : archIntegrand μ h = fun x ↦ archKernel (1/2+μ) x * (h x - h 0) +
      (archKernel (1/2+μ) x - archKernel 1 x) * h 0 := by
    ext x : 1
    rw [archIntegrand_eq]
    ring
  rw [archDist, he, integral_add ((archIntegrable_iff ha).mp hi)
      ((integrable_archKernel_sub ha h1).integrable.mul_const _), integral_mul_const,
    ← digammaℝ_sub_eq_integral_archKernel h1 ha]
  ring

lemma archIntegrable_of_pos (ha : 0 < (1/2+μ).re)
    (hm : Measurable h) (hl : ∀ x, ‖h x - h 0‖ ≤ C * |x|) :
    ArchIntegrable μ h := by
  rw [archIntegrable_iff ha]
  refine ((integrable_archDensity_mul ha).integrable.mul_const C).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_archKernel _ hx, mul_assoc, mul_comm x]
  apply mul_le_mul_of_nonneg_left _ (archDensity_pos _ hx).le
  simpa only [abs_of_pos hx] using hl x

/-- Archimedean distribution grows logarithmically in shifts on a right half-plane.
More precisely, difference bound in shifts, uniform in bounded tests. -/
lemma archDist_variation {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ {C : ℝ} {h : ℝ → ℂ} {μ ν : ℂ}, (∀ x, ‖h x‖ ≤ C) →
      ArchIntegrable μ h → ArchIntegrable ν h →
      a ≤ (1/2+μ).re → a ≤ (1/2+ν).re →
        ‖archDist μ h - archDist ν h‖ ≤ B * Real.log (2+‖μ-ν‖) * C := by
  obtain ⟨B, hB, hb⟩ := integral_arch_min_bound ha
  refine ⟨B, hB, ?_⟩
  intro C h μ ν hc hm hn hx hy
  have hC := (norm_nonneg _).trans (hc 0)
  rw [archDist, archDist, add_sub_add_left_eq_sub, ← integral_sub hm hn]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb _ (norm_nonneg _)) hC)
  rw [integral_archMeasure, ← integral_mul_const]
  apply norm_integral_le_of_norm_le
  · exact (integrable_archDensity_mul_min ha (norm_nonneg _) (by norm_num)).integrable.mul_const C
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hpos : 0 < x)
  rw [archIntegrand_eq, archIntegrand_eq, sub_sub_sub_cancel_right, ← sub_mul, norm_mul,
    smul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (hc x) (norm_nonneg _))
  apply mul_le_mul_of_nonneg_right _ hC
  simpa only [add_sub_add_left_eq_sub] using norm_archKernel_sub_le' hpos hx hy

lemma archDist_bound
    (hm : Measurable h) (hl : ∀ x, ‖h x - h 0‖ ≤ C * |x|)
    {D : ℝ} (hc : ∀ x, ‖h x‖ ≤ D) :
    ∃ B : ℝ, ∀ μ : ℂ, 0 ≤ μ.re → ‖archDist μ h‖ ≤ B * Real.log (2+‖μ‖) := by
  have ha : 0 < (1:ℝ)/2 := by norm_num
  obtain ⟨A, _, hb⟩ := archDist_variation ha
  have h0 : 1/2 ≤ (1/2+(0:ℂ)).re := by norm_num
  refine ⟨A*D + ‖archDist 0 h‖/Real.log 2, fun μ hμ ↦ ?_⟩
  have hx : 1/2 ≤ (1/2+μ).re := by simpa using hμ
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [add_mul]
  apply (norm_le_norm_sub_add _ (archDist 0 h)).trans
  apply add_le_add
  · rw [mul_right_comm]
    simpa only [sub_zero] using hb hc
      (archIntegrable_of_pos (ha.trans_le hx) hm hl)
      (archIntegrable_of_pos (ha.trans_le h0) hm hl) hx h0
  · rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    gcongr
    exact le_add_of_nonneg_right (norm_nonneg μ)

end OAI.NumberTheory.Langlands
