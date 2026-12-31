module

public import OAI.NumberTheory.Langlands.UnitDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating against measures with unit-window control
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Topology Filter Set MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands

variable {μ ν : Measure ℝ} {w v : ℝ → ℝ}

lemma HasUnitBound.isLocallyFiniteMeasure (h : HasUnitBound μ w) :
    IsLocallyFiniteMeasure μ where
  finiteAtNhds x := by
    obtain ⟨C, -, h⟩ := h
    exact ⟨_, Icc_mem_nhds (by linarith) (by linarith), (h x).trans_lt ENNReal.ofReal_lt_top⟩

lemma HasUnitBound.mono_measure (h : HasUnitBound μ w) (hle : ν ≤ μ) :
    HasUnitBound ν w := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun x ↦ (hle _).trans (h x)⟩

lemma HasUnitBound.mono {A : ℝ} (h : HasUnitBound μ w) (hA : 0 ≤ A)
    (hle : ∀ x, w x ≤ A * v x) :
    HasUnitBound μ v := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C*A, by positivity, fun x ↦ (h x).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hle x) hC

lemma HasUnitBound.add (h : HasUnitBound μ w) (h' : HasUnitBound ν w) :
    HasUnitBound (μ + ν) w := by
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨D, hD, h'⟩ := h'
  refine ⟨C+D, by positivity, fun x ↦ ?_⟩
  rw [Measure.add_apply]
  refine (add_le_add (h x) (h' x)).trans ?_
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hD,
    ENNReal.ofReal_mul (add_nonneg hC hD), ENNReal.ofReal_add hC hD, add_mul]

lemma unit_bound_lintegral [SFinite μ] {v : ℝ → ℝ≥0∞}
    (h : ∀ t, μ (Icc (t-1) (t+1)) ≤ v t) {f g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hf : ∀ᵐ x ∂μ, f x ≤ ∫⁻ t in Icc (x-1) (x+1), g t) :
    (∫⁻ x, f x ∂μ) ≤ ∫⁻ t, g t * v t := by
  let A (x : ℝ) := Icc (x-1) (x+1)
  let k (x : ℝ) := (A x).indicator g
  have hk : Measurable (Function.uncurry k) := by
    have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ A p.1} :=
      (measurableSet_le (measurable_fst.sub_const _) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const _))
    exact (hg.comp measurable_snd).indicator hs
  calc
    _ ≤ ∫⁻ x, ∫⁻ t, k x t ∂volume ∂μ := by
      simpa [k, A, lintegral_indicator] using lintegral_mono_ae hf
    _ = ∫⁻ t, ∫⁻ x, k x t ∂μ ∂volume := lintegral_lintegral_swap hk.aemeasurable
    _ ≤ _ := by
      apply lintegral_mono
      intro t
      have he : (fun x ↦ k x t) = (A t).indicator (fun _ ↦ g t) := by
        ext x
        have : t ∈ A x ↔ x ∈ A t := by
          simp only [A, mem_Icc]
          constructor <;> intro <;> constructor <;> linarith
        simp [k, indicator, this]
      dsimp only
      rw [he, lintegral_indicator measurableSet_Icc, setLIntegral_const]
      exact mul_le_mul_right (h t) _

/-- If `f` is controlled by integrating a majorant `g` locally,
its integral is controlled via unit-window masses. -/
lemma unit_bound_integral {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {g : ℝ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (h : ∀ t, μ (Icc (t-1) (t+1)) ≤ ENNReal.ofReal (w t))
    (hf : AEStronglyMeasurable f μ) (hg : Measurable g) (hg₀ : ∀ t, 0 ≤ g t)
    (hi : Integrable (fun t ↦ g t * w t))
    (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ∫ t in Icc (x-1) (x+1), g t) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ ∫ t, g t * w t := by
  have : IsLocallyFiniteMeasure μ :=
    HasUnitBound.isLocallyFiniteMeasure (w := w) ⟨1, zero_le_one, by simpa⟩
  have hgw (t) := mul_nonneg (hg₀ t) (hw t)
  have key : (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal (∫ t, g t * w t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hgw)]
    simp_rw [ENNReal.ofReal_mul (hg₀ _)]
    refine unit_bound_lintegral h hg.ennreal_ofReal ?_
    filter_upwards [hle] with x hx
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hx).trans ?_
    by_cases hgi : IntegrableOn g (Icc (x-1) (x+1))
    · rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg₀)]
    · rw [integral_undef hgi]
      simp
  have hfi : Integrable f μ := ⟨hf, key.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hfi, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hgw)).mp ?_⟩
  rwa [ofReal_integral_norm_eq_lintegral_enorm hfi]

lemma unit_bound_integral_of_local {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {g : ℝ → ℝ}
    (hw : ∀ t, 0 ≤ w t) (h : ∀ t, μ (Icc (t-1) (t+1)) ≤ ENNReal.ofReal (w t))
    (hf : AEStronglyMeasurable f μ) (hg : Continuous g) (hg₀ : ∀ t, 0 ≤ g t)
    (hi : Integrable (fun t ↦ g t * w t))
    (hle : ∀ᵐ x ∂μ, ∀ t, |t-x| ≤ 1 → ‖f x‖ ≤ g t) :
    Integrable f μ ∧ (∫ x, ‖f x‖ ∂μ) ≤ ∫ t, g t * w t := by
  refine unit_bound_integral hw h hf hg.measurable hg₀ hi ?_
  filter_upwards [hle] with x hx
  calc
    _ ≤ ∫ _ : ℝ in Icc (x-1) (x+1), ‖f x‖ := by
      rw [setIntegral_const, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      nlinarith [norm_nonneg (f x)]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) hg.integrableOn_Icc
      measurableSet_Icc fun t ⟨_, _⟩ ↦ hx t (abs_le.mpr ⟨by linarith, by linarith⟩)

end OAI.NumberTheory.Langlands
