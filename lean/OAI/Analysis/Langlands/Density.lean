module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# A scalar density lemma

Bounded functional on L¹ ⇒ density. Factor products via L².
-/

public section

open MeasureTheory Filter

namespace OAI.Analysis.Langlands

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem exists_integrable_pos (μ : Measure Ω) [SigmaFinite μ] :
    ∃ f : Ω → ℝ, Integrable f μ ∧ Measurable f ∧ ∀ x, 0 < f x := by
  obtain ⟨g, hg, hm, hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ ENNReal.top_ne_zero
  refine ⟨fun x => g x, ?_, hm.coe_nnreal_real, hg⟩
  exact integrable_toReal_of_lintegral_ne_top hm.coe_nnreal_ennreal.aemeasurable hi.ne

private theorem root_mem {f : Ω → ℝ} (hf : Integrable f μ) (h : 0 ≤ f) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable).mpr
    (hf.congr (Eventually.of_forall fun x => (Real.sq_sqrt (h x)).symm))

variable {L : (Ω → ℝ) →ₗ[ℝ] ℝ} {C : ℝ}

section

variable (hL : ∀ f : Ω → ℝ, Integrable f μ → |L f| ≤ C * ∫ x, |f x| ∂μ)

include hL

private theorem ae_congr {f g} (h : f =ᵐ[μ] g) : L f = L g := by
  have h' : 0 =ᵐ[μ] f - g := h.mono fun _ hx => (sub_eq_zero.mpr hx).symm
  rw [← sub_eq_zero, ← map_sub]
  apply abs_nonpos_iff.mp
  refine (hL _ ((integrable_zero ..).congr h')).trans ?_
  rw [integral_congr_ae (show (fun x => |(f - g) x|) =ᵐ[μ] abs ∘ 0 from h'.symm.fun_comp abs)]
  simp

open scoped RealInnerProductSpace

private theorem row_exists (hC : 0 ≤ C) {f} (hf : MemLp f 2 μ) :
    ∃ h : Ω → ℝ, Measurable h ∧ MemLp h 2 μ ∧
      ∀ g, MemLp g 2 μ → L (f * g) = ∫ x, h x * g x ∂μ := by
  let l : (Ω →₂[μ] ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun g => L (f * (g : Ω → ℝ))
    map_add' := by
      intro g k
      rw [← map_add, ← mul_add]
      exact ae_congr hL (.mul .rfl (Lp.coeFn_add ..))
    map_smul' := by
      intro c g
      rw [RingHom.id_apply, ← map_smul, ← mul_smul_comm]
      exact ae_congr hL (.mul .rfl (Lp.coeFn_smul ..)) }
  let F := hf.toLp f
  have hl (g) : ‖l g‖ ≤ (C * ‖|F|‖) * ‖g‖ := by
    refine (hL _ (hf.integrable_mul (Lp.memLp g))).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    have : (∫ x, |(f * (g : Ω → ℝ)) x| ∂μ) = ⟪|F|, |g|⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs F, Lp.coeFn_abs g, hf.coeFn_toLp]
        with x a b c
      rw [a, b, c, Real.inner_apply, Pi.mul_apply, abs_mul]
    rw [this]
    simpa only [norm_abs_eq_norm] using real_inner_le_norm |F| |g|
  obtain ⟨H, hH⟩ := (InnerProductSpace.toDual ℝ _).surjective (l.mkContinuous _ hl)
  refine ⟨H, (Lp.stronglyMeasurable H).measurable, Lp.memLp H, fun g hg => ?_⟩
  calc
    _ = l (hg.toLp g) := ae_congr hL (.mul .rfl hg.coeFn_toLp.symm)
    _ = ⟪H, hg.toLp g⟫ := (DFunLike.congr_fun hH _).symm
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx, Real.inner_apply]

end


/-- A bounded functional on L¹ is represented by a density. -/
theorem exists_scalar_density [SigmaFinite μ] (hC : 0 ≤ C)
    (hL : ∀ f : Ω → ℝ, Integrable f μ → |L f| ≤ C * ∫ x, |f x| ∂μ) :
    ∃ g : Ω → ℝ, Measurable g ∧ ∀ f : Ω → ℝ, Integrable f μ →
      Integrable (g * f) μ ∧ L f = ∫ x, g x * f x ∂μ := by
  obtain ⟨u, hui, hum, hup⟩ := exists_integrable_pos μ
  let a x := √(u x)
  have ha : MemLp a 2 μ := root_mem hui (fun x => (hup x).le)
  obtain ⟨h, hm, hi, hh⟩ := row_exists hL hC ha
  let g x := h x / a x
  refine ⟨g, hm.div hum.sqrt, ?_⟩
  have pos (f : Ω → ℝ) (hf : Integrable f μ) (hp : 0 ≤ f) :
      Integrable (g * f) μ ∧ L f = ∫ x, (g * f) x ∂μ := by
    let b x := √(f x)
    have hb : MemLp b 2 μ := root_mem hf hp
    obtain ⟨k, _, ki, hk⟩ := row_exists hL hC hb
    have he : h * b =ᵐ[μ] k * a := by
      apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
        (hi.integrable_mul hb) (ki.integrable_mul ha)
      intro s hs _
      rw [← integral_indicator hs, ← integral_indicator hs,
        show s.indicator (h * b) = (fun x => h x * s.indicator b x) by
          ext x; by_cases hx : x ∈ s <;> simp [hx],
        show s.indicator (k * a) = (fun x => k x * s.indicator a x) by
          ext x; by_cases hx : x ∈ s <;> simp [hx],
        ← hh _ (hb.indicator hs), ← hk _ (ha.indicator hs)]
      congr 1
      ext x; by_cases hx : x ∈ s <;> simp [hx, mul_comm]
    have he' : k * b =ᵐ[μ] g * f := by
      filter_upwards [he] with x hx
      have ax : a x ≠ 0 := (Real.sqrt_pos.mpr (hup x)).ne'
      change k x * b x = h x / a x * f x
      rw [div_mul_eq_mul_div, eq_div_iff ax,
        show f x = b x * b x from (Real.mul_self_sqrt (hp x)).symm]
      rw [mul_right_comm, ← mul_assoc (h x), ← show h x * b x = k x * a x from hx]
    refine ⟨(ki.integrable_mul hb).congr he', ?_⟩
    rw [integral_congr_ae he'.symm]
    have eq : b * b = f := funext fun x => Real.mul_self_sqrt (hp x)
    exact eq ▸ hk _ hb
  intro f hf
  obtain ⟨i, p⟩ := pos |f| hf.abs (abs_nonneg (α := Ω → ℝ) f)
  obtain ⟨j, q⟩ := pos (|f| - f) (hf.abs.sub hf) (sub_nonneg.mpr (le_abs_self f))
  rw [← sub_sub_cancel (|f|) f, mul_sub]
  refine ⟨i.sub j, ?_⟩
  rw [map_sub, p, q, ← integral_sub i j]
  simp only [Pi.sub_apply, mul_sub, Pi.mul_apply]


/-- Detect a.e. positivity by integrable tests. -/
theorem ae_nonneg_of_test [SigmaFinite μ] {g : Ω → ℝ}
    (h : ∀ f, Integrable f μ → 0 ≤ f →
      Integrable (g * f) μ ∧ 0 ≤ ∫ x, (g * f) x ∂μ) :
    0 ≤ᵐ[μ] g := by
  obtain ⟨u, hui, _, hup⟩ := exists_integrable_pos μ
  have hb : 0 ≤ u := fun x => (hup x).le
  have : 0 ≤ᵐ[μ] g * u := by
    apply ae_nonneg_of_forall_setIntegral_nonneg (h _ hui hb).1
    intro s hs _
    rw [← integral_indicator hs,
      show s.indicator (g * u) = g * s.indicator u by
        ext x; by_cases hx : x ∈ s <;> simp [hx]]
    refine (h _ (hui.indicator hs) (fun x => ?_)).2
    exact Set.indicator_nonneg (fun x _ => hb x) x
  exact this.mono fun x hx => nonneg_of_mul_nonneg_left hx (hup x)

end OAI.Analysis.Langlands
