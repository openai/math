module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion.View
import OAI.NumberTheory.Langlands.CompactLieBasic
import OAI.NumberTheory.Langlands.LieInstance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Leakage of bounded profiles into the jump term

On bounded sets of smooth signals with derivatives controlled by B,
the jump energy is uniformly o(B²) by dominated convergence.
-/

@[expose] public section

noncomputable section

open Set Function MeasureTheory Filter Topology
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion

open LieTheory.Langlands

open TimeGroup ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]

private lemma leak {X : Type*} [MeasurableSpace X] {μ : Measure X} {H : X → ℝ} {C : ℝ}
    (h : Integrable H μ) (h₀ : ∀ x, 0 ≤ H x) (hC : 0 ≤ C) :
    ∃ e : ℝ → ℝ, Tendsto (fun B => e B / B^2) atTop (𝓝 0) ∧
      ∀ (B : ℝ), 1 ≤ B → ∀ f : X → ℝ, Integrable f μ →
        (∀ x, f x ≤ H x * B^2) → (∀ x, f x ≤ C) → (∫ x, f x ∂μ) ≤ e B := by
  let g (B : ℝ) (x : X) := min (H x) (C / B^2)
  have gm (B) : AEStronglyMeasurable (g B) μ :=
    (h.1.aemeasurable.min aemeasurable_const).aestronglyMeasurable
  have gb (B x) : ‖g B x‖ ≤ H x := by
    rw [Real.norm_of_nonneg (le_min (h₀ x) (div_nonneg hC (sq_nonneg B)) : 0 ≤ g B x)]
    exact min_le_left ..
  refine ⟨fun B => (∫ x, g B x ∂μ)*B^2, ?_, ?_⟩

  · have gl (x : X) : Tendsto (fun B => g B x) atTop (𝓝 0) := by
      rw [← min_eq_right (h₀ x)]
      exact tendsto_const_nhds.min (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
    have l := tendsto_integral_filter_of_dominated_convergence H
      (.of_forall gm) (.of_forall fun B => .of_forall (gb B)) h (.of_forall gl)
    rw [integral_zero] at l
    refine l.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with B hB
    exact (mul_div_cancel_right₀ _ (by positivity : B^2 ≠ 0)).symm
  · intro B hB f hf hb hc
    have : 0 < B := zero_lt_one.trans_le hB
    rw [← div_le_iff₀ (by positivity : 0 < B^2), ← integral_div]
    exact integral_mono (hf.div_const _) (h.mono' (gm B) (.of_forall (gb B))) (fun x =>
      le_min ((div_le_iff₀ (by positivity)).mpr (hb x))
        (div_le_div_of_nonneg_right (hc x) (sq_nonneg _)))

open LieAlg

lemma wave_upper {E : (TimeGroup G → ℝ) → ℝ≥0∞} {W : LieWave G}
    (hw : IsWaveForm W) (he : HasWaveCost E W) (c : Profile G) :
    ∃ err : ℝ → ℝ, Tendsto (fun B => err B / B^2) atTop (𝓝 0) ∧
      ∀ B, 1 ≤ B → ∀ a : Profile G, Smooth a → a ≤ c → (∀ z, ‖leftD a z‖ ≤ B) →
        (E a.signal).toReal ≤ (∫ z, (frame W).dir a z ∂kappa G) + err B := by

  rcases exists_view c with ⟨T₀, v₀⟩
  rcases signal_view c with ⟨T, v⟩
  rcases jump_speed (G := G) T₀ v₀.pos with ⟨K, hK, speed⟩
  let C := 2 * normCap G T
  have hC : 0 ≤ C := by unfold C normCap; positivity
  let w := window G (2*T)
  rcases hw.second with ⟨U, hU, hi⟩
  rcases mem_nhds_iff.mp (inter_mem hU eventually_exp_log) with ⟨V,hV,hVo,h1⟩
  classical
  let H (x : TimeGroup G) := if x ∈ V then K * ‖log x‖^2 else C
  have hH (x) : 0 ≤ H x := by unfold H; split <;> positivity
  have hi' : IntegrableOn H w W.Ω := by
    have hfar : W.Ω (w \ V) < ⊤ :=
      hw.finiteOffOne.lt_top ((compact_window _).diff hVo) (fun h => h.2 h1)
    rw [← inter_union_sdiff w V]
    refine IntegrableOn.union ?_ ?_
    · exact (Integrable.const_mul (hi.mono_set
        (show w ∩ V ⊆ U from fun x hx => (hV hx.2).1)) K).congr
        ((ae_restrict_mem ((compact_window _).measurableSet.inter hVo.measurableSet)).mono
          (fun x hx => (ite_eq_left hx.2).symm))
    · exact (integrableOn_const (C := C) hfar.ne).congr
        ((ae_restrict_mem ((compact_window _).measurableSet.diff hVo.measurableSet)).mono
          (fun x hx => (ite_eq_right hx.2).symm))
  rcases leak hi' hH hC with ⟨e, hel, he'⟩

  refine ⟨fun B => slack G T + (1/4)*e B, ?_, ?_⟩
  · simp only [add_div, mul_div_assoc]
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := slack G T)).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) |>.add (hel.const_mul (1/4))
  intro B hB a ha hle hb
  have ht := signal_test ha
  rcases fee he (v hle) ht with ⟨hj, hf⟩
  have hC' := (v hle).jump ht
  have hH' (z) : jump a.signal z ≤ H z * B^2 := by
    unfold H; split
    · next hz =>
        have h := speed a (v₀.mono a.nonneg hle) ha B hB hb (log z)
        rwa [show exp (log z) = z from (hV hz).2] at h
    · exact (hC' z).trans (le_mul_of_one_le_right hC (one_le_pow₀ hB))
  have h := he' B hB _ hj hH' hC'
  unfold w at h
  rw [grad_signal _ ha, abs_le] at hf
  linarith [hf.2]

end OAI.NumberTheory.Langlands.FundamentalCurve.Diffusion
