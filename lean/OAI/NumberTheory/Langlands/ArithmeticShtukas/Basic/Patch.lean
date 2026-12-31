module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Existence of good offset patches

P5 lem:offset-integral. Doesn't require quotient theory beyond
the measurable pushforward setup.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic

open _root_.MeasureTheory Filter Topology Set MGL
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {n b : ℕ}
  {U₀ : Subgroup (MGL n (Adele F))} (B : Basic F n b U₀)

lemma exists_bound : ∃ C, ∀ d, ‖B.Φ d‖ ≤ C := by
  classical
  obtain ⟨K, hK, h⟩ := mem_cocompact.mp (B.vanish.norm.eventually
    (ge_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1)))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn B.continuous.continuousOn
  exact ⟨max C 1, fun d ↦ if hd : d ∈ K then le_max_of_le_left (hC d hd)
    else le_max_of_le_right (h hd)⟩

lemma continuous_correlation : Continuous B.correlation := by
  have : IsFiniteMeasure (markMeasure n F) := ⟨by
    rw [markMeasure, Measure.smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) (by simp)⟩
  have : OpensMeasurableSpace (AutoSpace n F) :=
    ⟨MeasurableSpace.generateFrom_le fun s hs ↦
      (show IsOpen s from hs).preimage QuotientGroup.continuous_mk |>.measurableSet⟩
  obtain ⟨C, hC⟩ := B.exists_bound
  refine continuous_of_dominated (fun u ↦ Continuous.aestronglyMeasurable ?_) (fun u ↦ ?_)
    (integrable_const (C*C)) ?_
  · exact (Complex.continuous_conj.comp B.continuous).mul
      (B.continuous.comp (continuous_const_smul _))
  · exact Eventually.of_forall fun d ↦ by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC d))
  · exact Eventually.of_forall fun d ↦ continuous_const.mul
      (B.continuous.comp (Offset.continuous_adel.inv.smul continuous_const))

lemma exists_patch {V} (hv : V ∈ 𝓝 (1 : Offset n F)) :
    ∃ U, B.GoodPatch U ∧ closure U ⊆ V := by
  let μ := Offset.Haar n F U₀
  have : SFinite μ := by dsimp only [μ]; infer_instance
  have h : 3 / 4 < (B.correlation 1).re := by rw [correlation_one]; norm_num
  obtain ⟨s, ho, hs, hsub⟩ := Jordan.exists_open μ (inter_mem hv
    ((Complex.continuous_re.comp B.continuous_correlation).continuousAt (lt_mem_nhds h)))
  refine ⟨s, ⟨hs, ho, s.isJordan.compact, s.isJordan.null, ?_⟩, hsub.trans inter_subset_left⟩
  have pos : 0 < μ.real s := ENNReal.toReal_pos (ho.measure_pos μ ⟨_, hs⟩).ne' s.finite
  have hi : IntegrableOn B.correlation s μ :=
    (B.continuous_correlation.continuousOn.integrableOn_compact s.isJordan.compact).mono_set
      subset_closure
  calc
    _ < μ.real s • (3 / 4 : ℝ) := by change μ.real s / 2 < _; rw [smul_eq_mul]; linarith
    _ = ∫ _ in (s : Set _), (3 / 4 : ℝ) ∂μ := (setIntegral_const _).symm
    _ ≤ ∫ u in (s : Set _), (B.correlation u).re ∂μ :=
      setIntegral_mono_on (integrableOn_const s.finite) hi.re ho.measurableSet
        (fun _ hx ↦ le_of_lt (hsub (subset_closure hx)).2)
    _ = (B.coeff s).re := integral_re hi

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Basic
