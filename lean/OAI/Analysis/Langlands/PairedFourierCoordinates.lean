module

public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.Analysis.Langlands.PairDefs
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Euclidean coordinates for paired Fourier transforms
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace FourierTransform NNReal

namespace OAI.Analysis.Langlands

open MeasureTheory.Langlands

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {μ : Measure E}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

omit [MeasurableSpace E] in
lemma exists_dual_coords (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    [B.IsPerfPair] [FiniteDimensional ℝ F] (e : E ≃L[ℝ] H) :
    ∃ d : F ≃L[ℝ] H, ∀ x y, B x y = ⟪e x, d y⟫ := by
  have hi : Function.Injective (innerₗ H) :=
    fun _ _ h ↦ ext_inner_right ℝ (fun z ↦ DFunLike.congr_fun h z)
  let D : H ≃ₗ[ℝ] Module.Dual ℝ H := (innerₗ H).linearEquivOfInjective hi (by simp)
  let C := B.flip.toPerfPair.trans e.symm.toLinearEquiv.dualMap
  let d := C.trans D.symm
  refine ⟨d.toContinuousLinearEquiv, fun x y ↦ ?_⟩
  rw [real_inner_comm]
  change B x y = D (D.symm (C y)) (e x)
  rw [D.apply_symm_apply]
  change B x y = B (e.symm (e x)) y
  rw [e.symm_apply_apply]

section
variable [BorelSpace E] [MeasurableSpace H] [BorelSpace H]

lemma exists_map_eq_smul_volume (e : E ≃L[ℝ] H) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ a : ℝ≥0, 0 < a ∧ μ.map e = a • volume :=
  ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

lemma pairFT_eq_fourierInv {e : E ≃L[ℝ] H} {d : F ≃L[ℝ] H} {a : ℝ≥0}
    (h : ∀ x y, B x y = ⟪e x, d y⟫) (hμ : μ.map e = a • volume)
    (f : E → V) (y : F) :
    pairFT B μ f y = (a : ℝ) • 𝓕⁻ (f ∘ e.symm) (d y) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  simp only [pairFT, h, Real.fourierInv_eq]
  rw [← NNReal.smul_def, ← integral_smul_nnreal_measure, ← hμ, he.integral_map]
  simp only [Function.comp_apply, e.symm_apply_apply]

end

variable [MeasurableSpace F] {ν : Measure F} {c : ℝ}

local notation "Eucl" n => EuclideanSpace ℝ (Fin n)

/-- `c` is the Fourier inversion factor for these measures: in mutually
dual coordinates, the product of the two measures relative to Lebesgue
is `c`. In particular `c = 1` for a self-dual pair of measures. -/
def PairNormalization (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (μ : Measure E) (ν : Measure F)
    (c : ℝ) : Prop :=
  ∃ (n : ℕ) (e : E ≃L[ℝ] Eucl n) (d : F ≃L[ℝ] Eucl n) (a b : ℝ≥0),
    (∀ x y, B x y = ⟪e x, d y⟫) ∧
    mapOrZero e μ = a • volume ∧ mapOrZero d ν = b • volume ∧
    0 < a ∧ 0 < b ∧ c = (a : ℝ) * b

lemma PairNormalization.flip (h : PairNormalization B μ ν c) :
    PairNormalization B.flip ν μ c := by
  obtain ⟨n, e, d, a, b, hb, hμ, hν, ha', hb', rfl⟩ := h
  exact ⟨n, d, e, b, a, fun x y ↦ (hb y x).trans (real_inner_comm ..), hν, hμ, hb', ha',
    mul_comm ..⟩

lemma PairNormalization.pos (h : PairNormalization B μ ν c) : 0 < c := by
  obtain ⟨_, _, _, a, b, _, _, _, _, _, rfl⟩ := h
  positivity

lemma exists_pairNormalization [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [BorelSpace E] [BorelSpace F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair]
    (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] :
    ∃ c, PairNormalization B μ ν c := by
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] Eucl (Module.finrank ℝ E)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp)
  obtain ⟨d, h⟩ := exists_dual_coords B e
  obtain ⟨a, ha, hμ⟩ := exists_map_eq_smul_volume e μ
  obtain ⟨b, hb, hν⟩ := exists_map_eq_smul_volume d ν
  exact ⟨_, _, e, d, a, b, h, (mapOrZero_eq_map e.continuous.measurable.aemeasurable).trans hμ,
    (mapOrZero_eq_map d.continuous.measurable.aemeasurable).trans hν, ha, hb, rfl⟩

lemma PairNormalization.smul {a b : ℝ≥0} (h : PairNormalization B μ ν c)
    (ha : 0 < a) (hb : 0 < b) :
    PairNormalization B (a • μ) (b • ν) (↑a * ↑b * c) := by
  obtain ⟨n, e, d, r, s, hB, hμ, hν, hr, hs, rfl⟩ := h
  refine ⟨n, e, d, a*r, b*s, hB, ?_, ?_, mul_pos ha hr, mul_pos hb hs, ?_⟩
  · rw [mapOrZero_smul, hμ, smul_smul]
  · rw [mapOrZero_smul, hν, smul_smul]
  · push_cast
    ring

end OAI.Analysis.Langlands
