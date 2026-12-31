module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open _root_.MeasureTheory
open scoped NNReal ENNReal

structure Weights (J : Type*) [Fintype J] where
  w : J → ℝ≥0
  total : ∑ j, w j = 1

def Weights.uniform (J : Type*) [Fintype J] [Nonempty J] : Weights J where
  w _ := (Fintype.card J : ℝ≥0)⁻¹
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem Weights.uniform_pos {J : Type*} [Fintype J] [Nonempty J] (j : J) :
    0 < (Weights.uniform J).w j :=
  inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

variable {J : Type*}

/-- Disjoint union with Borel σ-algebra. -/
def Palette (E : J → Type*) := Sigma E

namespace Palette

variable {E : J → Type*}

def mk (j : J) (e : E j) : Palette E := ⟨j, e⟩

variable [∀ j, TopologicalSpace (E j)]

instance : TopologicalSpace (Palette E) :=
  (inferInstance : TopologicalSpace (Sigma E))

instance : MeasurableSpace (Palette E) := borel _

instance : BorelSpace (Palette E) := ⟨rfl⟩

instance [Finite J] [∀ j, CompactSpace (E j)] : CompactSpace (Palette E) :=
  (inferInstance : CompactSpace (Sigma E))

instance [∀ j, T2Space (E j)] : T2Space (Palette E) :=
  (inferInstance : T2Space (Sigma E))

theorem continuous_mk (j : J) : Continuous (mk j : _ → Palette E) :=
  continuous_sigmaMk

theorem continuous_iff {X : Type*} [TopologicalSpace X] (f : Palette E → X) :
    Continuous f ↔ ∀ j, Continuous (fun x => f (mk j x)) :=
  continuous_sigma_iff

variable [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
variable [∀ j, CompactSpace (E j)] [∀ j, T2Space (E j)]

theorem embed (j : J) : MeasurableEmbedding (mk j : _ → Palette E) :=
  ((continuous_mk j).isClosedEmbedding (by intro x y h; cases h; rfl)).measurableEmbedding

end Palette

namespace Weights

open MeasureTheory.Langlands

variable [Fintype J] (p : Weights J) {E : J → Type*}
variable [∀ j, TopologicalSpace (E j)] [∀ j, MeasurableSpace (E j)]
variable (μ : ∀ j, Measure (E j))

def mix : Measure (Palette E) :=
  ∑ j, p.w j • mapOrZero (Palette.mk j) (μ j)

variable [∀ j, BorelSpace (E j)] [∀ j, CompactSpace (E j)] [∀ j, T2Space (E j)]

theorem mix_eq_sum_map :
    p.mix μ = ∑ j, p.w j • Measure.map (Palette.mk j) (μ j) := by
  unfold mix
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mapOrZero_eq_map (Palette.embed j).measurable.aemeasurable]

theorem mix_apply (s : Set (Palette E)) :
    p.mix μ s = ∑ j, (p.w j : ℝ≥0∞) * μ j (Palette.mk j ⁻¹' s) := by
  rw [mix_eq_sum_map, Measure.finsetSum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Measure.smul_apply, (Palette.embed j).map_apply]
  rfl

theorem ae (P : Palette E → Prop) :
    (∀ᵐ x ∂(p.mix μ), P x) ↔ ∀ j, p.w j ≠ 0 → ∀ᵐ y ∂μ j, P (Palette.mk j y) := by
  simp only [ae_iff, p.mix_apply, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies, mul_eq_zero, ENNReal.coe_eq_zero, or_iff_not_imp_left]
  rfl

theorem pos [∀ j, (μ j).IsOpenPosMeasure] (hp : ∀ j, p.w j ≠ 0) :
    (p.mix μ).IsOpenPosMeasure := by
  constructor
  rintro s hs ⟨⟨j, y⟩, hy⟩
  rw [p.mix_apply]
  intro h
  have hy' := ((hs.preimage (Palette.continuous_mk j)).measure_pos (μ j) ⟨y, hy⟩).ne'
  exact mul_ne_zero (ENNReal.coe_ne_zero.mpr (hp j)) hy'
    (Finset.sum_eq_zero_iff.mp h j (Finset.mem_univ _))

variable [∀ j, IsProbabilityMeasure (μ j)]

instance : IsProbabilityMeasure (p.mix μ) where
  measure_univ := by
    rw [p.mix_apply]
    simp only [Set.preimage_univ, measure_univ, mul_one, ← ENNReal.ofNNReal_finsetSum,
      p.total, ENNReal.coe_one]

theorem expectation {f : Palette E → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(p.mix μ) = ∑ j, (p.w j : ℝ) * ∫ y, f (Palette.mk j y) ∂μ j := by
  rw [mix_eq_sum_map, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_smul_nnreal_measure, (Palette.embed j).integral_map]
    rfl
  · intro j _
    exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

instance [∀ j, (μ j).Regular] : (p.mix μ).Regular := by
  have h (j : J) : (Measure.map (Palette.mk j) (μ j) : Measure (Palette E)).InnerRegular :=
    .map_of_continuous (Palette.continuous_mk j)
  have : (p.mix μ).InnerRegular := by rw [mix_eq_sum_map]; infer_instance
  infer_instance

end Weights

end OAI.Logic.Langlands.Mix
