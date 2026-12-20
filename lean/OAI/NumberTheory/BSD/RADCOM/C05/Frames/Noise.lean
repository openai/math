module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Mat
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.NoiseSupport

/-!
# The perturbation law for frames
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.BSD.RADCOM.Gauss
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.RADCOM.Frames.Perturb

open scoped MatMeasure

-- Instance-indexing aid: topology inherited via Frobenius.
local instance {m : ℕ} : @BorelSpace (Mat m)
    (inferInstance : PseudoMetricSpace (Mat m)).toUniformSpace.toTopologicalSpace
    inferInstance := ⟨rfl⟩

private theorem supportMeas (m : ℕ) (K : ℝ) :
    MeasurableSet {A : Mat m | (A-1).PosSemidef ∧ ‖A‖^2 ≤ K} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Set.ofPred_and]
  apply IsClosed.measurableSet
  refine IsClosed.inter (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) ?_)
    (isClosed_le (by fun_prop) continuous_const)
  rw [Set.ofPred_forall]
  exact isClosed_iInter (fun _ ↦ isClosed_le continuous_const (by fun_prop))

variable {n : ℕ}

private def raw (n : ℕ) (x : Flat (n^16)) : Mat (n^16) :=
  ((n : ℝ)^13)⁻¹ • pack x

private def sample (n : ℕ) (x : Flat (n^16)) : Mat (n^16) :=
  affine (if cost (raw n x) ≤ 1 then raw n x else 0)

@[local fun_prop] private theorem pleasant_raw : Pleasant (raw n) := by
  unfold raw; fun_prop

@[local fun_prop] private theorem pleasant_sample : Pleasant (sample n) := by
  have h := (pleasant_cost.comp (pleasant_raw (n := n))).measurable
  exact pleasant_affine.comp (Pleasant.ite (measurableSet_le h measurable_const)
    pleasant_raw (Pleasant.const _))

private def law (n : ℕ) : Measure (Mat (n^16)) :=
  (gauss (Flat (n^16))).map (sample n)

private theorem preserving_sample :
    MeasurePreserving (sample n) (gauss (Flat (n^16))) (law n) :=
  ⟨pleasant_sample.measurable, rfl⟩

private theorem support :
    ∀ᵐ A ∂(law n), (A-1).PosSemidef ∧ ‖A‖^2 ≤ 16 * ((n^16 : ℕ) : ℝ) := by
  rw [law, ae_map_iff pleasant_sample.measurable.aemeasurable (supportMeas _ _)]
  filter_upwards with x
  apply support_affine
  split
  · assumption
  · simp [cost]

private instance : IsProbabilityMeasure (law n) := by
  constructor
  rw [law, Measure.map_apply pleasant_sample.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private instance : Nice (law n) where
  finite := inferInstance
  borel := inferInstance
  sc := inferInstance
  moments k := by
    rw [law, integrable_map_measure (by fun_prop) pleasant_sample.measurable.aemeasurable]
    unfold Function.comp
    exact Pleasant.integrable (by fun_prop)

private theorem tail (hn : 0 < n) :
    avg (gauss (Flat (n^16))) (fun x ↦ cost (raw n x)) ≤
      2 * fourth / (n : ℝ)^4 := by
  simp only [raw,cost_smul,avg_const_mul]
  refine (mul_le_mul_of_nonneg_left avg_cost_pack (by positivity)).trans ?_
  apply le_of_eq
  rw [Nat.cast_pow]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem clip_error (hn : 0 < n) {f : Mat (n^16) → ℝ} (hf : Pleasant f)
    {M : ℝ} (hb : ∀ A, |f A| ≤ M) :
    |avg (law n) f - avg (gauss (Flat (n^16))) (fun x ↦ f (affine (raw n x)))| ≤
      2*M * (2 * fourth / (n : ℝ)^4) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  rw [← avg_comp preserving_sample f hf, ← avg_sub]
  refine (abs_avg_le (by fun_prop)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (tail hn) (by positivity)))
  rw [← avg_const_mul]
  refine avg_mono (by fun_prop) (by fun_prop) ?_
  intro x
  unfold sample
  split
  · rw [sub_self, abs_zero]
    exact mul_nonneg (by positivity) (cost_nonneg _)
  · rename_i h
    refine (abs_sub _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
    rw [← two_mul]
    exact le_mul_of_one_le_right (by positivity) (le_of_not_ge h)

private theorem shift_raw (hn : 0 < n) {f : Mat (n^16) → ℝ} (hf : Pleasant f)
    {M : ℝ} (hb : ∀ A, |f A| ≤ M) {H : Mat (n^16)} (hs : H.IsSymm)
    (hH : ‖H‖ ≤ 1/(n : ℝ)^14) :
    |avg (gauss (Flat (n^16))) (fun x ↦ f (affine (raw n x) + H)) -
      avg (gauss (Flat (n^16))) (fun x ↦ f (affine (raw n x)))| ≤
      4 * (1/(n : ℝ)) * M := by
  let u : Flat (n^16) := fun i ↦ ((n : ℝ)^13 • H) i.1 i.2
  have hu : pack u = (n : ℝ)^13 • H := by ext; rfl
  have hn' : 0 < (n : ℝ) := by positivity
  have hus : Real.sqrt (u ⬝ᵥ u) ≤ 1/(n : ℝ) := by
    have : u ⬝ᵥ u = ‖pack u‖^2 := by
      rw [dotProduct,Fintype.sum_prod_type,mat_norm_sq]
      simp only [sq]; rfl
    rw [this, Real.sqrt_sq (norm_nonneg _), hu, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans (le_of_eq ?_)
    field_simp
  have he (x) : affine (raw n x) + H = affine (raw n (x + u)) := by
    have : raw n (x+u) = raw n x + H := by
      rw [raw,map_add,smul_add,hu,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
      rfl
    rw [this, affine, affine, Matrix.transpose_add, hs.eq]
    module
  simp only [he]
  exact avg_shift_pi (f := fun x ↦ f (affine (raw n x))) (by fun_prop)
    (fun _ ↦ hb _) hus (by rw [div_le_one hn']; exact_mod_cast hn)

/-- Existence of perturbation laws (matrix size n^16). -/
public theorem _root_.OAI.NumberTheory.BSD.RADCOM.Frames.hasNoise : HasNoise := by
  refine ⟨fun n ↦ 4 * (1/(n : ℝ)) + 4 * (2 * fourth / (n : ℝ)^4), ?_, ?_⟩
  · convert (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4 |>.add
      ((tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (α := ℝ) (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop)
        (a := 2 * fourth)).const_mul 4) using 1
    all_goals norm_num
  intro n hn
  refine ⟨by have := fourth_nonneg; positivity,
    ⟨{ μ := law n, support := support, shift := ?_ }⟩⟩
  intro H hs hH f M hf hb
  have hp : Pleasant f :=
    Pleasant.mono_continuous (Pleasant.const M) hf (fun A ↦ by simpa using hb A)
  have h₁ := clip_error hn hp hb
  have h₂ := clip_error hn (f := fun A ↦ f (A+H)) (by fun_prop)
    (M := M) (fun A ↦ hb _)
  have h₃ := shift_raw hn hp hb hs hH
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith

end OAI.NumberTheory.BSD.RADCOM.Frames.Perturb
