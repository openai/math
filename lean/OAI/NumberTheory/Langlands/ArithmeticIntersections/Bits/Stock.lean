module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Bessel and a reservoir of signs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A stock of signs, pairwise orthogonal. -/
structure Stock (μ : Measure Ω) (s : J → Ω → ℝ) : Prop where
  meas (i : J) : Measurable (s i)
  sign (i : J) (x : Ω) : |s i x| = 1
  orth {i j} (h : i ≠ j) : ∫ x, s i x * s j x ∂μ = 0

variable [IsProbabilityMeasure μ] {s : J → Ω → ℝ}

lemma Stock.countable (hs : Stock μ s) {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    {i | ∫ x, s i x * f x ∂μ ≠ 0}.Countable := by
  classical
  have m (i : J) : MemLp (s i) 2 μ := MemLp.of_bound
    (hs.meas i).aestronglyMeasurable 1 <| .of_forall fun x => by
      rw [Real.norm_eq_abs, hs.sign]
  have corr (i) {g : Ω → ℝ} (hg : MemLp g 2 μ) :
      inner ℝ ((m i).toLp _) (hg.toLp _) = ∫ x, s i x * g x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(m i).coeFn_toLp, hg.coeFn_toLp] with x h h'
    simp [h, h', mul_comm]
  have ortho : Orthonormal ℝ (fun i => (m i).toLp _) := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [corr]
    split
    · subst j
      simp [← sq, ← sq_abs (s i _), hs.sign]
    · exact hs.orth ‹_›
  apply (ortho.inner_products_summable (hf.toLp _)).countable_support.mono
  intro i hi
  simpa [Function.mem_support, corr] using hi

open Cardinal


/-- Find a sign orthogonal to an arbitrary small family. -/
lemma Stock.fresh (hs : Stock μ s) (unc : ℵ₀ < #J) {I : Type} (hi : #I < #J)
    (f : I → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) :
    ∃ j, ∀ i, ∫ x, s j x * f i x ∂μ = 0 := by
  by_contra! h
  let b (i : I) := {j | ∫ x, s j x * f i x ∂μ ≠ 0}
  have he : ⋃ i, b i = Set.univ := by
    ext j
    simpa [b] using h j
  have hb : (⨆ i, #(b i)) ≤ ℵ₀ :=
    ciSup_le' fun i => mk_le_aleph0_iff.2 (hs.countable (hf i))
  have lt := (mk_iUnion_le b).trans_lt (mul_lt_of_lt unc.le hi (hb.trans_lt unc))
  simp [he] at lt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Bits
