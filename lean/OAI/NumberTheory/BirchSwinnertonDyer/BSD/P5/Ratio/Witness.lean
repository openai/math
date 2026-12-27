module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.WitnessDef
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.NumberTheory.Real.Irrational

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio.Turn.Reach

/-!
# Independence and the scalar orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio
open Common

theorem AI {ι : Type} [Finite ι] (t : ι → ℝ) (h : ∀ i, RatioWitness (t i))
    (sq : ∀ i, Irrational (t i ^ 2))
    (prod : Pairwise fun i j => Irrational (t i * t j))
    (div : Pairwise fun i j => Irrational (t i / t j)) :
    AlgebraicIndependent ℚ t := by
  exact Turn.achieved t h sq prod div

/-- All period ratios together still leave the original period determinant
transcendental, directly by scaling on the restriction of scalars. -/
theorem restored {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) (hA : 0 < A.dim) :
    ∃ k : IntermediateField ℚ ℂ, algebraicClosure ℚ ℂ ≤ k ∧
      (∀ (σ : K →+* ℂ) (x) (z : ℂ), x ≠ 0 → x ∈ (A.bc σ).lattice →
        z • x ∈ (A.bc σ).lattice → z ∈ k) ∧
      Transcendental k (A.period : ℂ) := by
  exact Turn.restored A hA

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Ratio
