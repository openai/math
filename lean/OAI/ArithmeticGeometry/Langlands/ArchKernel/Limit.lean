module

public import OAI.NumberTheory.Langlands.LocalWeil.Weil
public import OAI.NumberTheory.Langlands.ExplicitArchDefs
public import OAI.NumberTheory.Langlands.BetaDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The archimedean cutoff statement
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open NumberTheory.Langlands

open Set Filter _root_.MeasureTheory LocalWeil
open scoped Topology ContDiff ComplexConjugate

/-- Divergent normalization for the positive half. -/
def normConst (δ : ℝ) : ℂ :=
  digammaℝ 1 + ((∫ x in Ioi δ, archDensity 1 x) : ℝ)

/-- Sum of shifted positive-half terms. -/
def archHalf (s : Multiset ℂ) (h : ℝ → ℂ) : ℂ :=
  (s.map (fun μ => archDist μ h)).sum

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Positive-half limit for the coefficient test in symmetric normalization,
`f` to be the trace of X (contragredient of E). -/
def PositiveLimit (f : LocalWeil K → ℂ) (s : Multiset ℂ) : Prop :=
  ∀ (h : ℝ → ℂ), ContDiff ℝ ∞ h → HasCompactSupport h →
    Tendsto (fun δ =>
      (∫ w in {w | δ < (ntime K w).toAdd}, h (ntime K w).toAdd * f w ∂archLaw K)
        - absDegree K * f 1 * normConst δ * h 0)
      (𝓝[>] 0) (𝓝 (archHalf s h))

/-- Combined limit both signs. -/
def FullLimit (f : LocalWeil K → ℂ) (s : Multiset ℂ) : Prop :=
  ∀ (h : ℝ → ℂ), ContDiff ℝ ∞ h → HasCompactSupport h →
    Tendsto (fun δ =>
      (∫ w in {w | δ < |(ntime K w).toAdd|}, h (ntime K w).toAdd * f w ∂archLaw K)
        - absDegree K * f 1 * (2 * normConst δ) * h 0)
      (𝓝[>] 0) (𝓝 (archHalf s h + conj (archHalf s (fun x => conj (h (-x))))))

end OAI.ArithmeticGeometry.Langlands.ArchKernel
