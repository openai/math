module

public import OAI.Analysis.VectorCalculus.Matrix
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Outer products of fields in Lebesgue spaces

For `1 / p + 1 / q = 1 / r`, the pointwise matrix with entries `uᵢ vⱼ` defines
a continuous bilinear map from `Lᵖ × Lᑫ` to `Lʳ`. The dimensions of the two
fields may differ, and the measure need not be finite.

We use a total definition so that families indexed by exponents can use this
map before specializing to a Hölder triple. If the pointwise product is
represented by a continuous bilinear map, that map is unique in `Lʳ`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal OAI.Analysis.NormEstimates

namespace OAI.Analysis.VectorCalculus

variable {α : Type*} [MeasurableSpace α]

open Classical in
/-- The continuous bilinear map representing the outer product, or zero if none exists. -/
def outerProductLp (μ : Measure α) (m n : ℕ)
    (p q r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]
    (𝕜 : Type) [RCLike 𝕜] :
    Lp (V m 𝕜) p μ →L[𝕜] Lp (V n 𝕜) q μ →L[𝕜] Lp (Mat m n 𝕜) r μ :=
  if h : ∃ B : Lp (V m 𝕜) p μ →L[𝕜] Lp (V n 𝕜) q μ →L[𝕜] Lp (Mat m n 𝕜) r μ,
      ∀ u v, B u v =ᵐ[μ] fun x => outer (u x) (v x)
  then h.choose else 0

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ} {μ : Measure α}
  {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)]

/-- Any bilinear representative of the pointwise product agrees with `outerProductLp`. -/
theorem outerProductLp_eq_of_represents
    {B : Lp (V m 𝕜) p μ →L[𝕜] Lp (V n 𝕜) q μ →L[𝕜] Lp (Mat m n 𝕜) r μ}
    (hB : ∀ u v, B u v =ᵐ[μ] fun x => outer (u x) (v x)) :
    outerProductLp μ m n p q r 𝕜 = B := by
  unfold outerProductLp
  split
  · rename_i h
    exact ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v =>
      Lp.ext ((h.choose_spec u v).trans (hB u v).symm)
  · rename_i h
    exact False.elim (h ⟨B, hB⟩)

/-- For Hölder exponents this map is the Hölder lift of the outer product. -/
theorem outerProductLp_eq_holderL [ENNReal.HolderTriple p q r] :
    outerProductLp μ m n p q r 𝕜 = (outerCLM (m := m) (n := n) 𝕜).holderL μ p q r :=
  outerProductLp_eq_of_represents fun u v => (outerCLM 𝕜).coeFn_holder (r := r) u v

theorem coeFn_outerProductLp (h : p⁻¹ + q⁻¹ = r⁻¹)
    (u : Lp (V m 𝕜) p μ) (v : Lp (V n 𝕜) q μ) :
    outerProductLp μ m n p q r 𝕜 u v =ᵐ[μ] fun x => outer (u x) (v x) := by
  have : ENNReal.HolderTriple p q r := ⟨h⟩
  rw [outerProductLp_eq_holderL]
  exact (outerCLM 𝕜).coeFn_holder (r := r) u v

end OAI.Analysis.VectorCalculus

end
