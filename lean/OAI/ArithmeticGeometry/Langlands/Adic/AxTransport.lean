module

public import OAI.ArithmeticGeometry.Langlands.Adic.SharpClose
public import OAI.ArithmeticGeometry.Langlands.FF.B.Galois

/-!
# Transporting tilt motions to annular periods

Interface to the annular Ax argument.
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Adic

open NumberTheory.Langlands

open FF

/-- Given accuracy H desired in comparing the y- and g-images, require
invariance to accuracy K H on the unit circle, and motion precision
D dominating log degree plus K H². Normalize the element at two
radii strictly bracketing one (K may depend on their distances to one). -/
class AxTransport [Theory] : Prop where
  compare (p : ℕ) [Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ (H m : ℕ) {D : ℝ}, (m + K * (H : ℝ) ^ 2 ≤ D) →
    ∀ (y : Tilt p (Cp p) →+* Tilt p (Cp p)) (hy : ∀ x, ‖y x‖ = ‖x‖)
      (g : Gp p), SharpClose y g D →
    ∀ (M : IntermediateField ℚ_[p] (QpBar p)) [FiniteDimensional ℚ_[p] M],
      Module.finrank ℚ_[p] M ≤ p ^ m →
    ∀ (I : Region), 1 - δ ∈ I → 1 + δ ∈ I → ∀ (x : Bt p (Cp p) I),
      B.gauss (1 - δ) x ≤ 1 → B.gauss (1 + δ) x ≤ 1 →
      (∀ i ∈ M.fixingSubgroup, B.gauss 1 (i • x - x) ≤ pRad p (K * H)) →
      B.gauss 1 (B.map p I y (fun z => (hy z).le) x - g • x) ≤ pRad p H

end OAI.ArithmeticGeometry.Langlands.Adic
