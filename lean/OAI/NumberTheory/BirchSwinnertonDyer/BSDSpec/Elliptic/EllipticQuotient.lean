module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Elliptic.Elliptic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
set_option autoImplicit false

namespace BSDSpec.Elliptic

/-- The arithmetic side of the leading coefficient formula,
for an everywhere minimal equation E and given basis and period. -/
def arithmeticValue (E : WeierstrassCurve ℚ) {r : ℕ} (P : Fin r → MW E) (Ω : ℝ) : ℝ :=
  Ω * regulator E P * Nat.card (Sha E) / (Nat.card (torsion E) : ℝ)^2 *
    (∏ᶠ p, tamagawa E p : ℕ)

/-- Entire continuation from the half-plane of absolute convergence. -/
def EntireL (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3/2 < s.re → L s = E.LSeries s

structure QuotientValue : Prop where
  /-- Summability, existence of minimal form by variable change,
  invariance, entire continuation. -/
  coverage (E : WeierstrassCurve ℚ) : E.IsElliptic →
    (∀ s : ℂ, 3/2 < s.re → LSeriesSummable ((↑) ∘ E.LFunction) s) ∧
    (∃ c : WeierstrassCurve.VariableChange ℚ, Minimal (c • E)) ∧
    (∀ (c : WeierstrassCurve.VariableChange ℚ) (s : ℂ), 3/2 < s.re →
      E.LSeries s = (c • E).LSeries s) ∧
    (∃ L, EntireL E L)
  /-- Well-definedness and positivity of arithmetic constant. -/
  arithmetic (E : WeierstrassCurve ℚ) : E.IsElliptic → Minimal E →
    Arithmetic E ∧
      ∃ b : ℝ, 0 < b ∧ ∀ (r : ℕ) (P : Fin r → MW E) (Ω : ℝ),
        IsBasis E P → IsPeriod E Ω → arithmeticValue E P Ω = b
  /-- For rank-balanced powers, removable at one with arithmetic value. -/
  value (ι : Type) [Fintype ι] (E : ι → WeierstrassCurve ℚ)
      (r : ι → ℕ) (P : ∀ i, Fin (r i) → MW (E i)) (Ω : ι → ℝ)
      (L : ι → ℂ → ℂ) (n : ι → ℤ) :
    (∀ i, (E i).IsElliptic) → (∀ i, Minimal (E i)) →
    (∀ i, IsBasis (E i) (P i)) → (∀ i, IsPeriod (E i) (Ω i)) →
    (∀ i, EntireL (E i) (L i)) → ∑ i, (r i : ℤ) * n i = 0 →
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f 1 ≠ 0 ∧
        f 1 = ∏ i, (arithmeticValue (E i) (P i) (Ω i) : ℂ) ^ n i ∧
        ∀ᶠ s in 𝓝[≠] (1:ℂ), (∀ i, L i s ≠ 0) ∧ ∏ i, (L i s) ^ n i = f s

end BSDSpec.Elliptic

end OAI.NumberTheory.BirchSwinnertonDyer
