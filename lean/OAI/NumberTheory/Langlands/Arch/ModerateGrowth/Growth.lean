module

public import OAI.NumberTheory.Langlands.HilbRep.Vector
public import OAI.NumberTheory.Langlands.MGL.Height
public import OAI.LieTheory.Langlands.Lie

/-!
# Moderate growth of archimedean GL representations (interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Arch

open MGL

/-- Polynomial growth bounds for Hilbert representations, no unitarity assumed. -/
class ModerateGrowth : Prop where
  /-- Operator norm bound. -/
  op {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (π : HilbRep (MGL n K)) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ g, ‖π.ρ g‖ ≤ C * localHeight g ^ d
  /-- Coefficient bound with any fixed continuous linear functional on smooth vectors.
  The degree bound does not depend on `v`. -/
  coeff_bound {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
      (π : HilbRep (MGL n K)) (T : π.Smooth →L[ℂ] ℂ) :
    ∃ (d : ℕ) (C : ℝ) (p : Seminorm ℂ π.Smooth), 0 ≤ C ∧ Continuous p ∧
      ∀ g v, ‖T (π.sρ g v)‖ ≤ (C * p v) * localHeight g ^ d

lemma ModerateGrowth.coeff [ModerateGrowth]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
    (π : HilbRep (MGL n K)) (T : π.Smooth →L[ℂ] ℂ) :
    ∃ d : ℕ, ∀ v, ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖T (π.sρ g v)‖ ≤ C * localHeight g ^ d := by
  obtain ⟨d,C,p,hC,-,h⟩ := ModerateGrowth.coeff_bound π T
  exact ⟨d, fun v => ⟨_, mul_nonneg hC (apply_nonneg p v), fun g => h g v⟩⟩

end OAI.NumberTheory.Langlands.Arch
