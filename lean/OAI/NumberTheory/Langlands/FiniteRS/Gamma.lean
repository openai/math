module

public import OAI.NumberTheory.Langlands.FiniteRS.Pivot
public import OAI.NumberTheory.Langlands.BZ.Blocks

/-!
# The nonarchimedean Rankin pair gamma factor

Our definition uses the local functional equation on generic irreducibles.
For arbitrary Langlands quotients we use their cuspidal support.
For theorems and proof see other files here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open BZ _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Gamma factor satisfies the pivot FE (constraint imposed if the first rank is at least the
second, both positive). -/
def HasPivotFE (ψ : AddCharacter K) (π τ : Irr K) (γ : MerUnits) : Prop :=
  ∀ [MeasurableSpace K] [BorelSpace K] {m d : ℕ} (_ : 0 < m)
    (hπ : π.rank = m+d) (hτ : τ.rank = m)
    {μ : Measure (MGL m K)} (_ : IsMeasure μ)
    {W} (_ : W ∈ Whittaker ψ (π.repAt hπ))
    {W'} (_ : W' ∈ Whittaker ψ⁻¹ (τ.repAt hτ))
    {Φ : (Fin m → K) → ℂ}, IsLocalSB Φ →
    dualZ ψ μ W W' (ψ.fourierVec Φ) =
      (MerUnits.const (τ.central (-1) ^ (π.rank - 1)) * γ).val * primalZ μ W W' Φ

/-- Gamma on generic pairs by the local FE. -/
def genericGamma (ψ : AddCharacter K) (π τ : Irr K) : MerUnits :=
  if π.rank * τ.rank = 0 then 1 else
    Classical.epsilon fun γ => HasPivotFE ψ π τ γ ∧ HasPivotFE ψ τ π γ

variable [IsUltrametricDist K]

/-- Nonarchimedean Rankin gamma factor. For nontrivial additive character `ψ`. -/
@[no_expose]
def pairGamma (ψ : AddCharacter K) (π τ : Irr K) : MerUnits :=
  genericGamma ψ (.ofSupport π.support) (.ofSupport τ.support)

theorem pairGamma_def (ψ : AddCharacter K) (π τ : Irr K) :
    pairGamma ψ π τ = genericGamma ψ (.ofSupport π.support) (.ofSupport τ.support) := by unfold pairGamma; rfl

theorem pairGamma_congr (ψ : AddCharacter K) {π τ π' τ' : Irr K}
    (hπ : π.support = π'.support) (hτ : τ.support = τ'.support) :
    pairGamma ψ π τ = pairGamma ψ π' τ' := by
  rw [pairGamma_def, pairGamma_def, hπ, hτ]

end OAI.NumberTheory.Langlands.FiniteRS
