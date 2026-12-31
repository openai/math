module

public import OAI.MeasureTheory.Langlands.ThinMesh
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Box energy law

For a compact group and a fixed compact Lie level, an interface for
(fc:flow:boxenergy) of P2. The constants may depend on the chosen
level. Also includes a summed version for nested meshes used in P2.
-/

@[expose] public section

namespace OAI.Analysis.Langlands.Energy

open MeasureTheory.Langlands NumberTheory.Langlands

open Set
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
         {G₀ : Type*} [Group G₀] [TopologicalSpace G₀]

/-- Profile equal to the constant `a ≥ 0` on an interval times a phase cell,
allowing intermediate thickness exactly at time endpoints. -/
structure IsBox (p : G →ₜ* G₀) (x ℓ a : ℝ) (s : Set G₀) (f : Profile G) : Prop where
  le (z) : f z ≤ a
  eq (z : TimeGroup G) : z.1.toAdd ∈ Ioo x (x+ℓ) → p z.2 ∈ s → f z = a
  support (z) : f z ≠ 0 → z.1.toAdd ∈ Icc x (x+ℓ) ∧ p z.2 ∈ s

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
         [IsCompactLie G₀] [MeasurableSpace G₀] [BorelSpace G₀]

/-- Box-energy estimates. -/
structure BoxLaw (E : Profile G → ℝ≥0∞) (p : G →ₜ* G₀) : Prop where
  regular {s x ℓ a f} : HasThinBoundary s → IsBox p x ℓ a s f → ℓ ≤ 1 →
    f.Jordan ∧ E f ≠ ⊤
  box (B γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃s x ℓ a f⦄,
    ThinBoundary s B γ → IsBox p x ℓ a s f → 0 < ℓ → ℓ ≤ 1 →
    (E f).toReal ≤ C * a ^ 2 * Real.exp x * ℓ * Real.log (2 / ℓ)
  mesh (M : ThinMesh G₀) (x ℓ a : ℝ) (pos : 0 < ℓ) (le : ℓ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (f : Fin (M.N n) → Profile G),
      (∀ i, IsBox p x ℓ a (M.cell n i) (f i)) →
      ∑ i, (E (f i)).toReal ≤ C * (n + 1)

end OAI.Analysis.Langlands.Energy
