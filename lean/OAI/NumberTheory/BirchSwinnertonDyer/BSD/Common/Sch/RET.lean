module

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Retro.Descent
public import OAI.NumberTheory.BirchSwinnertonDyer.Top

/-!
# Finite-cover Riemann existence for smooth schemes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD Common Plate
open scoped Analytic

namespace BSD.Common.Sch

variable {k : Type} [Field k] [IsAlgClosed k]

/-- Every finite topological cover comes from a finite étale cover.
For full faithfulness see `NatHom.IsEtCover.full` (`Full`). -/
theorem exists_etCover (X : Sch k) [Smooth X.scheme.hom] [IsSeparated X.scheme.hom]
    [QuasiCompact X.scheme.hom] (σ : k →+* ℂ) {T : Type} [TopologicalSpace T]
    (p : T → X.pt σ) (hp : IsFiniteCover p) :
    ∃ (Y : Sch k) (u : Y ⟶ X), u.IsEtCover ∧
      ∃ e : Y.pt σ ≃ₜ T, p ∘ e = u.app σ := by
  exact (Retro.model σ p hp).realize

end BSD.Common.Sch

end OAI.NumberTheory.BirchSwinnertonDyer
