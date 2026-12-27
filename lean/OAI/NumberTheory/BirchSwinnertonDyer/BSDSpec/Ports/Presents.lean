module
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Presentation predicate
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSDSpec.Ports

/-- Presentation of `Y` as cokernel of a map `M ⟶ ⨁ v, L v`. -/
def Presents {Δ : Type*} [Category* Δ] [Preadditive Δ]
    {V : Type*} [Fintype V] {L : V → Δ} {M Y : Δ}
    (read : ∀ v, M ⟶ L v) (π : ∀ v, L v ⟶ Y) : Prop :=
  ∑ v, read v ≫ π v = 0 ∧ ∀ {U : Δ} (g : ∀ v, L v ⟶ U),
    ∑ v, read v ≫ g v = 0 → ∃! h : Y ⟶ U, ∀ v, π v ≫ h = g v

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
