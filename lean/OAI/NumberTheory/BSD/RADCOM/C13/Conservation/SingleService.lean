module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Fiber

/-!
# Conservation service for single constraints

Assume a quaternionic pairing identity for the given rank Gram data.
This identity will itself be provided by the service for pairings, with
actual rank Gram forms from test pencils.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Sheet
open scoped RealInnerProductSpace

variable {T : Tower} {W : Coh}
variable {d : ℕ} (M : Marks d) (A H B : Pen T W.C)

/-- Formula on reference-only cross terms from quaternionic pairing. -/
def Pairing (ta tw : ℚ) (Gm : (HMat ℕ → W.G.Cut) → HMat ℕ → HMat ℕ) : Prop :=
  ∀ ⦃X X'⦄, Lift A H B X X' →
    ∀ ⦃a w : Fin d → ℚ⦄, (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ y ∈ M.markers, ∀ z ∈ M.markers, ∀ i j,
      q (B.cutDeg X') (M.diag a w)
        ((QMat.unitRow y).cross (QMat.unitRow (M.mu i j)))
        ((QMat.unitRow z).cross (QMat.unitRow (M.vr i))) =
          ⟪qb j, Gm X (M.diag a w) y z⟫

class SingleService : Prop where
  primary {T : Tower} [T.Laws] {W : Coh}
      [W.Strict] [W.Metric] [W.TensorCompat] [W.Linear KB]
      {d : ℕ} {M : Marks d} {A H B : Pen T W.C} {ta tw Q Gm ν X X'} :
    Base M A H B ta tw Q → Pairing M A H B ta tw Gm →
    Calibrated M A H B ta tw Gm ν X X' →
    Amp.Primary M B ta tw X'

end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
