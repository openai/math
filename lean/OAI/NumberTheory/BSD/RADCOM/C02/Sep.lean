module
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open Real

/-- Linear action on `k` blocks of `D` coordinates over ℚ. -/
abbrev Mixer (k D : ℕ) := ((Fin k × Fin D) → ℚ) ≃ₗ[ℚ] ((Fin k × Fin D) → ℚ)

/-- One of the matrix tests. -/
structure Test (D : ℕ) where
  k : ℕ
  [ne : NeZero k]
  le : k ≤ D
  g : Mixer k D

attribute [instance] Test.ne

/-- Separation request. -/
structure Request where
  /-- Tolerance is 1/(p+1). -/
  p : ℕ
  D : ℕ
  ge : 2 ≤ D
  tests : Fin 3 → Test D

instance (r : Request) : NeZero r.D := ⟨by have := r.ge; omega⟩

abbrev eps (p : ℕ) : ℝ := 1 / (p + 1)

def fee (D k : ℕ) : ℝ := 9 * √(log k / log D)

/-- Transposition on two indices of equal size. -/
def transpose (D : ℕ) : Mixer D D where
  toFun v ij := v ij.swap
  invFun v ij := v ij.swap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Numerical inequalities for the displacement of repeats of a flag
in the separating property, in metric stages. -/
structure Meets (r : Request) (displ : ∀ k : ℕ, [NeZero k] → Mixer k r.D → ℝ) : Prop where
  upper (i) : displ (r.tests i).k (r.tests i).g ≤ eps r.p + fee r.D (r.tests i).k
  lower : 0.02 ≤ displ r.D (transpose r.D)

end OAI.NumberTheory.BSD.RADCOM.Sep
