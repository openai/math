module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# A qualitative separation criterion on amplified real and local coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open Matrix Filter

variable {p : ℕ} [Fact p.Prime] {I J : Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Mink (x : Matrix I J ℝ) (π : Matrix J I ℤ_[p]) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (j : A → I),
    (∃ B : Matrix J A ℝ, B * x.submatrix j id = 1) ∧
    ∃ C : ℕ, 0 < C ∧ ∀ᶠ z : ℝ in atTop, ∀ h : ℕ, z^C ≤ (p : ℝ)^h →
      ∃ t : Matrix A A ℤ, t.det ≠ 0 ∧
        (∀ i k, |(t i k : ℝ)| ≤ (p : ℝ)^h / z) ∧
        (∀ i k, |(t.map (Int.cast : ℤ → ℝ) * x.submatrix j id) i k| ≤ z^C) ∧
        (∃ U : Matrix A J ℤ_[p], ∀ i k,
          (p : ℤ_[p])^h ∣
            (t.map (Int.cast : ℤ → ℤ_[p]) * (1 : Matrix I I ℤ_[p]).submatrix j id) i k - (U * π) i k)

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
