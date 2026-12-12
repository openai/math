module

public import Mathlib

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

/-- Empty or positive entries with last entry ≥ 2. -/
def Admissible (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k

/-- Defining summand. Values of `m` are shifted up by one. -/
def mzvTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)

/-- Multiple zeta value. Used on admissible inputs. -/
def mzv (s : List ℕ) : ℝ := ∑' m, mzvTerm s m

/-- Encode 3 by `false` and 2 by `true`. -/
def digit (b : Bool) : ℕ := if b then 2 else 3

def digits (w : List Bool) : List ℕ := w.map digit

/-- Hoffman-word weight. -/
def weight (w : List Bool) : ℕ := (digits w).sum

/-- The Hoffman family, including weight zero. -/
def hoffman (w : List Bool) : ℂ := mzv (digits w)

variable (E : Type*) [Field E] [Algebra E ℂ]

/-- Span in a given weight. -/
def mzvSpace (n : ℕ) : Submodule E ℂ :=
  Submodule.span E {z | ∃ s, Admissible s ∧ s.sum = n ∧ (mzv s : ℂ) = z}

/-- E-algebra of multiple zeta values. -/
def mzvAlgebra : Subalgebra E ℂ :=
  Algebra.adjoin E {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}

/-- Hoffman words give a basis across all weights and in each weight separately,
with dimensions given by the coefficients of `1 / (1 - X² - X³)`. -/
def HoffmanBasisOver : Prop :=
  LinearIndependent E hoffman ∧
  (mzvAlgebra E).toSubmodule = Submodule.span E (Set.range hoffman) ∧
  ∀ n,
    mzvSpace E n = Submodule.span E (hoffman '' {w | weight w = n}) ∧
    (Module.finrank E (mzvSpace E n) : ℚ) =
      PowerSeries.coeff n
        ((1 - PowerSeries.X ^ 2 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹)

/-- Algebraic numbers as a subfield of the complex numbers. -/
local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- π and all odd zeta values ζ(3), ζ(5), … are algebraically independent. -/
theorem algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent ℚ̄ (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) := by
  sorry

theorem hoffman_basis_rat : HoffmanBasisOver ℚ := by
  sorry

theorem hoffman_basis_alg : HoffmanBasisOver ℚ̄ := by
  sorry

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
