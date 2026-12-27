module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import Mathlib.NumberTheory.Real.Irrational


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery

/-- The given polynomials through B (even at bad primes). -/
def Through (T U : Target) (B : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ B → T.P p = U.P p

structure Ambiguity : Prop where
  elliptic (T : Target) (hg : T.g = 1) (B j : ℕ) (hj : j ≤ 1) :
    ∃ U : ℕ → Target,
      (∀ i, Through T (U i) B ∧ (U i).g = 1 ∧ (U i).A.rank = j) ∧
      Pairwise fun i k =>
        ¬ (U i).A.Isogenous (U k).A ∧
        (j = 0 → Irrational ((U i).X.B / (U k).X.B))
  rank (T : Target) (B n : ℕ) :
    ∃ U, Through T U B ∧ U.A.rank = T.A.rank + n ∧ U.g = T.g + n
  volume (T : Target) (B : ℕ) (C : ℝ) :
    ∃ U V,
      Through T U B ∧ Through T V B ∧
      U.A.rank = T.A.rank ∧ V.A.rank = T.A.rank ∧ U.g = V.g ∧
      C < |Real.log U.X.B - Real.log V.X.B|

def PoleAmbiguity : Prop :=
  ∀ (T : Target) (B n : ℕ) (ε : ℝ), 0 < ε →
    ∃ U, Through T U B ∧ U.A.rank = T.A.rank ∧ U.g = T.g + n ∧
      ∃ z : Fin n → ℂ, Function.Injective z ∧
        ∀ i, ‖z i‖ < ε ∧ (z i).re = 0 ∧ 0 < (z i).im ∧
          z i ∉ T.poles ∧ z i ∈ U.poles ∧ 0 < U.m (z i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery
