module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box.BoxOps
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness criterion for the cube

This short file just states a hypothesis on operators. Rather than
manipulate determinants, the proof of CY-Free uses the existence of
these operators to vary the horizontal differential of the cube
without changing its finiteness or Euler characteristic.
`Coord.criterion` constructs these operators on the core band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP

variable {p : Nat.Primes} {R X Z : Type}
  [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
  [NormedAddCommGroup X] [NormedSpace ℚ_[p] X]
  [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]

/-- Operator criterion on Frobenius `f`, restriction `r`, γ-action
`g` and vertical differential `v` on the core band.
There is a "tail" operator `T`, invertible-direction in the sense
`Tv` commutes appropriately and `T = Kv = vK`; and a "negative"
projection `N` which separates the horizontal pieces modulo tail and
compact corrections. Compactness is ordinary compactness over ℚp;
we pose no compactness hypotheses at the Banach coefficient level.
-/
def Criterion (f r : X →L[ℚ_[p]] Z) (g : X →L[ℚ_[p]] X)
    (v : Box R X →L[R] Box R X) : Prop :=
  ∃ (T N : X →L[ℚ_[p]] X) (K : Box R X →L[R] Box R X),
    (∀ x, N (N x) = N x) ∧
    IsCompactOperator (fun x => N (g x) - g (N x)) ∧
    IsCompactOperator (fun x => r (N x)) ∧
    IsCompactOperator (fun x => f (x - T x - N x)) ∧
    (∀ x, K (v x) = Box.map p (.id _ _) T x) ∧
    (∀ x, v (K x) = Box.map p (.id _ _) T x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.CP
