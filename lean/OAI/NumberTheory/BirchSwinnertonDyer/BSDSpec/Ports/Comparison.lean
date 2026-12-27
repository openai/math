module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Service
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory InnerProductSpace Real Metric
open scoped Topology ENNReal

namespace BSDSpec.Ports

open Abelian

/-- Allowable puncture sets for an abelian variety over ℚ.
That is, guarded and the coefficient eligible. -/
def Pantry.allowed {M} (P : Pantry M) (A : Points ℚ) (ha : A.IsAV) (S : Finset Nat.Primes) :
    Prop := Guard S ∧ P.ready S A (P.av ha)

/-- Euler comparison of determinant potentials.

For all these cases and every allowed puncture set:

* Absolute convergence.
* The restored potential (including factor 1/2) fits the Euler L-function.
* The raw potential, after halving, fits the Euler L-function with
  punctured primes omitted.
* One-prime change formula and moving-disk decay.
* For an abelian variety, at center (after restoration) recover the
  rank and log arithmetic constant. Also projected rank for summand.

`Fitting` includes uniqueness and the harmonic representative assertion.
Thus e.g. the potential after restoration is independent of system
and puncture set (for systems meeting this specification and
comparing the same input, e.g. a fixed abelian variety with projector). As usual
this is up to equality a.e. -/
structure Comparison (X : Machine) (P : Pantry X.M) (C : Compass X.M) : Prop where
  fitting : Fitting
  footing (A : Points ℚ) : A.IsAV → Footing A
  projection (A : Points ℚ) : A.IsAV →
    ∀ b : A.Coeff, IsIdempotentElem b → ProjectionOk A b
  av (A : Points ℚ) (ha : A.IsAV) (D) : IsEuler A D →
    Compares D (P.primary X A 1) (P.allowed A ha) (1/2)
  summand (A : Points ℚ) (ha : A.IsAV) (b : A.Coeff) (D) :
    IsIdempotentElem b → IsProj A b D →
    Compares D (P.primary X A b) (P.allowed A ha) (1/2)
  split : Compares tateEuler (P.primary X gm 1) Guard 0
  circle : Compares circleEuler (X.potential C.circle (eye _)) Guard 0
  central (A : Points ℚ) (ha : A.IsAV) (B : Arithmetic A) (D) :
    IsEuler A D → ∀ S, P.allowed A ha S →
    Central (restore D (P.primary X A 1 S) S) 0 (A.rank : ℝ) (log B.B)
  central_summand (A : Points ℚ) (ha : A.IsAV) (b : A.Coeff) (D) :
    IsIdempotentElem b → IsProj A b D → ∀ S, P.allowed A ha S →
    ∃ v, Central (restore D (P.primary X A b S) S) 0 (projRank A b : ℝ) v

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
