module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Profiles
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral.Count

/-!
# Linearized closed return and spectral counts

`ProfileClass.N` and `Nplus` count eigenvalues of the monodromy on the
complexification, with algebraic multiplicity. We don't fix a preferred
pose or return: if a count is possible we take an arbitrary such count.
Lemma 7.3 validates this (finiteness, existence and independence).
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

def closedReturn (D : ℝ) (g : O3) (x : E) : E :=
  rotate g⁻¹ (F D x)

def monodromy (y : E) (D : ℝ) (g : O3) : E →L[ℝ] E :=
  fderiv ℝ (closedReturn D g) y

namespace ProfileClass
variable (P : ProfileClass)

def spectralCount (k : Spectral.Cut) : ℕ :=
  Classical.epsilon fun n => ∃ y ∈ P.poses, ∃ D g, Returns y D g ∧
    Spectral.count (monodromy y D g) k = n

/-- Count with modulus at least one. -/
def N : ℕ := P.spectralCount .all

/-- Count with modulus greater than one. -/
def Nplus : ℕ := P.spectralCount .plus

/-- The `q = 0` case. -/
def Stable : Prop := P.N = 4 + P.b

end ProfileClass

/-!
## Stable returning profiles (Paper V Theorem 1.5)

See also `BasinTheory` (e.g., analytic submersion and codimension) and
`SpectrumTheory` (the counts indeed finite and count the eigenvalues
with multiplicity, independent of pose and return).
-/

open Set

/-- Transverse rank (natural subtraction; we have N ≥ Nplus + b ≥ 4 + b). -/
def ProfileClass.transverseRank (P : ProfileClass) : ℕ :=
  P.N - P.b

def movingMinimal : Set ProfileClass :=
  {P | P.Moving ∧ P.transverseRank = 4}

/-- Basin at viscosity ν, i.e. unit-viscosity membership after dividing by ν. -/
def ProfileClass.basinAt (P : ProfileClass) (ν : ℝ) : Set H :=
  {f | ν⁻¹ • f ∈ P.basin}

structure StableReturningProfiles : Prop where
  countable : movingMinimal.Countable
  infinite : movingMinimal.Infinite
  bounds (P : ProfileClass) : 4 ≤ P.Nplus ∧ P.Nplus + P.b ≤ P.N
  minimal (P : ProfileClass) : P.transverseRank = 4 ↔ P.Stable
  counts {P} : P ∈ movingMinimal → P.Nplus = 4 ∧ P.N = 8
  basins {P : ProfileClass} {ν : ℝ} :
    P.Stable → 0 < ν → (P.basinAt ν).Nonempty ∧ IsOpen (P.basinAt ν)
  disjoint {P Q : ProfileClass} : P ≠ Q → ∀ ν, Disjoint (P.basinAt ν) (Q.basinAt ν)
  /-- A sequence with minimum norm at least k (and gaps). -/
  escapes : ∃ p : ℕ → ProfileClass, Function.Injective p ∧
    ∀ k, p k ∈ movingMinimal ∧
      ∃ m : ℝ, k ≤ m ∧ IsLeast (norm '' (p k).poses) m ∧
        ∀ i < k, ∀ y ∈ (p i).poses, ‖y‖ + k ≤ m

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
