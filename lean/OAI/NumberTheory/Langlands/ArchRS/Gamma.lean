module

public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.LocalChar.Gamma
public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.BasicTop
import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense

/-!
# The archimedean gamma factor for pairs

For a pair of principal series, or quotients of such, we use a gamma
factor given by the product of Tate gamma factors of pairs of inducing
characters. This file is for the definitions only, using a choice of
principal series.

See `ArchRS.Independent` for a statement that this is independent of choice
(and description of the choice).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArchRS

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

/-- Product of gamma factors twisted by a character. Uses `stdCharacter`. -/
def twistGamma (χ : Fin n → LocalChar K) (a : LocalChar K) : MerUnits :=
  ∏ i, (χ i * a).gamma (stdCharacter K)

/-- Product gamma factor, using `stdCharacter`. -/
def rawGamma (χ : Fin n → LocalChar K) (τ : Fin m → LocalChar K) : MerUnits :=
  ∏ i, ∏ j, (χ i * τ j).gamma (stdCharacter K)

theorem rawGamma_comm (χ : Fin n → LocalChar K) (τ : Fin m → LocalChar K) :
    rawGamma χ τ = rawGamma τ χ := by
  unfold rawGamma
  rw [Finset.prod_comm]
  simp only [mul_comm (χ _) (τ _)]

theorem rawGamma_twist (χ : Fin n → LocalChar K) (τ : Fin m → LocalChar K) :
    rawGamma χ τ = ∏ j, twistGamma χ (τ j) :=
  Finset.prod_comm

variable [IsArch K]

/-- A choice of inducing characters of some principal series with a
dense smooth intertwiner to `π`, if such exists. -/
@[no_expose] def rawData (π : HilbRep (MGL n K)) : Fin n → LocalChar K :=
  Classical.epsilon fun χ => (Arch.principal χ).SmoothTo π

/-- Local gamma factor for a unitary irreducible pair. -/
def pairGamma (π : HilbDual (MGL n K)) (τ : HilbDual (MGL m K)) : MerUnits :=
  rawGamma (rawData π.rep) (rawData τ.rep)

theorem pairGamma_comm (π : HilbDual (MGL n K)) (τ : HilbDual (MGL m K)) :
    pairGamma π τ = pairGamma τ π :=
  rawGamma_comm _ _

end OAI.NumberTheory.Langlands.ArchRS
