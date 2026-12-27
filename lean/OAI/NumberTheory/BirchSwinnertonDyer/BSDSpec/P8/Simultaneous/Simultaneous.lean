module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Twist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.StatementsDensity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Simultaneous
open Abelian Module Filter
open Nat (Primes)

variable {F : Type} [Field F] [NumberField F]

/-- Nonvanishing of twists (characters from an intermediate field M). -/
def Nonvanishing (A : Points F)
    (M : IntermediateField F (AlgebraicClosure F)) [IsGalois F M] : Prop :=
  ∀ ψ : Gal(M/F) →* ℂ, ψ ≠ 1 →
    let χ : Galois F →* ℂ := ψ.comp (AlgEquiv.restrictNormalHom M)
    A.TwistOk χ ∧ A.twistValue χ ≠ 0

/-- No new points; no ℓ-power torsion in Sha. -/
def Unmoved (A : Points F) (ℓ : Primes)
    (M : Type) [Field M] [NumberField M] [Algebra F M] : Prop :=
  Function.Bijective (A.map (algebraMap F M) rfl : A.rational → A.pts M) ∧
  Nonempty (Completions M) ∧
  ∀ C, ∀ x : Sel (A.over M) C ⊤, ∀ k : ℕ, ℓ.val ^ k • x = 0 → x = 0

/-- Stability and nonvanishing in all the ℓ-power-degree layers,
after composing with the field of definition.
Quantify over embeddings through which to make the compositum.
Here `ℓ`, `q` are the degree prime and conductor prime, respectively. -/
def Persists (A : Points F) (ℓ q : Primes) : Prop :=
  ∀ k : ℕ,
    let n := ℓ.val ^ k
    let L := Conductor.K q n
    n ∣ q.val - 1 →
    finrank ℚ L = n ∧
    Nonempty (L →ₐ[ℚ] AlgebraicClosure F) ∧
    ∀ j : L →ₐ[ℚ] AlgebraicClosure F,
      let M := IntermediateField.adjoin F (Set.range j)
      ∃ (_ : NumberField M) (_ : IsGalois F M),
        finrank F M = n ∧ Unmoved A ℓ M ∧ Nonvanishing A M

def progression (ℓ : Primes) : Set Primes :=
  {q | ℓ.val ∣ q.val - 1}

def split (H : IntermediateField ℚ (AlgebraicClosure ℚ)) : Set Primes :=
  {q | ∀ σ, ArithFrob q σ → ∀ x ∈ H, σ x = x}

def Abundant (g r : ℕ) (S : Primes → Set Primes) : Prop :=
  (∀ᶠ ℓ in cofinite,
    S ℓ ⊆ progression ℓ ∧ IsChebotarev (S ℓ) ∧
    ∃ d ∈ Set.Ioc (0 : ℝ) 1,
      HasConditionalDensity (progression ℓ) (S ℓ) d ∧
      1 - (r : ℝ) / ℓ.val ≤ Nat.choose (4 * g) (2 * g) * d) ∧
  ∀ J : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ J →
    ∃ H ≥ J, FiniteDimensional ℚ H ∧ IsGalois ℚ H ∧
    ∃ c : ℝ, ∀ᶠ ℓ in cofinite,
      ∃ d ∈ Set.Ioc (0 : ℝ) 1,
        HasConditionalDensity (progression ℓ ∩ split H) (S ℓ) d ∧
        1 - c / ℓ.val ≤ d

def Theorem : Prop :=
  (∀ q, ∃ σ, ArithFrob q σ) ∧
  ∀ (ι : Type) [Fintype ι]
    (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (A : ∀ i, Points (K i)), (∀ i, (A i).IsAV) →
    (∀ i d, Nonempty ((A i).LieBasis d) ↔ d = (A i).dim) ∧
    ∃ S, Abundant (∑ i, finrank ℚ (K i) * (A i).dim) (8 * ∑ i, (A i).rank) S ∧
    ∀ᶠ ℓ in cofinite, ∀ q ∈ S ℓ, ∀ i, Persists (A i) ℓ q

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.Simultaneous
