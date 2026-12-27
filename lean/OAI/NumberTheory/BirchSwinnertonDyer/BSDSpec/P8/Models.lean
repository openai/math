module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Sel

/-!
# Artin twists: algebraic models, conjugation, Selmer readings

Supplements `Artin`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8

open CategoryTheory BSDSpec.Abelian

namespace Models

open scoped TensorProduct

/-- Algebraic numbers in ℂ. -/
abbrev k : Type := algebraicClosure ℚ ℂ

/-- Can take ℂ itself as the algebraic closure of ℚ_ℓ, with k acting
by the inclusion; this realizes all choices. -/
def Realizations : Prop :=
  ∀ ℓ : Nat.Primes,
    Nonempty (k →+* AlgebraicClosure ℚ_[ℓ]) ∧
    ∀ i : k →+* AlgebraicClosure ℚ_[ℓ],
      ∃ (_ : Algebra ℚ_[ℓ] ℂ) (j : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] ℂ),
        ∀ x, j (i x) = algebraMap k ℂ x

variable {K : Type} [Field K]

abbrev Coeff₀ (A : Points K) := k ⊗[ℤ] End A

def includeCoeff (A : Points K) : Coeff₀ A →ₐ[ℤ] A.Coeff :=
  Algebra.TensorProduct.map (algebraMap k ℂ).toIntAlgHom (.id _ _)

def conjugate (A : Points K) (σ : ℂ ≃+* ℂ) : A.Coeff →ₐ[ℤ] A.Coeff :=
  Algebra.TensorProduct.map (σ : ℂ →+* ℂ).toIntAlgHom (.id _ _)

def ModelsCoeff {A : Points K} (e : A.Coeff) (e₀ : Coeff₀ A) : Prop :=
  IsIdempotentElem e₀ ∧ IsConj e (includeCoeff A e₀)

variable {G : Type} [Group G]
variable {T : Type} [AddCommGroup T] [Module ℂ T]

-- The same definition appears in `OAI/NumberTheory/BirchSwinnertonDyer/RepBasic.lean`.
def extendRep {V : Type} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) : Representation ℂ G (ℂ ⊗[k] V) where
  toFun g := (ρ g).baseChange ℂ
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' _ _ := by rw [map_mul, LinearMap.baseChange_mul]

def ModelsRep (τ : Representation ℂ G T) {V : Type} [AddCommGroup V] [Module k V]
    (τ₀ : Representation k G V) : Prop :=
  FiniteDimensional k V ∧ Nonempty (Representation.Equiv τ (extendRep τ₀))

variable {F : Type} [Field F] [Algebra K F]
variable [NumberField K]

structure Projector (A : Points K) (e : A.Coeff) : Prop where
  coeff : ∃ e₀, ModelsCoeff e e₀
  coeff_unique (a b) : ModelsCoeff e a → ModelsCoeff e b → IsConj a b
  -- also for the covariant product
  algebraic (D) : IsProj A e D → ∀ v n, IsAlgebraic ℚ ((D v).coeff n)
  models (e₀) : ModelsCoeff e e₀ →
    projRank A (includeCoeff A e₀) = projRank A e ∧
    ∀ D, IsProj A e D → IsProj A (includeCoeff A e₀) D

structure Twist (A : Points K) (e : A.Coeff) (τ : Representation ℂ Gal(F/K) T) : Prop where
  -- as for the projector, existence and uniqueness
  rep : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V)
    (τ₀ : Representation k Gal(F/K) V), ModelsRep τ τ₀
  rep_unique {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : Representation k Gal(F/K) V) (b : Representation k Gal(F/K) W) :
    ModelsRep τ a → ModelsRep τ b → Nonempty (Representation.Equiv a b)

  -- local factors are algebraic; same product and multiplicity computed on the models
  algebraic (D) : IsArtin A e τ D → ∀ v n, IsAlgebraic ℚ ((D v).coeff n)
  models {V : Type} [AddCommGroup V] [Module k V]
    (e₀) (τ₀ : Representation k Gal(F/K) V) :
    ModelsCoeff e e₀ → ModelsRep τ τ₀ →
      multiplicity A (includeCoeff A e₀) (extendRep τ₀) = multiplicity A e τ ∧
      ∀ D, IsArtin A e τ D → IsArtin A (includeCoeff A e₀) (extendRep τ₀) D

  -- simultaneous conjugation
  conjugates (σ : ℂ ≃+* ℂ) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (τ' : Representation ℂ Gal(F/K) V),
      ∀ g, τ'.character g = σ (τ.character g)
  symmetry (σ : ℂ ≃+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ' : Representation ℂ Gal(F/K) V) :
    (∀ g, τ'.character g = σ (τ.character g)) →
      multiplicity A (conjugate A σ e) τ' = multiplicity A e τ ∧
      ∀ D, IsArtin A e τ D →
        IsArtin A (conjugate A σ e) τ' (fun v => (D v).map (σ : ℂ →+* ℂ))

/-! ## The integral limit used for the Selmer interpretation -/

variable (A : Points K) (C : Completions K) (ℓ : Nat.Primes)

/-- Underlying action associated to semilinear data. -/
def onPoints (i : K →+* K) (f : A.bc i ⟶ A) : A.rational →ₗ[ℤ] A.rational :=
  ((f.app _).comp (A.map i (by ext; simp))).toIntLinearMap

abbrev Level (n : ℕ) := Sel A C (A.ntors (ℓ.val ^ n))
abbrev Limit := ℤ_[ℓ] ⊗[ℤ] A.rational

def Compatible (y : ∀ n, Level A C ℓ n) : Prop :=
  ∀ n (f : Level A C ℓ (n+1) →+ Level A C ℓ n),
    Sel.MapsBase (ℓ.val • 𝟙 A) f → f (y (n+1)) = y n

structure System : Type where
  proj (n : ℕ) : Limit A ℓ →+ Level A C ℓ n
  killed (n) (y : Level A C ℓ n) : ℓ.val ^ n • y = 0
  scalar (n) (a : ℤ_[ℓ]) (x) :
    proj n (a • x) = (PadicInt.toZModPow n a).val • proj n x
  kummer (n) (x) (y) : y = proj n (1 ⊗ₜ x) ↔
    ∃ t : A.geom, ℓ.val ^ n • t = A.map (algebraMap _ _) rfl x ∧
      ∃ hz hm, y = Sel.cl _ (fun g => A.act g t - t) hz hm

  transition (n) :
    ∃! f : Level A C ℓ (n+1) →+ Level A C ℓ n, Sel.MapsBase (ℓ.val • 𝟙 A) f
  compatible (x) : Compatible A C ℓ (fun n => proj n x)
  limit (y) : Compatible A C ℓ y → ∃! x, ∀ n, proj n x = y n

  actions (i : K →+* K) (f : A.bc i ⟶ A) (n) :
    ∃! u : Level A C ℓ n →+ Level A C ℓ n, Sel.Maps i f u
  naturality (i : K →+* K) (f : A.bc i ⟶ A) (n) (u : Level A C ℓ n →+ Level A C ℓ n) :
    Sel.Maps i f u →
    ∀ x, proj n ((onPoints A i f).baseChange ℤ_[ℓ] x) = u (proj n x)

end Models

open Models in
structure Models : Prop where
  projectors {K : Type} [Field K] [NumberField K] (A : Points K) (e : A.Coeff) :
    A.IsAV → IsIdempotentElem e → Projector A e
  twists {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (A : Points K) (e : A.Coeff) {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ Gal(F/K) T) : A.IsAV → IsIdempotentElem e → Twist A e τ
  realizations : Realizations
  sel {K : Type} [Field K] [NumberField K] (A : Points K) (C : Completions K) (ℓ : Nat.Primes) :
    A.IsAV → Nonempty (Models.System A C ℓ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
