module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8.ArtinTwists
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import Mathlib.GroupTheory.SemidirectProduct


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
namespace Affine

open Abelian IntermediateField

/- Setup as in `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P8/Affine/Group.lean`. -/

section

open Multiplicative

variable (k : Type) [Field k]

/-- Multiplication by units. -/
def action : kˣ →* MulAut (Multiplicative k) where
  toFun d :=
    { toFun := fun x => ofAdd (d * x.toAdd)
      invFun := fun x => ofAdd (↑d⁻¹ * x.toAdd)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_mul' := by intros; simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' := by intro a b; ext x; simp [mul_assoc]

abbrev Γ := Multiplicative k ⋊[action k] kˣ

variable {k} {G : Type} [Group G] (e : G ≃* Γ k)

def translation : Multiplicative k →* G :=
  e.symm.toMonoidHom.comp SemidirectProduct.inl

def scaling : kˣ →* G :=
  e.symm.toMonoidHom.comp SemidirectProduct.inr

abbrev U : Subgroup G := (translation e).range
abbrev D : Subgroup G := (scaling e).range

end

variable {K F : Type} [Field K] [NumberField K]
variable [Field F] [NumberField F] [Algebra K F]

variable (F) in
/-- `A(F)` contains n copies of the regular representation, integrally.
(Independence over ℤ implies independence modulo torsion.) -/
def Orbits (A : Points K) (n : ℕ) : Prop :=
  ∃ P : Fin n × Gal(F/K) → A.pts F,
    LinearIndependent ℤ P ∧
    ∀ (g : Gal(F/K)) i h,
      A.map g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap (P (i, h)) = P (i, g * h)

variable {k : Type} [Field k] [Finite k]
variable (A : Points K) (e : Gal(F/K) ≃* Γ k)

abbrev M := fixedField (U e)
abbrev N := fixedField (D e)
abbrev toM := A.over (M e)
abbrev toN := A.over (N e)

def line (χ : U e →* ℂ) : Representation ℂ Gal(F/M e) ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp
    (χ.comp (subgroupEquivAlgEquiv (U e)).symm.toMonoidHom)

/-- The indicated twist over M. -/
def IsTwist (χ : U e →* ℂ) (T : EulerProduct (M e)) : Prop :=
  IsArtin (toM A e) 1 (line e χ) T

local notation "X" => toM A e
local notation "Y" => toN A e

structure Comparison : Prop where
  -- Setup
  avM : (X).IsAV
  avN : (Y).IsAV
  restrict : ∃ π : Galois (M e) →* Gal(F/M e), Restriction π
  nontrivial : ∃ χ : U e →* ℂ, χ ≠ 1
  nonreal (χ : U e →* ℂ) : Odd (Nat.card k) → χ ≠ 1 → ∃ x, (χ x).im ≠ 0
  existsUnique (χ) : ∃! T, IsTwist A e χ T
  converges (χ T) : IsTwist A e χ T → T.Converges
  -- Growth
  rank : A.rank ≤ (Y).rank
  bound (n) : Orbits F A n → A.rank + n * (Nat.card k - 1) ≤ (Y).rank
  -- Induction identities
  quotient (χ T) : χ ≠ 1 → IsTwist A e χ T →
    ∀ s : ℂ, 3 / 2 < s.re → T.L s = (Y).euler.L s / A.euler.L s
  leading (χ T) : χ ≠ 1 → IsTwist A e χ T →
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
      T.HasLeading ((Y).rank - A.rank) c ∧ (X).euler.HasLeading (X).rank d ∧
      c / d = (Y).B / (A.B * (X).B)

/-- Positive leading coefficient (after absolute comparison). -/
def Positive : Prop :=
  ∀ χ T, χ ≠ 1 → IsTwist A e χ T →
    T.HasLeading ((Y).rank - A.rank) (Complex.ofReal ((Y).B / A.B))

/-- Existence of independent orbits, and consequence for arbitrary representations. -/
structure Growth : Prop where
  unbounded {L : Type} [Field L] [NumberField L]
    (B : Points L) (G : Type) [Group G] [Finite G] (n : ℕ) :
    B.IsAV → 0 < B.dim → 1 ≤ n →
      ∃ (K F : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K)
        (_ : Field F) (_ : NumberField F) (_ : Algebra K F) (_ : IsGalois K F),
        Nonempty (Gal(F/K) ≃* G) ∧ (B.over K).IsAV ∧ Orbits F (B.over K) n
  lower {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] (A : Points K) (n : ℕ)
    {T : Type} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (τ : Representation ℂ Gal(F/K) T) :
    A.IsAV → Orbits F A n → n * Module.finrank ℂ T ≤ multiplicity A 1 τ

structure Relative : Prop where
  ordinary {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → Footing A ∧ Stable A ∧ ∃ c : ℝ, 0 < c ∧ A.euler.HasLeading A.rank c
  points {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] (A : Points K) : A.IsAV → Module.Finite ℤ (A.pts F)
  comparison :
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra K F] [IsGalois K F]
      {k : Type} [Field k] [Finite k]
      (A : Points K) (e : Gal(F/K) ≃* Γ k), A.IsAV → Comparison A e

def Absolute : Prop :=
  ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F]
    {k : Type} [Field k] [Finite k]
    (A : Points K) (e : Gal(F/K) ≃* Γ k), A.IsAV → Positive A e

end Affine
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P8
