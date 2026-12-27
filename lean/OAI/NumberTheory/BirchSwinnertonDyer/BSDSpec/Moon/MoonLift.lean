module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Euler
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak
public import Mathlib.FieldTheory.KrullTopology


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open AlgebraicGeometry CategoryTheory Trace
open Abelian

variable {X : Scheme.{0}} {k : Type} [Field k]
variable (η : Spec (.of k) ⟶ X)

/-- Lifts the inverse q-power action on residues. Use q = 1 to mean
a lift of the identity (inertia). The witness is a specialization
connecting the algebraic closure of k to x; generic action extends σ
and on residues action followed by qth powering is the identity. -/
def Lift (x : X) (q : ℕ) (σ : Galois k) : Prop :=
  ∃ (R L : Type) (_ : CommRing R) (_ : IsDomain R)
    (_ : IsLocalRing R) (_ : IsIntegrallyClosed R)
    (_ : Field L) (_ : Algebra R L) (_ : IsFractionRing R L)
    (j : Spec (.of R) ⟶ X) (ι : AlgebraicClosure k →+* L)
    (s : R →+* R) (t : L →+* L),
    Spec.map (CommRingCat.ofHom (algebraMap R L)) ≫ j =
      Spec.map (CommRingCat.ofHom (ι.comp (algebraMap k _))) ≫ η ∧
    j (IsLocalRing.closedPoint R) = x ∧
    (∀ a, t (ι a) = ι (σ a)) ∧
    (∀ r, t (algebraMap R L r) = algebraMap R L (s r)) ∧
    (∀ r, IsLocalRing.residue R (s r) ^ q = IsLocalRing.residue R r)

def Unram (V : Rho (Galois k)) (x : X) : Prop :=
  ∀ σ, Lift η x 1 σ → σ ∈ V.ρ.ker

/-- Eigenvalues of geometric Frobenius. For use where `Unram`. -/
def fiber (V : Rho (Galois k)) : Factors X :=
  fun x => V.roots (Classical.epsilon (Lift η x x.q))

/-- Realizes the factors generically, with ℓ-adically weak trace. -/
def Realizes (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (V : Rho (Galois k)) (Λ : Factors X) : Prop :=
  Weak ℓ V.char ∧
    ∃ U : X.Opens, Dense (U : Set X) ∧
      ∀ x : CP X, x.1 ∈ U → Unram η V x ∧ fiber η V x = Λ x

def LiftGoal : Prop :=
  ∀ {X : Scheme.{0}} {k : Type} [Field k] (η : Spec (.of k) ⟶ X),
    Model η → ∀ x : CP X,
      (∃ σ, Lift η x x.q σ) ∧
      (∀ V, Unram η V x → ∀ σ, Lift η x x.q σ → fiber η V x = V.roots σ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
