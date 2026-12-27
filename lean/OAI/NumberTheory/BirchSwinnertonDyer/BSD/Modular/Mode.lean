module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep

/-!
# Component labels away from p

Local mode records a selection of the component of possible lift.
Valid for mildly normalized residuals, the mechanism does not require
any geometry of components as such. Patch module B uses this syntax as
input in a support-growth criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular


/-- Component label *at q away from p*. At p, no condition imposed. -/
inductive Mode (p q : Nat.Primes)
  | free
  | tone (τ : Gq q) (t : ℤ_[p])
  | ur
  | st (τ : Gq q) (σ : ℤ)

variable {p q : Nat.Primes} {R : Type*} [CommRing R] [TopologicalSpace R]

/-- Closed Steinberg equations of sign σ, not insisting on ramification. -/
structure GRep.St (ρ : GRep (Gq q) R) (τ : Gq q) (σ : ℤ) : Prop where
  unip : ρ.tr τ = 2
  trace : ρ.tr (Fq q) = (σ : R) * (q.val + 1 : R)
  left : (ρ (Fq q) - (σ : Mat R) * (q.val : Mat R)) * (ρ τ - 1) = 0
  right : (ρ τ - 1) * (ρ (Fq q) - (σ : Mat R)) = 0

/-- Lifting condition. All equations are conjugacy invariant. -/
def Mode.Allows [Algebra ℤ_[p] R] (c : Mode p q) (ρ : GRep (Gq q) R) : Prop :=
  match c with
  | .free => True
  | .tone τ t => ρ.tr τ = algebraMap ℤ_[p] R t
  | .ur => ρ.Unram
  | .st τ σ => ρ.St τ σ

/-- Tangent-size validity. Not asserting existence of a lift. -/
def Mode.Valid (c : Mode p q) (r : GRep (Gq q) (ZMod p)) : Prop :=
  match c with
  | .free => ¬ r.AbelianInertia
  | .tone τ _ => IsTameGen τ ∧ ¬ (r τ).IsScalar
  | .ur => r.Unram
  | .st τ σ => r.Unram ∧ IsTameGen τ ∧ σ ^ 2 = 1

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
