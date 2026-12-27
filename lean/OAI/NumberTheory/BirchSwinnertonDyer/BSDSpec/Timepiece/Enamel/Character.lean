module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel
public import Mathlib.Data.ZMod.Basic

/-!
# Input language for recovery: order-p characters

The thickness axioms include special bounds for the finite partition by such a character.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel

open Topology

variable {p : Nat.Primes} (E : Enamel p)

/-- Continuous additive character on H. Values off H irrelevant. -/
structure Psi (H : E.Level) (ψ : E.J → ZMod p) : Prop where
  mul {σ τ : E.J} : σ ∈ H → τ ∈ H → ψ (σ * τ) = ψ σ + ψ τ
  smooth : ∀ᶠ σ in 𝓝 1, ψ σ = 0

def KernelOf (H K : E.Level) (ψ : E.J → ZMod p) : Prop :=
  ∀ σ, σ ∈ K ↔ σ ∈ H ∧ ψ σ = 0

def Surj (H : E.Level) (ψ : E.J → ZMod p) : Prop :=
  ∀ a, ∃ σ ∈ H, ψ σ = a

/-- A surjective character as above with kernel K and break b. -/
structure Wild (H K : E.Level) (ψ : E.J → ZMod p) (b : ℕ) : Prop extends E.Psi H ψ where
  kernel : E.KernelOf H K ψ
  onto : E.Surj H ψ
  lower {σ} : σ ∈ H → σ ∉ K → E.Lower K σ b

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel
