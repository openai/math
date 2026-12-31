module

public import Mathlib.Algebra.Field.ZMod
public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
Definition-level helpers for additive invariants and reduction modulo p.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality
noncomputable section

open Function (Surjective Injective)

/-- Additive in short exact sequences. -/
def IsAdditive {k G : Type} [Field k] [Group G] (δ : FRep k G → ℤ) : Prop :=
  ∀ ⦃X Y Z⦄, X.SES Y Z → δ Y = δ X + δ Z

/-- Kernel and cokernel of multiplication by p on a G-module, realized as
finite-dimensional mod p representations. Parametrized by the action
function (module laws not needed for this definition). -/
structure ModSeq (p : ℕ) [Fact p.Prime] {G A : Type} [Group G] [AddCommGroup A]
    (σ : G → A → A) where
  tor : FRep (ZMod p) G
  red : FRep (ZMod p) G
  ι : tor →+ A
  π : A →+ red
  inj : Injective ι
  exactTor : Function.Exact ι (p • ·)
  exactRed : Function.Exact (p • ·) π
  surj : Surjective π
  tor_eqv : ∀ g x, ι (tor.ρ g x) = σ g (ι x)
  red_eqv : ∀ g x, π (σ g x) = red.ρ g (π x)
