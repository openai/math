module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Trace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Bridge.Box

/-!
# Output of a launch

This weak modularity statement will lead to actual modularity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

open Auto Bridge

variable {p : Nat.Primes} (X : Start p)

/-- Having eigensymbols of every order p^n at a fixed tame level, of depth
linear in n for augmentation by p and principal level. Additionally, U
eigencontrol at a specified set. -/
def Short (ρ : GRep Gℚ ℤ_[p]) (D : Finset Nat.Primes) : Prop :=
  ∃ (K : Level) (C : ℕ) (σ : Nat.Primes → ℤ), (∀ q, σ q = 1 ∨ σ q = -1) ∧
    ∀ n : ℕ, 0 < n → ∃ x : X.H,
      addOrderOf x = p.val ^ n ∧
      (∀ q, q ≠ p → FixedAt q (K q) x) ∧
      B.Shallow p (ballAct p) (C * n) x ∧
      (∀ g, X.t g x = ρ.tr g • x) ∧
      (∀ q ∈ D, FixedAt q (iw q) x ∧ up q x = σ q • x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
