module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Symbol
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Eigen

/-!
Short-symbol criterion: hypotheses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Filter Auto Asymptotics

/-- A shallow eigen-symbol. -/
structure Short (p : Nat.Primes) (K : Level) (S U : Finset Nat.Primes)
    (a : ℕ → ℤ) (d : ℕ) (x : Raw (PMod p)) : Prop where
  central : Central x
  deleted (q) (h : q ∈ S) (h' : q ≠ p) : FixedAt q (K q) x
  designated (q) (h : q ∈ U) : FixedAt q (iw q) x ∧ up q x = a q • x
  spherical (q) (h : q ∉ S) (h' : q ∉ U) : FixedAt q ⊤ x ∧ hecke q x = a q • x
  shallow (g) (h : g ∈ (K p).sub) :
    ((DistribMulAction.toAddMonoidEnd _ (Raw (PMod p)) (hereK p g) - 1)^d) x = 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
