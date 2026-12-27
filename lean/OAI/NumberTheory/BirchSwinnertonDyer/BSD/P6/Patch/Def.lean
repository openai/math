module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Frame

/-!
Transvection criterion for cyclotomic patching.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Common Function
open Nat (Primes)
variable {p : Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Odd prime and the `-1` and transvection hypotheses. -/
structure Rake (ρ : RepMat Γ ι ℤ_[p]) : Prop where
  odd : 3 ≤ p.val
  central : ∃ g, g ∈ (commutator Γ).topologicalClosure ∧ ρ g = -1
  shear : ∃ i j : ι, i ≠ j ∧ ∃ g, g ∈ (commutator Γ).topologicalClosure ∧ ρ g = 1 + Matrix.single i j 1

/-- Criterion for rank two at a branch of parity `a`. -/
inductive Opener (ρ : RepMat Γ ι ℤ_[p]) (a : ℤ_[p]) : Type where
| latch (h : Latch ρ)
| rake (v : Vertical ρ a) (r : Rake ρ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
