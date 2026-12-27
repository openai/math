module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Wheel.Field
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model

/-!
# Local hypotheses in the trace calculations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8

open Common CategoryTheory

namespace Wheel

open GS.NatHom
local notation "Ω" => AlgebraicClosure ℚ

variable {E : AV ℚ} {n m : ℕ} [NeZero n] [NeZero m] (W : Wheel E n)

def Split (v : Place ℚ) : Prop :=
  ∀ σ, W.χm (v.loc σ) = 0

/-- Unramified action on the slots. -/
def Unram (p : Nat.Primes) : Prop :=
  ∀ σ ∈ (ratPlace p).inertia, W.χm σ = 0

/-- Inertia transitive on slots (total ramification). -/
def Total (p : Nat.Primes) : Prop :=
  ∀ a, ∃ σ ∈ (ratPlace p).inertia, W.χm σ = a

local notation "K" p => ℚ_[p]


structure GoodFor (W : Wheel E n) (p : Nat.Primes)
    (G : GroupModel (LocalInt (K p)) (E.toGS.bc (algebraMap ℚ (K p)))) : Prop where
  smooth : G.scheme.IsSmooth
  ft : G.scheme.FiniteType
  tam : (G.scheme.bc (IsLocalRing.residue (LocalInt (K p)))).GeomConnected ∨
    (G.IsNeron ∧ n.Coprime (E.tamagawa (ratPlace p)))

end Wheel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
