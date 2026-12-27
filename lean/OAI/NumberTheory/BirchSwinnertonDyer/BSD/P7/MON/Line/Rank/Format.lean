module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Arithmetic character rank test: format
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank

open Filter Topology
open Nat (Primes)

def Bounded (y : ℂ) (B : ℝ) : Prop :=
  IsIntegral ℤ y ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ‖σ y‖ ≤ B

variable {ι : Type}

def Batch (y : ι → ℂ) (m T c : ℕ) : Prop :=
  ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
    Module.finrank ℚ E ^ m ≤ T ∧
    ∀ i, y i ∈ E ∧ Bounded (y i) ((T : ℝ)^c)

def grid {R : Type} [Ring R] {d : ℕ} (a : Fin d → R) (t : Fin d → ℕ) : R :=
  1 + ∑ i, (t i : R) * a i

/-- Grid growth condition. The letter `m` tests subpolynomial joint degree
growth. The grid can vary with `m`, and we ask for arbitrarily finely
scaled grids (to be able to stay close enough to 1 locally). -/
def Testing (p : Primes) {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
    {F : Type} [Field F] (h : F →+* ℂ) (f : ι → Rˣ →* Fˣ) (d : ℕ) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ (a : Fin d → R) (c : ℕ),
      Submodule.span ℚ_[p] (Set.range a) = ⊤ ∧
      (∀ i, ‖a i‖ ≤ ε) ∧
      ∀ᶠ T in atTop, ∀ t, (∀ i, t i ≤ T) →
        ∃ x : Rˣ, ↑x = grid a t ∧ Batch (fun i => h (f i x)) m T c

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank
