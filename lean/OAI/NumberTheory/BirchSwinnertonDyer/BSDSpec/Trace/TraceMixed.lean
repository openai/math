module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak

/-!
# Integral spectra with a weight bound; pure spectra

With fields embedded in ℂ, integrality is over ℤ and absolute values range
over all conjugates. The "moment" condition says the polynomial with these
roots is defined over E (Newton identities). Weight convention: arithmetic
Frobenius and homology. E.g., the cyclotomic character is pure of weight 2.
"Mixed" here only means a weight *bound*, not a filtration.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter

structure MixedAt (E : IntermediateField ℚ ℂ) (q : ℕ) (α : ℝ) (Λ : Multiset ℂ) : Prop where
  moment (n : ℕ) : (Λ.map (· ^ n)).sum ∈ E
  integral : ∀ x ∈ Λ, IsIntegral ℤ x
  bound : ∀ x ∈ Λ, ∀ σ : ℂ →+* ℂ, ‖σ x‖ ≤ (q : ℝ) ^ α

structure PureAt (E : IntermediateField ℚ ℂ) (q : ℕ) (w : ℕ) (Λ : Multiset ℂ) : Prop where
  moment (n : ℕ) : (Λ.map (· ^ n)).sum ∈ E
  integral : ∀ x ∈ Λ, IsIntegral ℤ x
  norm : ∀ x ∈ Λ, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (q : ℝ) ^ ((w : ℝ) / 2)

variable {K : Type} [Field K] [NumberField K]

structure IsMixed (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (α : ℝ) (V : Rho (Galois K)) : Prop where
  nonneg : 0 ≤ α
  finite : FiniteDimensional ℚ E
  weak : Weak ℓ V.char
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker
  mixedAt : ∀ᶠ v in cofinite, MixedAt E (F.q v) α (V.roots (F.frob v))

structure IsPure (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (w : ℕ) (V : Rho (Galois K)) : Prop where
  finite : FiniteDimensional ℚ E
  weak : Weak ℓ V.char
  unram : ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker
  pureAt : ∀ᶠ v in cofinite, PureAt E (F.q v) w (V.roots (F.frob v))

def AgreeRoots (F : Frame K) (V W : Rho (Galois K)) : Prop :=
  ∀ᶠ v in cofinite, V.roots (F.frob v) = W.roots (F.frob v)

/-- For a system pure of weight w, this is again pure of weight w. -/
abbrev Rho.adj (V : Rho (Galois K)) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (w : ℕ) :=
  V.dual.twist (cyclo K ℓ ^ w)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
