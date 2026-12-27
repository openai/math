module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Schur
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian

open Filter
open scoped Topology

/-- Local holomorphic logarithm on the open half-plane. -/
def HasLog (q d : ℕ) (Λ : Multiset ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f {s | d/2 < s.re} ∧
    (∀ s : ℂ, d/2 < s.re → Log.factor q Λ s = Complex.exp (f s)) ∧
    Tendsto f (comap Complex.re atTop) (𝓝 0)

variable {K : Type} [Field K] [NumberField K]

/-- Roots for each place and each local twist. -/
abbrev LocalData (F : Frame K) :=
  (v : F.V) → Rho (F.decomp v) → Multiset ℂ

/-- Spectra for a particular global twist. -/
def twisted {F : Frame K} (L : LocalData F) (τ : Rho (Galois K)) : F.V → Multiset ℂ :=
  fun v => L v (τ.pull (F.decomp v).subtype)

/-- Consequences for a global realization and its dual. -/
structure Global {F : Frame K} (L : LocalData F) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (d : ℕ) (W V : Rho (Galois K)) : Prop where
  semisimple : V.Semisimple
  semisimple_cohom : W.Semisimple
  pure : IsPure F ℓ ⊥ d V
  agrees (τ : Rho (Galois K)) (ht : τ.Artin) :
    ∀ᶠ v in cofinite, twisted L τ v = (τ.dual.tprod V).roots (F.frob v)
  detail (τ : Rho (Galois K)) (ht : τ.Artin) :
    let n := Pole.mult ℓ (d/2) V τ
    let B := Module.finrank ℚ (Transfer.compositum ⊥ τ)
    Pole.Detail F.q (twisted L τ) (d/2) n
      (Transfer.cost K ((τ.dual.tprod V).dim - n) B (d/2))
  invariants (τ : Rho (Galois K)) (ht : τ.Artin) :
    let α := (d:ℝ)/2
    Pole.mult ℓ α V τ =
      if Transfer.Active α then
        ((W.tprod τ).twist (cyclo K ℓ ^ Transfer.m α)).invDim
      else 0

def TheoremAt {ι : Type} (F : Frame K) (A : ι → Points K) (r : Recipe ι) (d : ℕ) : Prop :=
  (∃ L : LocalData F, ∀ v, Local A r d F v (L v)) ∧
  ∀ L : LocalData F, (∀ v, Local A r d F v (L v)) →
    ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W V : Rho (Galois K)),
      Realizes A r d ℓ W → W.dual.Iso V → Global L ℓ d W V

def Goal (F : Framing) : Prop :=
  (∀ q d Λ, 1 < q → Weights q d Λ → HasLog q d Λ) ∧
  (∀ (K : Type) [Field K] [NumberField K] {ι : Type} [Finite ι] (A : ι → Points K),
    (∀ i, (A i).IsAV) → ∀ r d, TheoremAt (F K) A r d)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
