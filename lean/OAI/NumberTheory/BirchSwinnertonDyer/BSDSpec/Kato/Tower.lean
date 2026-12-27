module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Cohom
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Completed cyclotomic group ring
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato

open Nat (Primes)

scoped instance layerAlg (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) :
    Algebra ℤ_[ℓ] (ZMod (ℓ ^ n)) :=
  (PadicInt.toZModPow n).toAlgebra

variable (p : Primes)

abbrev Deck (n : ℕ) := (ZMod (p.val ^ n))ˣ
abbrev Layer (n : ℕ) := MonoidAlgebra (ZMod (p.val ^ n)) (Deck p n)
abbrev Labels (n : ℕ) := MonoidAlgebra ℤ_[p] (Deck p n)

def reduce (n : ℕ) : ℤ_[p]ˣ →* Deck p n :=
  Units.map (PadicInt.toZModPow n).toMonoidHom

/-- Ω is the full ℤp⟦ℤpˣ⟧, **deck-transformation variable**.
Since the surjective π at all precisions separate points and respect step,
compactness identifies Ω with the projective limit.
ψ(a)=a⁻¹[a⁻¹] (undoing Tate twist and inverting tower action).
evalLabel is specialization in the embedding-label variable. -/
structure Tower where
  Ω : Type
  [ring : CommRing Ω]
  [alg : Algebra ℤ_[p] Ω]
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [t2 : T2Space Ω]
  [topRing : IsTopologicalRing Ω]
  [smul : ContinuousSMul ℤ_[p] Ω]
  π (n : ℕ) : Ω →ₐ[ℤ_[p]] Layer p n
  step {m n : ℕ} (h : m ≤ n) : Layer p n →ₐ[ℤ_[p]] Layer p m
  step_spec {m n} (h : m ≤ n) (a) :
    step h (MonoidAlgebra.single (reduce p n a) 1) = MonoidAlgebra.single (reduce p m a) 1
  step_π {m n} (h : m ≤ n) (x) : step h (π n x) = π m x
  lc_π (n) : IsLocallyConstant (π n)
  surj_π (n) : Function.Surjective (π n)
  separate {x y} : (∀ n, π n x = π n y) → x = y
  ψ : ℤ_[p]ˣ →* Ωˣ
  continuous_ψ : Continuous ψ
  π_ψ (n a) : π n (ψ a).val =
    MonoidAlgebra.single (reduce p n a⁻¹) (reduce p n a⁻¹).val
  evalLabel (n : ℕ) : Ω →ₐ[ℤ_[p]] Labels p n
  continuous_evalLabel (n g) : Continuous fun x => (evalLabel n x).coeff g
  evalLabel_ψ (n a) : evalLabel n (ψ a).val = MonoidAlgebra.single (reduce p n a) 1

attribute [instance] Tower.ring Tower.alg Tower.top Tower.compact Tower.t2 Tower.topRing Tower.smul

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
