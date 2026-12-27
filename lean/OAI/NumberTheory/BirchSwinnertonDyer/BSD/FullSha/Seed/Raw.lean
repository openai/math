module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Interface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.LogDiff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.SelmerSha

/-!
# Raw seed data
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed

variable {k : Knob}

structure Raw (X : Surface) (S : Finset Nat.Primes) (C E : ℕ) (s : Stage k)
    (p ℓ : Nat.Primes) where
  L : Level
  KL : X.K ≤ L
  d : Atlas X p ℓ
  x : Fin s.m → X.Pt

  tors {y} : s.D • y = 0 → X.Over L.toIntermediateField y
  c_over (σ) : X.Over L.toIntermediateField (d.c σ)
  c_trivial {σ} : σ.val ∈ Gal L → d.c σ = 0
  x_over (i) : X.Over L.toIntermediateField (x i)
  height (i) : X.ht (x i) ≤ s.P ^ E / (s.D : ℝ)^2

  often (i) : Often d s (2^i.val) (x i)
  toggle : Toggle d s C

  unram : L.Unram p
  c_unram {q} : q ∉ S → q ≠ ℓ →
    ∀ (u : Above q) {σ}, σ.val ∈ u.inertia → d.c σ = 0

  ram_two (v : FPlace L) : v.p ∉ S → v.p ≠ ℓ → v.ramificationIdx ℚ ≤ 2
  ram_S {q} : q ∈ S → logDiff L q ≤ s.P
  ram_ℓ : logDiff L ℓ ≤ s.P ^ 120

  cost (i) (T : Finset Nat.Primes) : (∀ q ∈ T, q ∉ S ∧ q ≠ ℓ) →
    ∑ q ∈ T, Real.log q * (Above.μ q).real
      {u | ∃ σ : Gal X.K, σ.val ∈ u.inertia ∧ X.act σ (x i) ≠ x i} ≤ s.P ^ E

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
