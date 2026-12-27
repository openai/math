module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ShortPoly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Faltings.Model

/-!
# Inertia results on torsion
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Common.AV

section
variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem unram_ρₙ (v : FPlace K) (hv : A.GoodAt v) (p : Nat.Primes) (hp : p ≠ v.p) :
    v.inertia ≤ (A.ρₙ p).ker := by
  exact Faltings.unram A v hv p hp

/-- On a small enough open, the image of inertia has p-power order,
with the same open working simultaneously at all p away from `v`. -/
theorem uniform_ρₙ (v : FPlace K) :
    ∃ S : Subgroup (GalAbs v.Completion), IsOpen (S : Set (GalAbs v.Completion)) ∧
      ∀ p : Nat.Primes, p ≠ v.p →
        ∀ σ ∈ S ⊓ localInertia v.Completion, ∃ n : ℕ, A.ρₙ p (v.loc σ) ^ (p.val ^ n) = 1 := by
  exact Faltings.uniform A v
end

variable (A : AV ℚ)

/-- Bound on tame inertia weights. Writing N = p^D − 1 for
D = (2 dim A)!, each eigenvalue is t raised to a power of base-p digit sum ≤ D,
for some generator t of order N compatible with the cyclotomic character. -/
theorem tame_weights :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ τ : GalAbs ℚ_[p], Modular.IsTameGen τ →
      let σ := (ratPlace p).loc τ
      let D := (2 * A.dim).factorial
      let N := p.val ^ D - 1
      ∃ t : AlgebraicClosure (ZMod p), orderOf t = N ∧
        t ^ (N / (p.val - 1)) = algebraMap _ _ (cycMod ℚ p σ).val ∧
        ∀ x, (A.shortPoly p σ).IsRoot x →
          ∃ b : Multiset ℕ, b.card ≤ D ∧ x = (b.map fun i => t ^ (p.val ^ i)).prod := by
  exact Faltings.tame_weights A

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer
