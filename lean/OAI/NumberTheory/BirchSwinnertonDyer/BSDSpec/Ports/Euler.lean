module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.EulerFits
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Missing
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-!
# Euler comparison on a system of puncture sets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter MeasureTheory InnerProductSpace Real Metric
open scoped Topology ENNReal

namespace BSDSpec.Ports

open BSDSpec.Abelian

/-- Incomplete L-function at s=1+z, omitting S. On a half-plane
of absolute convergence (with no local factor zero) this is the same as multiplying local
L-factors off S. -/
def missing (D : EulerProduct ℚ) (S : Finset Nat.Primes) (z : ℂ) : ℂ :=
  gap D S z * D.L (z + 1)

/-- Euler comparison for one puncture set. We require `Fits` for
the halved raw potential and the restored one. -/
structure Matched (D : EulerProduct ℚ) (S : Finset Nat.Primes)
    (φ : ℂ → ℝ) (σ : ℝ) : Prop where
  full : Fits (restore D φ S) (fun z => D.L (z + 1)) σ
  omitted : Fits (fun z => φ z / 2) (missing D S) σ

/-- Full comparison statement, on a family of allowed puncture
sets. Besides comparison itself, includes absolute convergence,
one-prime change, and rapid decay. -/
structure Compares (D : EulerProduct ℚ) (Φ : Finset Nat.Primes → ℂ → ℝ)
    (allowed : Finset Nat.Primes → Prop) (σ : ℝ) : Prop where
  converges (z : ℂ) : σ < z.re →
    (∀ v, D.factor v (z + 1) ≠ 0) ∧
    (Summable fun v => ‖D.factor v (z + 1) - 1‖) ∧
    HasProd (fun v => D.factor v (z + 1)) (D.L (z + 1))
  matched (S) : allowed S → Matched D S (Φ S) σ
  enlarge (S) : allowed S → ∀ p ∉ S,
    Φ (insert p S) =ᵐ[volume] fun z => Φ S z + 2 * log ‖drop D p z‖
  moving (a : ℝ) : 0 < a → ∀ᶠ T : ℝ in atTop, ∀ S, allowed S →
    (∀ p : Nat.Primes, log p ≤ T → p ∈ S) →
    IntegrableOn (Φ S) (closedBall (T : ℂ) (T / 4)) ∧
    (∫ z in closedBall (T : ℂ) (T / 4), |Φ S z|) ≤ exp (-a * T)

open Polynomial

/-- Inverse local factors for L(χ₋₄, s). -/
def circleEuler : EulerProduct ℚ :=
  fun v => 1 - C (ZMod.χ₄ (q v) : ℂ) * X

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
