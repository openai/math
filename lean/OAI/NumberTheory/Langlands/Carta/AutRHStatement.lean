module

public import OAI.NumberTheory.Langlands.Carta.Atlas

/-!
# Ramanujan + automorphic RH, compact statement

An additional corollary for ease of checking these headline conclusions of P6.
For RH, this formulation needs only the good Euler factors;
thus one can check without verifying any definitions of bad L-factors.
For Ramanujan this includes all places (almost L² formulation), as well as
the statement on Hecke eigenvalues.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Carta

open _root_.MeasureTheory Topology
open scoped InnerProductSpace

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

/-- RH formulation for the incomplete L-function: the Euler product away
from S converges for Re > 1, extends meromorphically to ℂ, and all zeros in
Re > 0 are on Re = 1/2 (also poles in Re > 0 are simple, on Re = 1).

We spell out the meaning using the integers `k s` (orders). Since equality
holds even at s, the assigned value at a pole is 0. -/
def IncompleteRH (S : Finset (FinPlace F)) (α : FinPlace F → Multiset ℂ) : Prop :=
  ∃ (L : ℂ → ℂ) (k : ℂ → ℤ),
    (∀ s : ℂ, 1 < s.re →
      let D := fun v => ((α v).map fun a => 1 - a * (v.q : ℂ) ^ (-s)).prod
      (∀ v ∉ S, D v ≠ 0) ∧ L s ≠ 0 ∧
        HasProd (fun v : {v // v ∉ S} => (D v.val)⁻¹) (L s)) ∧
    (∀ s, ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧
      ∀ᶠ z in 𝓝 s, L z = (z - s) ^ k s * g z) ∧
    (∀ s : ℂ, 0 < s.re → 0 < k s → s.re = 1/2) ∧
    (∀ s : ℂ, 0 < s.re → k s < 0 → s.re = 1 ∧ k s = -1)

variable {n : ℕ}

/-- L^{2+} estimate on a shell (one period for the powers of z, for n > 0). -/
def ShellEstimate (v : Place F) (σ : Local n v) : Prop :=
  ∃ z : v.Compˣ, ‖(z : v.Comp)‖ < 1 ∧
  ∃ D : Set σ, Dense D ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ p : ℝ, 2 < p →
    ∀ μ : Measure (MGL n v.Comp), [μ.IsHaarMeasure] →
      IntegrableOn (fun g => ‖⟪x, σ.ρ g y⟫_ℂ‖ ^ p)
        {g | ‖g.val.det‖ ∈ Set.Ioc (‖(z : v.Comp)‖ ^ n) 1} μ

structure AlmostL2 (v : Place F) (σ : Local n v) : Prop where
  borel : BorelSpace (MGL n v.Comp)
  haar : ∃ μ : Measure (MGL n v.Comp), μ.IsHaarMeasure
  central (z : v.Compˣ) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, σ.ρ (MGL.scalar (Fin n) z) x = c • x
  estimate : ShellEstimate v σ

def Atlas.SatakeAway (A : Atlas F n) (π : Global F n) (S : Finset (FinPlace F))
    (α : FinPlace F → Multiset ℂ) : Prop :=
  ∀ v ∉ S, A.SatakeMatch π v (α v)

/-- Capsule conclusion. `charter` gives soundness of all the notions involved,
existence/uniqueness of components and (when spherical) of Satake data, and
the Ramanujan conclusion on all spherical components at finite places. -/
structure AutRH (A : ∀ n, Atlas F n) : Prop where
  charter (n : ℕ) [NeZero n] : (A n).Charter
  exists_cusp (n : ℕ) [NeZero n] : ∃ π, (A n).Cusp π
  exists_data {n m : ℕ} [NeZero n] [NeZero m] {π τ} :
    (A n).Cusp π → (A m).Cusp τ →
      ∃ S α β, (A n).SatakeAway π S α ∧ (A m).SatakeAway τ S β
  ramanujan {n : ℕ} [NeZero n] {π v σ} :
    (A n).Cusp π → (A n).Component π v σ → AlmostL2 v σ
  standard {n : ℕ} [NeZero n] {π S α} :
    (A n).Cusp π → (A n).SatakeAway π S α → IncompleteRH S α
  pair {n m : ℕ} [NeZero n] [NeZero m] {π τ S α β} :
    (A n).Cusp π → (A m).Cusp τ →
      (A n).SatakeAway π S α → (A m).SatakeAway τ S β →
      IncompleteRH S (fun v => (α v).bind fun a => (β v).map fun b => a * b)

end OAI.NumberTheory.Langlands.Carta
