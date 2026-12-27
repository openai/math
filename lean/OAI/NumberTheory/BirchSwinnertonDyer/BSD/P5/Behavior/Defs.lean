module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Growth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.Q
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open scoped unitInterval

/-- Analytic continuation of `L` along `γ`, represented by a family `F` of
analytic elements. Coherence means these germs are locally represented by
a single holomorphic function. Indeed one can take `F t` itself to represent
the germs for nearby `u`; the condition doesn't depend on the choice of
representatives, by continuity of `γ`. -/
structure Branch (L : ℂ → ℂ) {a b : ℂ} (γ : Path a b) (F : I → ℂ → ℂ) : Prop where
  start : F 0 =ᶠ[𝓝 a] L
  analytic : ∀ t, AnalyticAt ℂ (F t) (γ t)
  coherent : ∀ t, ∀ᶠ u in 𝓝 t, F t =ᶠ[𝓝 (γ u)] F u

structure Arriving (L : ℂ → ℂ) (ρ : ℝ) (r : ℕ) (B : ℝ) : Prop where
  /-- Continuation up to finitely many exceptions in the right chart. -/
  continues : ∃ E : Set ℂ, E.Finite ∧ 0 ∉ E ∧
    ∀ {a b : ℂ} (γ : Path a b), ρ < a.re →
      (∀ t, γ t ∈ Chart.region (1/2) \ E) → ∃ F, Branch L γ F
  /-- There is an actual continuation from the Euler half-plane to the
  center, within this chart. -/
  exists_branch : ∃ (a : ℂ) (γ : Path a 0) (F : I → ℂ → ℂ),
    ρ < a.re ∧ (∀ t, γ t ∈ Chart.region (1/2)) ∧ Branch L γ F
  /-- On *every* arriving branch (even outside this chart), order `r` and
  leading modulus `B`. -/
  arrives : ∃ ε > (0:ℝ),
    ∀ {a b : ℂ} (γ : Path a b) (F : I → ℂ → ℂ),
      ρ < a.re → b ∈ ball 0 ε → Branch L γ F →
        ∃ u, AnalyticOnNhd ℂ u (ball 0 ε) ∧ (∀ z ∈ ball 0 ε, u z ≠ 0) ∧ ‖u 0‖ = B ∧
          F 1 =ᶠ[𝓝 b] (fun z => z^r * u z)

structure Base (P : ℂ → ℝ) (L : ℂ → ℂ) (ρ : ℝ) (r : ℕ) (B : ℝ) : Prop where
  atomic : Atomic P
  analytic : AnalyticOnNhd ℂ L {z | ρ < z.re}
  nonzero : ∀ z, ρ < z.re → L z ≠ 0
  match_ae : AEOn P (fun z => log ‖L z‖) {z | ρ < z.re}
  residue_zero : residue P 0 = r
  regular_zero : regular P 0 = log B
  pos : 0 < B

/-- A meromorphic extension to the plane (for `L` analytic on the initial
half-plane). Assignment of values at poles is irrelevant here;
`EqOn` asks for literal agreement on the initial half-plane. -/
def IsExtension (L : ℂ → ℂ) (ρ : ℝ) (G : ℂ → ℂ) : Prop :=
  Meromorphic G ∧ EqOn G L {z | ρ < z.re}

def QuadraticQuotient (G : ℂ → ℂ) : Prop :=
  ∃ (f g : ℂ → ℂ) (C : ℝ),
    AnalyticOnNhd ℂ f univ ∧ AnalyticOnNhd ℂ g univ ∧ (∃ z, g z ≠ 0) ∧
    (∀ z, G =ᶠ[𝓝[≠] z] f/g) ∧
    0 < C ∧ (∀ z, max ‖f z‖ ‖g z‖ ≤ exp (C * (1 + ‖z‖^2)))

/-- The pole set of the logarithmic derivative. -/
def poles (P : ℂ → ℝ) : Set ℂ := {z | meromorphicOrderAt (Q P) z < 0}

structure Global (P : ℂ → ℝ) (L : ℂ → ℂ) (ρ : ℝ) (r : ℕ) (B : ℝ) : Prop
    extends Base P L ρ r B, Arriving L ρ r B where
  meromorphic : Meromorphic (Q P)
  eq_logDeriv : EqOn (Q P) (logDeriv L) {z | ρ < z.re}
  /-- Simple poles. -/
  simple : ∀ z ∈ poles P, meromorphicOrderAt (Q P) z = ((-1 : ℤ) : WithTop ℤ)
  /-- Residues, including residue zero off the pole set. -/
  limit : ∀ z, Tendsto (fun w => (w-z) * Q P w) (𝓝[≠] z) (𝓝 (residue P z : ℂ))
  poles_eq : poles P = support (residue P)
  analytic_off : AnalyticOnNhd ℂ (Q P) (poles P)ᶜ
  re_le : ∀ z ∈ poles P, z.re ≤ ρ
  finite_translate : ∀ w : ℂ, (poles P ∩ {z | z-w ∈ Chart.region (1/2)}).Finite
  characteristic :
    ValueDistribution.characteristic (Q P) ⊤ =O[atTop] fun R => R ^ 3
  /-- Closed discreteness and the cubic pole count. -/
  cubic : IsCubic (poles P)
  mass :
    (fun R => ∑ᶠ z ∈ closedBall 0 R, |residue P z|) =O[atTop] fun R => R ^ 2
  integrable : LocallyIntegrable (Q P)
  mean : (fun R => (∫ z in closedBall 0 R, ‖Q P z‖) / (π * R^2)) =O[atTop] fun R => R
  continues_plane : ∀ {a b : ℂ} (γ : Path a b), ρ < a.re → (∀ t, γ t ∉ poles P) →
    ∃ F, Branch L γ F
  /-- Modulus on every branch off the poles, using the canonical representative. -/
  modulus : ∀ {a b : ℂ} (γ : Path a b) (F : I → ℂ → ℂ),
    ρ < a.re → Branch L γ F → ∀ t, γ t ∉ poles P →
      ∀ᶠ w in 𝓝 (γ t), ‖F t w‖ = exp (regular P w)
  powers : ∀ m : ℕ, 0 < m →
    ((∃ G, IsExtension (L ^ m) ρ G) ↔ ∀ z, ∃ n : ℤ, m * residue P z = n)
  quotient : ∀ (m : ℕ) (G : ℂ → ℂ), 0 < m → IsExtension (L ^ m) ρ G → QuadraticQuotient G

end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer
