module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Shot

/-!
# Radial fields in a null chart

See SB Io1.2 and CLK S1. Square root formulation. We group radial fields in `Pulse`.
All charts here have product representative
`2 q ds² −2 ds dy + γ`, where `γ` is the round sphere.
The signed reciprocal area radius is `exp (ν s) R`; the corresponding
metric, wherever this quantity is nonzero, is the product representative
divided by its square. We use `ν = 1` for adiabatic evolution and
self-similar regions, `ν = 0` for conformal extension.

A nonradial null covector (angular momentum norm one) has `p_y = -1/z`;
we use `z>0`, in the orientation of this chart (increasing s).
The physical brightness is `(exp (-ν s) f)^2 / π`. Instead of writing the
equations for the brightness itself, we transport `gas(u) = f(√u)/u`.
This handles directional regularity and takes the singularities out of
the moments. In terms of `u = z²`, the three key moments of CLK S1 have
weights `1`, `u`, `u²` against `gas² du / 2`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff FastInstances

structure Pulse where
  q : ℝ × ℝ → ℝ
  k : ℝ × ℝ → ℝ
  R : ℝ × ℝ → ℝ
  l : ℝ × ℝ → ℝ
  P : ℝ × ℝ → ℝ
  gas : (ℝ × ℝ) × ℝ → ℝ

namespace Pulse

def moment (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (∫ u, u ^ n * g u ^ 2) / 2

variable (p : Pulse)

def μ (n : ℕ) (t : ℝ × ℝ) : ℝ := moment n (fun u => p.gas (t,u))

def D (t : ℝ × ℝ) : ℝ := p.R t ^ 2 * p.μ 0 t

def C (t : ℝ × ℝ) : ℝ := p.R t ^ 2 * p.μ 1 t

def U (t : ℝ × ℝ) : ℝ := p.R t ^ 2 * p.μ 2 t

/-- Squared area gradient in regular regions. -/
def A (t : ℝ × ℝ) : ℝ := 2 * p.l t * p.P t

def f (t : ℝ × ℝ) (z : ℝ) : ℝ :=
  if 0 < z then z ^ 2 * p.gas (t, z ^ 2) else 0

def dy (v : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ := fderiv ℝ v t (0,1)

def K (v : ℝ × ℝ → ℝ) (t : ℝ × ℝ) : ℝ := fderiv ℝ v t (1, p.q t)

/-- Support condition at a point (the bound need not be uniform). -/
def Support (Z : ℝ) (t : ℝ × ℝ) : Prop :=
  ∀ u, p.gas (t,u) ≠ 0 → u ∈ Ioo 0 Z

structure BaseRegular (n : ℕ) (t : ℝ × ℝ) : Prop where
  cd_q : ContDiffAt ℝ n p.q t
  cd_k : ContDiffAt ℝ n p.k t
  cd_R : ContDiffAt ℝ n p.R t
  cd_gas : ∀ u, ContDiffAt ℝ n p.gas (t,u)
  support : ∃ Z, ∀ᶠ v in 𝓝 t, p.Support Z v

structure Regular (n : ℕ) (t : ℝ × ℝ) : Prop extends BaseRegular p n t where
  cd_l : ContDiffAt ℝ n p.l t
  cd_P : ContDiffAt ℝ n p.P t

structure Law (ν : ℝ) (t : ℝ × ℝ) : Prop where
  dy_q : dy p.q t = -p.k t
  transport : ∀ u, fderiv ℝ p.gas (t,u) ((1, p.q t + u/2), -2 * p.k t * u) =
    (ν + 2 * p.k t) * p.gas (t,u)

structure Along (ν : ℝ) (t : ℝ × ℝ) : Prop extends Law p ν t where
  dy_k : dy p.k t = -2 + 3 * p.A t + 3 * p.C t
  dy_R : dy p.R t = -p.l t * p.R t
  dy_l : dy p.l t = p.l t ^ 2 - p.D t
  dy_P : dy p.P t = (1 - 2 * p.A t - p.C t) / 2

structure Balances (ν : ℝ) (t : ℝ × ℝ) : Prop where
  K_R : p.K p.R t = (p.P t - ν) * p.R t
  K_l : p.K p.l t = p.k t * p.l t - (1 - 2 * p.A t - p.C t) / 2
  K_P : p.K p.P t = -p.k t * p.P t - p.P t ^ 2 + p.U t / 4

structure Solves (ν : ℝ) (t : ℝ × ℝ) : Prop extends Along p ν t, Balances p ν t

structure Positive (t : ℝ × ℝ) : Prop where
  R_pos : 0 < p.R t
  l_pos : 0 < p.l t
  P_pos : 0 < p.P t
  nonneg : ∀ u, 0 ≤ p.gas (t,u)

/-- Agreement of values at two points. -/
structure Same (p₂ : Pulse) (t₁ t₂ : ℝ × ℝ) : Prop where
  q_eq : p.q t₁ = p₂.q t₂
  k_eq : p.k t₁ = p₂.k t₂
  R_eq : p.R t₁ = p₂.R t₂
  l_eq : p.l t₁ = p₂.l t₂
  P_eq : p.P t₁ = p₂.P t₂
  gas_eq : ∀ u, p.gas (t₁,u) = p₂.gas (t₂,u)

/-- Convert from ν=1 to ν=0. -/
def physical : Pulse :=
  { p with R := fun t => Real.exp t.1 * p.R t,
           gas := fun v => Real.exp (-v.1.1) * p.gas v }

/-- Minkowski center fields in ν=1 normalization. -/
def flat : Pulse where
  q t := -(t.2^2 + 2*t.2) / 2
  k t := t.2 + 1
  R t := -t.2
  l t := -1/t.2
  P t := -t.2 / 2
  gas _ := 0

end Pulse

/-- Radial self-similar fields, lifted to time-dependent notation (ν=1). -/
def Radial.pulse (r : Radial) : Pulse where
  q t := r.q t.2
  k t := r.k t.2
  R t := r.R t.2
  l t := r.l t.2
  P t := r.P t.2
  gas v := r.f v.1.2 (√v.2) / (√v.2)^2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere
