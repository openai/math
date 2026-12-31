module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.PassagesSpec
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Filter Set
open scoped Real Topology

namespace Delay

variable (m : Wedge)

def M : ℝ := m 0 + m 1

def a : ℝ := m 0 / M m
def b : ℝ := m 1 / M m
def c : ℝ := m 2 / M m

/-- δ: first gap divided by total span, on the Euler ray. -/
def delta : ℝ := m.gap .B (m.theta .A) / m.span (m.theta .A)

def rad : ℝ := √(M m * c m / (1 + c m))
def clk : ℝ := √(2 * M m * (1 + c m))
def scale : ℝ := clk m * rad m * √(rad m)

/-- Two-ended limit at physical delay d.
Radius tends to infinity at both ends via `PassageSpec.R_limit` and reversal. -/
def TwoEnds (D : Wall) (d : ℝ) : Prop :=
  let z := m.post D
  Tendsto (fun p : ℝ × ℝ => (m.T z p.2 - m.T z p.1) -
    2 / (3 * m.bStar) * (m.R z p.1 ^ 3 + m.R z p.2 ^ 3))
    (atBot ×ˢ atTop) (𝓝 d)

end Delay

open Delay

structure DelaySpec : Prop where
  exists_inDelay {m : Wedge} (hm : m.Pos) (D : Wall) :
    ∃ d, m.InDelay (m.post D) d
  v_rate {m : Wedge} (hm : m.Pos) (D : Wall) :
    let z := m.post D
    Tendsto (fun t => m.R z t ^ 3 * ((m.flow z t).v + 1)) atBot (𝓝 0)
  w_rate {m : Wedge} (hm : m.Pos) (D : Wall) :
    let z := m.post D
    Tendsto (fun t => m.R z t ^ 3 * m.w (m.flow z t)) atBot (𝓝 0)
  alternatives {m : Wedge} (hm : m.Ordered)
      (hab : m 1 < 5 * m 0) (hac : 5 * m 0 < m 2)
      (hang : 4 * m.theta .A + m.theta .B ≤ π) :
    π < 5 * m.theta .A + 2 * m.theta .B ∧
    ¬ (m.first .A + m.second .A = 0 ∧ m.first .B + m.second .B = 0)
  positive {m : Wedge} (hm : m.Ordered)
      (hs : m.second .A + m.second .B = 0) {dA dB : ℝ}
      (hA : m.InDelay (m.post .A) dA) (hB : m.InDelay (m.post .B) dB) :
    0 < dA + dB
  bounds {m : Wedge} (hm : m.Ordered)
      (hs : m.second .A + m.second .B = 0) {dA dB : ℝ}
      (hA : m.InDelay (m.post .A) dA) (hB : m.InDelay (m.post .B) dB) :
    63/128 < a m ∧ delta m < 1/4 ∧
    scale m * (dA + dB) ∈ Ioo (delta m / 4) (delta m) ∧
    ∀ D, (m.post D).rev = m.post D.other ∧ TwoEnds m D (dA + dB)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
open Filter Set
open scoped Real Topology

namespace Delay

/-- Wedge at mass ratios (a,c). -/
def wedge (a c : ℝ) : Wedge := ![a, 1-a, c]

def locus : Set (ℝ × ℝ) := {p | (wedge p.1 p.2).Ordered ∧ (wedge p.1 p.2).Exceptional}

variable (m : Wedge)

/-- γ of V: velocity normalization undoes unit change in time/(length^1.5). -/
def speedUnit := m.bStar / scale m

def s := speedUnit m * (m.second .A + m.second .B)

/-- v₀ at Euler return. -/
def v0 := -(a m - b m * √(1 - delta m)) /
  √(√(a m + b m * (1 - delta m)^2))

def coeff := (speedUnit m * (m.first .A + m.second .B) - 2 * v0 m) /
  delta m ^ (5/3 : ℝ)

/-- Explicit parametrization of c δ³. -/
def cDelta (a δ : ℝ) :=
  ((1-δ)^3 * (1 + a*δ*(1+δ)) - (1-a)*δ^3) / (1 + (1-δ)*(2-δ))

def wedgeAt (a δ : ℝ) : Wedge := wedge a (cDelta a δ / δ^3)

/-- Continuous extension of the coefficient C of V from its test rectangle
to δ = 0, with the uniform bounds. We use rectangle coordinates (a,δ) rather
than (a,d) where δ = d⁴. For convenience we extend to the plane (no relation
to any coefficient claimed outside the rectangle). -/
structure IsCoeff (C : ℝ × ℝ → ℝ) : Prop where
  continuous : Continuous C
  bounds (x) : C x ∈ Icc (-35/64) (-25/64)
  agrees {a δ : ℝ} (ha : a ∈ Icc (63/128) (1/2)) (hd : δ ∈ Ioc 0 (1 / 2^40)) :
    let m := wedgeAt a δ
    m.Ordered ∧ delta m = δ ∧ C (a,δ) = coeff m

def sample (d : ℝ) : Wedge :=
  wedgeAt (511/1024) (d^4)

end Delay

open Delay

/-- Results of V.1–4 plus final finite checks. -/
structure VFiniteSpec : Prop extends DelaySpec where
  physical {d : ℝ} (hd : d ∈ Icc (1/4) (3/4)) :
    (sample d).Ordered ∧ delta (sample d) = d^4
  signs : 0 < s (sample (1/4)) ∧ s (sample (5/8)) < 0 ∧ 0 < s (sample (3/4))
  small {m : Wedge} (hm : m.Ordered) (ha : 63/128 ≤ a m) (hd : delta m ≤ 1 / 2^40) :
    coeff m ∈ Icc (-35/64) (-25/64)

structure LocusSpec : Prop where
  ratios {m : Wedge} (hm : m.Ordered) : m.Exceptional ↔ (a m, c m) ∈ locus
  dim : dimH locus = 1
  two : ∀ᶠ a : ℝ in 𝓝 (511/1024), ∃ c₁ c₂, c₁ ≠ c₂ ∧ (a,c₁) ∈ locus ∧ (a,c₂) ∈ locus
  infinity :
    ∃ f : ℝ → ℝ, (∀ᶠ c : ℝ in atTop, ∀ a : ℝ, (a,c) ∈ locus ↔ a = f c) ∧
      ∃ κ ∈ Ioo (3/32) (9/64),
        Tendsto (fun c => (1/2 - f c) * (3*c) ^ (5/9 : ℝ)) atTop (𝓝 κ) ∧
        ∃ C, IsCoeff C ∧ κ = -C (1/2, 0) / 4

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
