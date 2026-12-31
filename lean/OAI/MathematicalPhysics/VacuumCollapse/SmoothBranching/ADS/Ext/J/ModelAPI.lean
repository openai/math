module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.JPlane

/-!
# The real model: criteria and stability

ADS, "Interaction conditions on a glider"; "Local model and hypotheses".

* Calculus for oscillator data.
* Openness of the interaction hypothesis.
* Stability through spiking of the sign and longitudinal mean conditions.
* Reference logarithmic example for those stable conditions.

We collect these results in the interface `ModelTheory`. The real model
is used not only for the original construction of good gliders, but also
as the standard part when checking the interaction hypothesis and
applying it to waves on the current Penrose plane.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Model

/-- Constant model at the unit circular orbit of the logarithmic potential. -/
def logarithm : Model where
  A _ := 1
  B _ := 2
  C _ := 2
  ρ _ := (Real.sqrt (Real.sqrt 2))⁻¹
  ξ _ := 1

/-- Tests not involving nonconstancy or separation. -/
structure SignTest (p : Model) : Prop where
  c_neg : p.c < 0
  κ_pos : 0 < p.κ
  Φ_gt : 1.40 < p.Φ
  Φ_lt : p.Φ < 1.45
  gMean_ne : p.gMean ≠ 0

/-- Closeness through order six. -/
def C6Close (p q : Model) (ε : ℝ) : Prop :=
  ∀ s j, j ≤ 6 →
    |iteratedDeriv j p.A s - iteratedDeriv j q.A s| ≤ ε ∧
    |iteratedDeriv j p.B s - iteratedDeriv j q.B s| ≤ ε ∧
    |iteratedDeriv j p.C s - iteratedDeriv j q.C s| ≤ ε ∧
    |iteratedDeriv j p.ρ s - iteratedDeriv j q.ρ s| ≤ ε ∧
    |iteratedDeriv j p.ξ s - iteratedDeriv j q.ξ s| ≤ ε

/-- Bounds independent of spiking strengths. No bound on `C`,
nor derivative of `B`. -/
def Bound (p : Model) (M : ℝ) : Prop :=
  ∀ s,
    |p.A s| ≤ M ∧
    |p.B s| ≤ M ∧
    |p.ρ s| ≤ M ∧
    |p.ξ s| ≤ M ∧
    |deriv p.A s| ≤ M ∧
    |deriv p.ρ s| ≤ M ∧
    |deriv p.ξ s| ≤ M ∧
    |(p.A s)⁻¹| ≤ M ∧
    |(p.ρ s)⁻¹| ≤ M

/-- Weak closeness away from the two crossings. -/
def CloseOff (p q : Model) (ε : ℝ) : Prop :=
  ∀ s, (ε ≤ s ∧ s ≤ Real.pi - ε ∨ Real.pi + ε ≤ s ∧ s ≤ 2 * Real.pi - ε) →
    |p.A s - q.A s| ≤ ε ∧
    |p.B s - q.B s| ≤ ε ∧
    |p.ρ s - q.ρ s| ≤ ε ∧
    |p.ξ s - q.ξ s| ≤ ε ∧
    |deriv p.A s - deriv q.A s| ≤ ε ∧
    |deriv p.ρ s - deriv q.ρ s| ≤ ε ∧
    |deriv p.ξ s - deriv q.ξ s| ≤ ε

/-- Inverse Floquet clock. -/
def iθ (p : Model) : ℝ → ℝ := Function.invFun p.θ

/-- Bundle of identities and regularity results used in the real analysis
of waves on the plane. -/
structure Calculus (p : Model) : Prop where
  Φ_pos : 0 < p.Φ

  k : Reg p.k
  f : Reg p.f
  d : Reg p.d
  E : Reg p.E
  d_deriv (s : ℝ) : deriv p.d s = p.D s / p.ρ s ^ 2
  D_deriv (s : ℝ) : deriv p.D s = p.ρ s * p.f s - p.d s / p.ρ s ^ 2
  D_smooth : ContDiff ℝ 7 p.D
  D_odd : Function.Odd p.D
  D_periodic : Function.Periodic p.D (2 * Real.pi)

  ψ_smooth : ContDiff ℝ 7 p.ψ
  ψ_deriv (s : ℝ) : deriv p.ψ s = 1 / p.ρ s ^ 2
  ψ_odd : Function.Odd p.ψ
  ψ_quasi (s : ℝ) (m : ℤ) : p.ψ (s + m * (2 * Real.pi)) = p.ψ s + m * (p.Φ * (2 * Real.pi))

  W_smooth : ContDiff ℝ 7 p.W
  W_deriv (s : ℝ) : deriv p.W s = 1 / p.A s ^ 2 - p.f s * p.ξ s
  W_odd : Function.Odd p.W
  W_quasi (s : ℝ) (m : ℤ) : p.W (s + m * (2 * Real.pi)) = p.W s + m * (p.c * (4 * Real.pi))

  S_smooth : ContDiff ℝ 7 p.S
  S_deriv (s : ℝ) : deriv p.S s = p.B s / p.A s
  S_odd : Function.Odd p.S
  S_quasi (s : ℝ) (m : ℤ) : p.S (s + m * (2 * Real.pi)) = p.S s + m * ((-p.Ω) * (2 * Real.pi))

  θ_smooth : ContDiff ℝ 7 p.θ
  θ_deriv (s : ℝ) : deriv p.θ s = 1 / p.ρ s ^ 2 / p.Φ
  θ_odd : Function.Odd p.θ
  θ_quasi (s : ℝ) (m : ℤ) : p.θ (s + m * (2 * Real.pi)) = p.θ s + m * (2 * Real.pi)

  iθ_smooth : ContDiff ℝ 7 p.iθ
  iθ_deriv (s : ℝ) : deriv p.iθ s = p.ρ (p.iθ s) ^ 2 * p.Φ
  iθ_odd : Function.Odd p.iθ
  iθ_quasi (s : ℝ) (m : ℤ) : p.iθ (s + m * (2 * Real.pi)) = p.iθ s + m * (2 * Real.pi)

  θ_strictMono : StrictMono p.θ
  θ_bijective : Function.Bijective p.θ
  θ_iθ (s : ℝ) : p.θ (p.iθ s) = s
  iθ_θ (s : ℝ) : p.iθ (p.θ s) = s

  ground_smooth : ContDiff ℝ 5 p.ground
  ground_periodic : p.c ≠ 0 → Function.Periodic p.ground (2 * Real.pi)
  ground_rev (s : ℝ) : p.ground (-s) = star (p.ground s)

end Model

open Model

/-- Criteria, stability, and calculus on the standard part model. -/
class ModelTheory : Prop where
  calculus {p : Model} (hp : p.Valid) : p.Calculus
  jcond_open {p : Model} (hp : p.JCond) :
    ∃ ε > 0, ∀ q : Model, q.Valid → p.C6Close q ε → q.JCond
  signs_open {p : Model} (hp : p.Valid) (hs : p.SignTest) (M : ℝ) :
    ∃ ε > 0, ∀ q : Model, q.Valid → q.Bound M → p.CloseOff q ε → q.SignTest
  log_valid : logarithm.Valid
  log_signs : logarithm.SignTest

namespace Model.Valid
export ModelTheory (calculus)
end Model.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
