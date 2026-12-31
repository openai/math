module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PhysicalCascade.ResponseSwitch
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution

/-!
# Passive test in an ink chamber

Interface within Paper IV. `Well.Filled` expresses availability of
the passive comparison in the chamber coordinates, including any extra
gains on reserve footprints. This is before posing; all the chamber has
to know of the pose is the prices it must pay.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PhysicalCascade.Well

open Analysis.AsymptoticField Set
open scoped FastVector ContDiff

variable [Scale] [p : Params]

/-- Cost on passive derivatives for the energy test, and passive gain. -/
abbrev tank (i : ℕ) := Real.exp (vpow 0.0011 i)
abbrev gain (i : ℕ) := Real.exp (xFund i ^ (0.11 : ℝ))

structure Feed (i : ℕ) (d : Flow) (σ : ℝ) : Prop where
  smooth : SpatiallyPeriodic ∞ (cash 218 i) d
  sol : coordDivergence d = 0
  jet : JetBoundOn 4 1 1 d univ (high 952 i)
  sup : ∀ y, ‖d y‖ ≤ σ

/-- Passive comparison for a datum d of sup cost σ. -/
structure Travels (i : ℕ) (a b : ℝ) (κ : ℝ → ℝ) (v : ℝ → Flow)
    (d : Flow) (σ : ℝ) (g : ℝ → Flow) : Prop where
  init : g a = d
  pde : VorticityEquation κ v 0 g (Icc a b)
  sup : ∀ t ∈ Icc a b, ∀ y, ‖g t y‖ ≤ gain i * σ
  jet : ∀ t ∈ Icc a b, JetBoundOn 4 1 1 (g t) univ (tank i)
  dot : ∀ t ∈ Ico a b, ∀ y,
    ‖κ t • coordLaplacian (g t) y - lieTwo (v t) (g t) y‖ ≤ tank i

/-- Available responses before posing; guards can add protected prices on the output.
For Paper V we also want responses to small sources introduced *during* the arc,
though not with protected prices. It suffices to start with a little run time
left, letting us use the same heater-based derivative estimates. -/
def Filled (i : ℕ) (a b : ℝ) (κ : ℝ → ℝ) (v : ℝ → Flow)
    (guards : Flow → Flow → Prop := fun _ _ => True) : Prop :=
  ∀ r, a ≤ r → r = a ∨ (vpow 1 i)⁻¹ ≤ b - r →
    ∀ d, ∀ σ ∈ Icc (0 : ℝ) 1, Feed i d σ →
      ∃ g, Travels i r b κ v d σ g ∧ (r = a → guards d (g b))

abbrev floorCost (i : ℕ) := Real.exp (-10 * yFund i)

def beforeDonation [Markers] (i : ℕ) (d e : Flow) : Prop :=
  ∀ τ ∈ Icc (floorCost i) 1, (∀ y ∈ clean i 0.48, ‖d y‖ ≤ τ) →
    (∀ y ∈ clean i 0.19 \ eclipse i, ‖e y‖ ≤ gain i * τ) ∧
    (∀ y ∈ protectedBall i 0.010, ‖e y‖ ≤ 4 * τ)

def afterDonation (i : ℕ) (d e : Flow) : Prop :=
  ∀ τ ∈ Icc (floorCost i) 1,
    ((∀ y ∈ clean i 0.18, ‖d y‖ ≤ τ) →
      ∀ y ∈ clean i 0.141, ‖e y‖ ≤ gain i * τ) ∧
    ((∀ y ∈ protectedBall i 0.009, ‖d y‖ ≤ τ) →
      ∀ y ∈ protectedBall i 0.004, ‖e y‖ ≤ 4 * τ)

end StableCascade.PhysicalCascade.Well

end

end OAI.MathematicalPhysics.NavierStokes
