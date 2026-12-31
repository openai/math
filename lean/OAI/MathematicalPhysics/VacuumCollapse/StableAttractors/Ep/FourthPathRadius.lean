module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRaysScene -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.ThirdKitRulings -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

-- internal

/-!
# Radius of the bend neighborhoods

The neighborhood size needed as a parameter in later losses, entry/peel
tests etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

noncomputable section

-- begin internal

namespace Bias

open Fourth Scan Kit
variable [Epoch]

structure Room [Cur] (τ : ℝ) : Prop where
  separate : ∀ v ∈ bends, ∀ w ∈ bends, v ≠ w → 100*τ ≤ dist v.pt w.pt
  inside : ∀ w ∈ bends, Metric.closedBall w.pt (100*τ) ⊆ Wpunct 20
  link : ∀ v ∈ bends, ∀ w ∈ bends, ∀ x y, Free Region.interior.scene τ x y →
    dist x.pt v.pt ≤ 100*τ → dist y.pt w.pt ≤ 100*τ →
    w.remaining ≤ v.remaining

def Pursuit [Cur] (σ τ : ℝ) : Prop :=
  ∀ w ∈ bends, ∀ l ∈ Region.interior.rulings, ∀ u ∈ l.times, ∀ v ∈ l.times,
    dist (l.pt u) w.pt ≤ 20*σ →
    u ≤ v + σ → ∀ c : Cast, c.Ok → ¬ c.Rule → ∀ t, c.Has t →
      dist (c.pt t) (l.pt v) ≤ 20*σ → dist (c.pt t) w.pt ≤ τ

def Choice (σ : ℋ ℝ) : Prop :=
  Margin σ ∧ Cv σ 0 ∧ ∃ τ : ℋ ℝ, Margin τ ∧ Ev (Room τ) ∧ Ev (σ ≤ τ) ∧ Ev (Pursuit σ τ)

end Bias

-- end internal

/-- Radius of the bend neighborhoods. On a good epoch, a positive
inverse-subpower tending to zero, on which several bend incidence tests
work simultaneously. -/
public def bendRadius [Epoch] [Cur] : ℝ := /-impl-/
  Classical.epsilon (α := ℋ ℝ) Bias.Choice

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
