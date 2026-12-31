module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs

/-!
# Temporal bands

For qpre's high step, we cut into finitely many temporal bands. The calculus
can be stated without transforms, by physical-space convolution against a
family of kernels. This works on pulses and also on nondecaying data (for
instance with deck repetitions).

Definitions below are meant for use on liftable functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom] {A : Type}

/-- Holomorphic through width `h`: no frequency costs higher than `h`. -/
def TimeHol [Arcs A] (h : ℝ) (f : K → A) : Prop :=
  ∀ t, Hol f (kBall h t)

/-- Convolution kernel specification, at unit width. -/
structure IsGasket (g : K → K) : Prop where
  lifts : Lifts g
  hol : TimeHol 0 g
  price (u) : Price 0 (g u)
  support (u) : g u ≠ 0 → |u| ≤ 1
  even (u) : g (-u) = g u
  integral : (∫ᶻ u in -1..1, g u) = 1
  moment (n : ℕ) : (∫ᶻ u in -1..1, g u * u ^ (n+1)) = 0

/-- Fixed kernel. -/
def gasket : K → K := Classical.epsilon IsGasket

variable [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

/-- Low-pass through `q`. Meets frequencies costing at most `q`; identity
on frequencies costing strictly less. -/
def LP (q : ℝ) (f : K → A) (t : K) : A :=
  ∫ᶻ u in -1..1, gasket u • f (t - mon q * u)

/-- No frequencies costing strictly less than `l`. -/
def Gap (l : ℝ) (f : K → A) : Prop :=
  ∀ q < l, LP q f = 0

/-- A band, optionally with lower cutoff. -/
structure TimeBand (lower : Bool) (l h : ℝ) (f : K → A) : Prop where
  gap : lower → Gap l f
  hol : TimeHol h f

/-- Lop off the low frequencies and take a primitive.
Used on a band strictly above `q`, as the band-preserving primitive. -/
def lop (q : ℝ) (f : K → A) (t : K) : A :=
  ∫ᶻ u in -1..1, (gasket u * (mon q * u)) • (∫ᶻ v in 0..1, f (t - mon q * u * v))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse
