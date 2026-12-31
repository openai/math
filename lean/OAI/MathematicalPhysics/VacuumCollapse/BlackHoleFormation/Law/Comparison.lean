module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deterministic inputs to clock inversion

`B n` is accumulated cost (log frequency gain) through `n` periods on the selected
generator. The coefficient `a` converts one period into a log curvature scale.
See VI (peak), proposition Paired Clocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology

def PositiveSteps (B : ℕ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C, ∀ᶠ n in atTop,
    c ≤ B (n+1) - B n ∧ B (n+1) - B n ≤ C

/-- Up to bounded errors, the two readings share an index visiting the entire tail. -/
structure Grid (a : ℝ) (B : ℕ → ℝ) (x z : ℝ → ℝ) (n : ℝ → ℕ) : Prop where
  visits : map n atTop = atTop
  first : (fun t => x t - a * n t) =O[atTop] (fun _ => (1 : ℝ))
  second : (fun t => z t - B (n t)) =O[atTop] (fun _ => (1 : ℝ))

/-- The measurements (log peak, log gap cost) are on that grid. -/
def PeakScale (a : ℝ) (B : ℕ → ℝ) (peak : ℝ → ℝ) : Prop :=
  ∃ n, Grid a B peak id n

/-- Positive time lapse matching log-inverse estimate `z` up to log error `C`. Thus
`exp (-C) * exp (-z) ≤ t ≤ exp C * exp (-z)`. -/
def Accurate (C t z : ℝ) : Prop := 0 < t ∧ |Real.log t + z| ≤ C

/-- Elapsed times on the emitter obey this scale. -/
def MarkScale (γ : ℝ) (E : ℝ → ℝ) : Prop :=
  ∃ C, ∀ᶠ Y in atTop, Accurate C (E Y) (Real.log Y / γ)

/-- Elapsed times on any of the paired clocks obey this scale. -/
def ClockScale (a : ℝ) (B : ℕ → ℝ) (Δ : ℝ → ℝ) : Prop :=
  ∃ C, ∀ᶠ Y in atTop, Accurate C (Δ Y) (B ⌊Real.log Y / a⌋₊)

/-- Ratio of logs used in the headline. -/
def exponent (Δ : ℝ → ℝ) (Y : ℝ) : ℝ :=
  Real.log Y / Real.log (1 / Δ Y)

def InBounds (g : ℝ → ℝ) : Prop :=
  ∃ a > (0:ℝ), ∃ b, ∀ᶠ Y in atTop, g Y ∈ Set.Icc a b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
