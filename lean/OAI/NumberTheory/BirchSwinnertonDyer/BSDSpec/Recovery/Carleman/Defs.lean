module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Recovery.Carleman.Chart

open Complex Filter Set
open scoped Real Topology

/-- Quadrant and sector; cubing carries the former onto the latter. -/
def quad : Set ℂ := {b | 0 < b.re ∧ b.im < 0}
def sector : Set ℂ := {p | p.re < 0 ∨ p.im < 0}

open Classical in
def root3 (p : ℂ) : ℂ :=
  if h : ∃ b ∈ quad, b^3 = p then h.choose else 0

/-- Union of the right half-plane and the open unit disk. -/
def domain : Set ℂ := {t | ‖t‖ < 1 ∨ 0 < t.re}

/-- Send domain into sector. -/
def frac (t : ℂ) := (t - I) / (t + I)

def w (t : ℂ) := root3 (frac t)

def g (t : ℂ) := 2 * I / 3 * ((1 + w t ^ 2) / (1 - w t ^ 2))

def chart (h : ℝ) (z : ℂ) := (z - 1) / (h - 1 : ℝ)

/-- Signed clearance at unit scale. -/
def clear (t : ℂ) := max (1-‖t‖) t.re

def mask (h : ℝ) (t : ℂ) :=
  max 0 (min 1 (min (8*h^2*clear t - 1) (6*h^2-‖t‖)))

def masked (h : ℝ) (t : ℂ) : ℂ := mask h t * g t

end BSDSpec.Recovery.Carleman.Chart

namespace BSDSpec.Recovery.Carleman

def rawV (H N : ℕ) (z : ℂ) : ℂ :=
  if 1000 ≤ H ∧ 2 ≤ N ∧ N ≤ H^2 then
    ((H - 1 : ℝ) * Real.log N : ℝ) * Chart.masked H (Chart.chart H z)
  else 0

end BSDSpec.Recovery.Carleman

end OAI.NumberTheory.BirchSwinnertonDyer
