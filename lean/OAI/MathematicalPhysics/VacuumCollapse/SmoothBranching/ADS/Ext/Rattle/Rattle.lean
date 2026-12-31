module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBasePrice

/-!
# A Weyl differencing input for arithmetic tuning

This supplies the finite-grid rounding used in lifting the station data (e.g.
ADS, `jfabric`, "Integral lifting"). The displacement is tiny but still contains
polynomially many grid points. With enough independent curves and sufficient
control of the Taylor coefficients, the precision of rounding can be far
better than the mesh spacing.

The input curves are just the nonconstant parts of Taylor polynomials, with
the truncation error handled by the caller. No hypotheses on the coefficients
beyond the truncation degree are needed, nor a uniformity hypothesis on how
the coefficients are presented.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

section

variable [Zoom]

/-- Degree used with the requested precision `b`. -/
abbrev degree (b : ℕ) := 60 * b

/-- Nonconstant part. -/
def value (b : ℕ) (c : ℕ → K) (t : K) : K :=
  ∑ r ∈ Finset.Icc 1 (degree b), c r * t ^ r

/-- Price window and adjacent-ratio estimate. The latter ensures the terms
beyond a chosen degree are still smaller on the displacements in use. -/
structure Window (b low : ℕ) (w : ℝ) (c : ℕ → K) : Prop where
  price : ∀ r, low ≤ r → r ≤ degree b → Price (-w * r / 1000000) (c r)
  lowPrice : ∀ r, low ≤ r → r ≤ degree b → Low (w * r / 1000000) (c r)
  ratio : ∀ r, low ≤ r → r < degree b → Price (-w / 1000) (c (r + 1) / c r)

/-- Admissible displacement in units of the mesh spacing `mon (w*s)`.
The physical displacement is bounded at price `w*d`. -/
def Admissible (w s d : ℝ) (k : K) : Prop :=
  IntK k ∧ |k| ≤ mon (w * (d - s))

end

/-- The exponents are chosen to have some slack. -/
class Law : Prop where
  /-- Tuning near the central value. -/
  tune [Zoom] {w : ℝ} (hw : 0 < w) {b n : ℕ} (hb : 10000 ≤ b) (hn : 2 ^ (1000 * b) ≤ n)
      {d : ℝ} (hd : d = 0.1 ∨ d = 0.15)
      (c : Fin n → ℕ → K) (hc : ∀ i, Window b 1 w (c i))
      (z : K) (hz : Price (w * (d + 0.02)) z) :
    ∃ k : Fin n → K, (∀ i, Admissible w 0.35 d (k i)) ∧
      Price (w * b) ((∑ i, value b (c i) (mon (w * 0.35) * k i)) - z)
  /-- Tuning modulo a tiny period. No price window on the linear term. -/
  tune_mod [Zoom] {w : ℝ} (hw : 0 < w) {b n : ℕ} (hb : 10000 ≤ b) (hn : 2 ^ (1000 * b) ≤ n)
      (c : Fin n → ℕ → K) (hc : ∀ i, Window b 2 w (c i))
      (z period : K) (hp : Price (w * 1900) period) (hl : Low (w * 2100) period) :
    ∃ (k : Fin n → K) (l : K), (∀ i, Admissible w 0.491 0.489 (k i)) ∧ IntK l ∧
      Price (w * b)
        ((∑ i, value b (c i) (mon (w * 0.491) * k i)) - z - l * period)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rattle
