module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Depth exponents in the annular construction

See ADS `dann`. The seal for year `i` comes with a lip at depth
`a = X^(-10)` and continues as far as the G-wave splice at depth
comparable to `W = D₀²`, where
`D₀ = X^(-c 63)`. Here `X` is the starting frequency of year `i`.
Dimensions below are positive cost *exponents*, in units for which
`X` costs `x`.

`zeta` provides some slack for the regularity estimates on arc waves,
particularly near junction stations in the corridors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Depth

set_option autoImplicit false

public section
noncomputable section

/-- Lip depth. -/
abbrev lip (x : ℝ) : ℝ := x * 10

variable [Request] [Design]

/-- Large absolute exponent. -/
abbrev U : ℕ := c 63

/-- Length scale of long G-chords. -/
abbrev D0 (x : ℝ) : ℝ := x * U

/-- G-splice depth. -/
abbrev W (x : ℝ) : ℝ := 2 * D0 x

/-- Pitch at G-splice. -/
abbrev pitch (x : ℝ) : ℝ := D0 x / 10

variable [Forecast]

/-- Allowance for radial regularity loss on arcs. -/
abbrev zeta (m : Menu) : ℝ := 1 / m.v 243.2

/-- Built-in radial regularity loss on arcs. -/
abbrev zetaA (m : Menu) : ℝ := 1 / m.v 243.4

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Depth
