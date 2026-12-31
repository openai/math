module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Wave design slots

Some mnemonic slot assignments, for station parameters in ADS (particularly
chapters H–I). All fixed over the diagonal. We frequently allocate other
prices in the gaps between these. For illustration the descriptions here
omit lower-order price terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Request] [Design]

/-- Small fixed mass for the primary. -/
abbrev p₀ : ℝ := 1 / (c 11 : ℝ)

/-- Primary membrane width is about d^(1−a₀). -/
abbrev a₀ : ℝ := 1 / (c 20 : ℝ)

/-- Ordinary membrane widths range from d through d^(1+a₁). -/
abbrev a₁ : ℝ := 1 / (c 21 : ℝ)

/-- The lattice has about d^(−Jj) sites. -/
abbrev Jj : ℝ := c 80

/-- Tiny steering size d^Ar. -/
abbrev Ar : ℝ := c 100

/-- Ordinary cell scale is about d^Vv. -/
abbrev Vv : ℝ := c 110

/-- Primary cell scale is about d^Bb. -/
abbrev Bb : ℝ := Vv / p₀

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
