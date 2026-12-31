module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Menu

/-!
# Basic scale relation for emission

Two exponents in powers of the new frequency `F` of a step (ADS `demit`).
* `g = F^γ` is the frequency scale for the carriers leaving the
  final splitter (fan), and also for the primary gliders.
* `F^(-b)` is a depth-angle scale for earlier splitting.

Their ratio is fixed in the design, in terms of an integer giving
a power-law frequency separation at the splitter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

public section
noncomputable section

variable [Request] [Design] [Forecast] (page : Menu)

/-- γ, so `g = F^γ`. -/
abbrev dgamma : ℝ := (page.v 232.4 : ℝ)⁻¹

/-- b. -/
abbrev db : ℝ := dgamma page / ((c 30 : ℝ) + 13/5)

theorem dgamma_pos : 0 < dgamma page :=
  inv_pos.mpr (Nat.cast_pos.mpr (page.pos (by decide +kernel)))

theorem db_pos : 0 < db page :=
  div_pos (dgamma_pos page) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num))

theorem db_mul : db page * ((c 30 : ℝ) + 13/5) = dgamma page :=
  div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by norm_num)).ne'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
