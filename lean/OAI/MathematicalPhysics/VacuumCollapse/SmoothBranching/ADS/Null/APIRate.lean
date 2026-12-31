module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate

/-!
# Exponents for the critical action estimates

Compare ADS §§X flat and ray analysis.
These are extra exponents (for powers of `N`) for the nonlinear
estimates, the partition into blocks and the various gains.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Request] [Design]

/-- Price of smoothing through the wall. -/
def Dwall : ℝ := c 3.8

/-- Exchange threshold exponent in exterior shells. -/
def Cedge : ℝ := c 4

/-- Radius threshold exponent for the core regime. -/
def Bcore : ℝ := c 4.5

/-- Exchange threshold exponent in core shells. -/
def dFlat : ℝ := 1 / (c 5.4 : ℝ)

/-- Exponent δ for enlarging shells. -/
def thicken : ℝ := 1 / (c 5.8 : ℝ)

/-- First crossing width exponent. -/
def cross₁ : ℝ := 1 / (c 6.95 : ℝ)

/-- Second crossing width exponent. -/
def cross₂ : ℝ := 1 / (c 6.98 : ℝ)

/-- Final gain in the critical action estimates. -/
def nullGain : ℝ := 1 / (c 180.9 : ℝ)

private theorem big_pos {q : ℚ} (h : Slot.Coarse q) : 0 < (c q : ℝ) :=
  Nat.cast_pos.mpr (c_pos h)

private theorem little_pos {q : ℚ} (h : Slot.Coarse q) : 0 < 1 / (c q : ℝ) :=
  one_div_pos.mpr (big_pos h)

theorem Dwall_pos : 0 < Dwall :=
  big_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)

theorem Cedge_pos : 0 < Cedge :=
  big_pos (by decide)

theorem Bcore_pos : 0 < Bcore :=
  big_pos (by norm_num [Slot.Coarse, Slot.Valid])

theorem dFlat_pos : 0 < dFlat :=
  little_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)

theorem thicken_pos : 0 < thicken :=
  little_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)

theorem cross₁_pos : 0 < cross₁ :=
  little_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)

theorem cross₂_pos : 0 < cross₂ :=
  little_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)

theorem nullGain_pos : 0 < nullGain :=
  little_pos (by norm_num [Slot.Coarse, Slot.Valid]; decide)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
