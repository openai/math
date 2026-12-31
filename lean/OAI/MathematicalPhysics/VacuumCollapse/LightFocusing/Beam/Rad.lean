module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Fractional radii for the packed atlas
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Fraction of an atlas disk radius, strictly between zero and one. -/
abbrev Rad : Type := Set.Ioo (0 : ℝ) 1

namespace Rad

theorem lt_one (r : Rad) : (r : ℝ) < 1 := r.prop.2

/-- Disk containing the window support. -/
def core : Rad := ⟨0.5, by constructor <;> norm_num⟩

/-- The reach of unpacking: plateau radius between core and wide. -/
def reach : Rad := ⟨0.55, by constructor <;> norm_num⟩

/-- Larger disk for reading unwindowed fields. -/
def wide : Rad := ⟨0.6, by constructor <;> norm_num⟩

/-- Still larger disk for checking overlap compatibility. -/
def buffer : Rad := ⟨0.7, by constructor <;> norm_num⟩

theorem core_lt_reach : core < reach := by
  change (0.5 : ℝ) < 0.55
  norm_num

theorem reach_lt_wide : reach < wide := by
  change (0.55 : ℝ) < 0.6
  norm_num

theorem core_lt_wide : core < wide := core_lt_reach.trans reach_lt_wide

theorem wide_lt_buffer : wide < buffer := by
  change (0.6 : ℝ) < 0.7
  norm_num

theorem core_lt_buffer : core < buffer := core_lt_wide.trans wide_lt_buffer

theorem buffer_ok : (buffer : ℝ) ≤ 0.9 := by norm_num [buffer]

theorem wide_ok : (wide : ℝ) ≤ 0.9 := by norm_num [wide]

end Rad

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
