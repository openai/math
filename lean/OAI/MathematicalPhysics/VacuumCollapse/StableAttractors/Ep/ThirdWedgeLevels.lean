module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRims

/-!
# Numeral level bounds
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

theorem levMin : 0.1 ∈ levels := by norm_num [levels]
theorem levOne : 1 ∈ levels := by norm_num [levels]

/-- For example, `levN 20 : 20 ∈ levels`. -/
theorem levN (n : ℕ) [n.AtLeastTwo] (h : n ≤ 100 := by decide) :
    ofNat(n) ∈ levels := by
  change (n : ℝ) ∈ levels
  have h₂ : 2 ≤ n := Nat.AtLeastTwo.prop
  exact ⟨(by norm_num : (0.1 : ℝ) ≤ 2).trans (by exact_mod_cast h₂), by exact_mod_cast h⟩

theorem levEv (n : ℕ) [n.AtLeastTwo] (h : n ≤ 100 := by decide) :
    Ev (ofNat(n) ∈ levels) := Ev.all (levN n h)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
