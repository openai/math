module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow

/-!
# Pre-frequency comparisons

For the statistical render we place the macroscopic data at levels ≤ two.
Thus “sharp” constants can absorb any fixed bounds on this data, but not
even logarithmic factors in the large frequency.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

/-- Errors absorbable into level-two constants. -/
abbrev sharp : Budget := Budget.level 2

/-- The frequency comes after the macroscopic data. -/
class Later [Freq] : Prop where
  huge : Huge 2 Freq.N

theorem sharp_huge_iff {x : Hy ℝ} (hx : Ev (0 ≤ x)) :
    1 ≺[sharp] x ↔ Huge 2 x := by
  rw [Budget.StrictBound, sharp.bound_one, Budget.ok_level_iff]
  simp only [not_exists, not_and, ← ev_not, not_le]
  unfold Huge
  refine forall_congr' fun _ => forall_congr' fun _ => ev_iff.mp ?_
  exact hx.mono fun hi => by rw [abs_of_nonneg hi]

/-- Growth gap, e.g. for the log frequency. -/
theorem sharp_huge {x : Hy ℝ} (hx : Huge 2 x) :
    1 ≺[sharp] x :=
  (sharp_huge_iff (hx.pos.mono le_of_lt)).mpr hx

theorem sharp_powers : sharp.StdPowers 2 :=
  fun _ => Budget.level_pow

theorem sharp_exp {x : Hy ℝ} (hx : x ≲[sharp] 1) :
    Real.exp x ≲[sharp] 1 := by
  obtain ⟨c, hc, h⟩ := sharp.bound_one.mp hx
  refine sharp.bound_one.mpr ⟨Real.exp c, hc.map _, ?_⟩
  exact h.mono fun hi => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hi)

variable [Freq] [Later]

/-- Every sharp estimate is in particular a subpower estimate. -/
theorem sharp_le : sharp ≤ subpow :=
  ((Later.huge.le_subpow_iff sharp_powers).mpr (sharp_huge Later.huge)).trans
    (Later.huge.subpow_anti (by decide))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
