module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request
import OAI.NumberTheory.Langlands.Profile.ColoredMass
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Mass formulas for motion requests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Request

variable {F : GField} (r : Request F)

theorem leg_step (p k h s) : (r.leg p k h s).Step :=
  Profile.step_bar _ _ .of_discrete _

namespace Fits

variable {r} {p : ℕ} {w : ℝ} (hr : r.Fits p w)
include hr

theorem base_pos : 0 < r.a := hr.slope.trans_le hr.taper

theorem area_pos : 0 < r.area := div_pos hr.len (Nat.cast_pos.mpr F.d_pos)

theorem width_pos : 0 < w :=
  (add_pos_of_nonneg_of_pos r.A.mass_nonneg (mul_pos hr.base_pos hr.area_pos)).trans hr.slack

theorem rate_pos : 0 < r.rate p :=
  mul_pos (mul_pos hr.slope (Real.exp_pos _)) (hr.len.trans_le hr.short)

theorem step_level (k h s) : (r.level p k h s).Step := hr.step.add (r.leg_step ..)

theorem leg_mass (k h s) :
    (r.leg p k h s).mass = max (r.a - r.b * s) 0 * r.area := by
  rw [leg, Profile.mass_single, add_sub_cancel_left, max_eq_left hr.len.le, F.card_G, area,
    mul_comm]

theorem level_mass_zero (k h) :
    (r.level p k h 0).mass = r.A.mass + r.a * r.area := by
  rw [level, Profile.mass_add, hr.leg_mass, mul_zero, sub_zero, max_eq_left hr.base_pos.le]

theorem level_mass_lt (k h) {s : ℝ} (hs : 0 ≤ s) : (r.level p k h s).mass < w := by
  rw [level, Profile.mass_add, hr.leg_mass]
  refine lt_of_le_of_lt ?_ hr.slack
  gcongr

  · exact hr.area_pos.le
  · exact max_le (sub_le_self _ (mul_nonneg hr.slope.le hs)) hr.base_pos.le

theorem level_mass (k h) {s : ℝ} (hs : s ≤ 1) :
    (r.level p k h s).mass = r.A.mass + (r.a - r.b * s) * r.area := by
  rw [level, Profile.mass_add, hr.leg_mass, max_eq_left]
  exact sub_nonneg.mpr ((mul_le_of_le_one_right hr.slope.le hs).trans hr.taper)

theorem leg_antitone (k h) : Antitone (r.leg p k h) := by
  intro s t hst z
  simp only [leg, Profile.colored, Profile.coe_bar, Set.indicator]
  split
  · have := hr.slope
    gcongr
  · exact le_rfl

theorem level_antitone (k h) : Antitone (r.level p k h) :=
  fun _ _ hst => add_le_add le_rfl (hr.leg_antitone k h hst)

end Fits

end Request

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
