module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterMeter
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Rate comparisons for activation

Prices from the current year and next year. Cf. ADS breact.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rates

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open Year Counter

noncomputable section
open scoped RealArith

variable [Request] [Design] [Forecast] (y : Year) (k : Rank) {i j : Rank}

theorem p_zero : y.p 0 = y.f * y.menu.v 234.5 := by
  simp [Year.p]

theorem p_pos : 0 < y.p k :=
  mul_pos (mul_pos y.f_pos (Nat.cast_pos.mpr <| Menu.pos _ (by decide +kernel)))
    (pow_pos (by rarith) _)

theorem cheap_eq : y.cheap k = y.p k / 10^14 :=
  rfl

theorem P_eq : y.P k = y.p k * 10^15 :=
  rfl

theorem cheap_pos : 0 < y.cheap k := by
  rw [cheap_eq]
  rarith [p_pos y k]

theorem P_pos : 0 < y.P k := by
  rw [P_eq]
  rarith [p_pos y k]

theorem p_gap (h : i < j) : 10^32 * y.p i ≤ y.p j :=
  calc
    10^32 * y.p i
        = y.p 0 * (10^32)^(i.val + 1) := by
          rw [p_zero, pow_succ _ i.val, ← mul_assoc _ _ (10^32 : ℝ), mul_comm _ (10^32 : ℝ)]
    _ ≤ y.p 0 * (10^32)^j.val :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by rarith) h) (p_pos _ _).le
    _ = y.p j := by rw [p_zero]

theorem p_mono : Monotone y.p := fun i j hij => by
  obtain h | rfl := hij.lt_or_eq
  · rarith [p_pos y i, p_gap y h]
  · exact le_rfl

theorem p_min : y.p 0 ≤ y.p k :=
  p_mono y (Fin.zero_le _)

theorem cheap_mono : Monotone y.cheap := fun _ _ h =>
  div_le_div_of_nonneg_right (p_mono y h) (by rarith)

theorem cheap_min : y.cheap 0 ≤ y.cheap k :=
  cheap_mono y (Fin.zero_le _)

theorem P_mono : Monotone y.P := fun _ _ h =>
  mul_le_mul_of_nonneg_right (p_mono y h) (by rarith)

theorem P_max : y.P k ≤ y.P 31 :=
  P_mono y k.is_le

theorem cheap_P : y.cheap k < y.p k ∧ y.p k < y.P k := by
  rw [cheap_eq, P_eq]
  exact ⟨by rarith [p_pos y k], by rarith [p_pos y k]⟩

theorem stop_lower : 57 * y.p k ≤ y.stop k := by
  unfold stop
  split
  · exact le_rfl
  · rarith [p_pos y k, P_eq y k]

theorem stop_le : y.stop k ≤ 11 * y.P k := by
  unfold stop
  split
  · rarith [p_pos y k, P_eq y k]
  · exact le_rfl

theorem gain : y.output k + y.p k ≤ y.stop k := by
  unfold output stop
  split
  · rarith
  · rarith [(cheap_P y k).2]

theorem entry_gap (h : i < j) : 1000 * y.P i ≤ y.cheap j := by
  rw [cheap_eq, P_eq]
  rarith [p_gap y h]

theorem skip (h : i < j) : 90 * y.stop i < y.cheap j := by
  rarith [entry_gap y h, stop_le y i, P_pos y i]

theorem stop_pos : 0 < y.stop k := by
  rarith [stop_lower y k, p_pos y k]

theorem stop_mono : StrictMono y.stop := fun i j hij => by
  rarith [skip y hij, (cheap_P y j).1, stop_lower y j, p_pos y j]

theorem stop_max : y.stop k ≤ y.stop 31 :=
  (stop_mono y).monotone k.is_le

set_option exponentiation.threshold 4096 in
private theorem factor : (10^32 : ℝ)^31 ≤ y.menu.v 235 := by
  have h : (10^32)^31 ≤ y.menu.v 235 :=
    (le_of_lt (by decide : (10^32 : ℕ)^31 < 2^4096)).trans
      ((Slot.base_step _).le.trans (Menu.start _ (by decide)))
  exact_mod_cast h

private theorem ceiling : y.p 31 ≤ y.f * y.menu.v 236 :=
  calc
    y.p 31
        ≤ y.f * y.menu.v 234.5 * y.menu.v 235 :=
          mul_le_mul_of_nonneg_left (factor y) (by rw [← p_zero]; exact (p_pos _ _).le)
    _ ≤ _ := by eprice [y.pos]

theorem cap_gap : 10^50 * y.P 31 < y.cap :=
  calc
    _ ≤ y.f * y.menu.v 236 * 10^65 := by rarith [ceiling y, P_eq y 31]
    _ < _ := by eprice [y.pos]

theorem x_gap : 10^50 * y.x < y.cheap 0 := by eprice [y.pos]

theorem f_gap : 10^50 * y.f < y.cheap 0 := by eprice [y.pos]

section Long

abbrev Pair (y z : Year) : Prop := Mileage.Long ⟨y, z⟩

variable {y z : Year}

theorem leap (h : Pair y z) : 10^50 * y.P 31 < z.cheap 0 := by
  calc
    _ ≤ y.f * y.menu.v 236 * 10^65 := by rarith [ceiling y, P_eq y 31]
    _ < y.f * y.menu.v 240 := by eprice [y.pos]
    _ ≤ z.x * z.menu.v 240 := by
      rw [show z.x = y.f from h.2]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr <| h.1.le _) y.f_pos.le
    _ < _ := by eprice [z.pos]

theorem dues_gap (h : Pair y z) : 10^50 * z.dues < y.cheap 0 := by
  calc
    _ ≤ 10^50 * (y.f * ((y.menu.v 220 : ℝ) + 1)) := by
          rw [show y.f = z.x from h.2.symm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by exact_mod_cast h.1.small 220) z.pos.le) (by rarith)
    _ < _ := by eprice [y.pos]

theorem cap_depth (h : Pair y z) : 10^50 * z.cap < y.x * y.depth := by
  apply lt_of_le_of_lt (b := y.f * (y.menu.v 240 + 1 : ℝ) * ((y.menu.v 241 : ℝ) + 1) * 10^50)
  · rw [mul_comm (10^50 : ℝ), show y.f = z.x from h.2.symm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast h.1.small 240) z.pos.le)
        (by exact_mod_cast h.1.small 241) (by positivity)
        (mul_nonneg z.pos.le (by positivity))) (by rarith)
  · eprice [y.pos]

theorem cap_steps (h : Pair y z) : 10^50 * z.cap < y.x * y.steps :=
  (cap_depth h).trans (by eprice [y.pos])

end Long

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rates
