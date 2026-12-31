module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsJacMode
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsBasics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit

/-!
# Approximate Jacobi columns

Patched probes for the low-frequency block in the reversal.
Compare ADS Ysoft (especially the secular reduction).

* `Angel`: the columns and secular image estimate.
* `prize`: analyzing a force with them.
* `valve`, `oddTune`: convenient filters for kick calculations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Micro Years Wave.WStable Action
open scoped FastInstances FastInstances.Normed FastInstances.Euclidean

variable [Request] [Design]

def valve [Moment] : Tune.Op :=
  Tune.cut (mid ^ (0.1 : ℝ))

def oddTune [Moment] : Tune.Op :=
  (2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ Tune - Tune.inv)

variable [Scene]

abbrev HCal := [UIdx] → Cal
abbrev HTune := [UIdx] → Tune

class Angel where
  angel [UIdx] : Cal → Wave

export Angel (angel)

section
variable [Angel]

def prize [UIdx] : Wave →ₗ[ℂ] Tune := pickup angel

class AngelOK [Kit] [Dial] [Rack] : Prop where
  smooth (i : HCal) : Full (angel i)
  price (i : HCal) : OBall coarse (full 8) (angel i) 1
  cone : Ev (∀ i, InCone 0.1 (angel i))
  tt : Ev (∀ i, IsTT (angel i))
  mirror : Ev (∀ i, reflectWave .wall (angel i) = angel i)
  real : Ev (∀ i, cbar (angel i) = angel i.flip)
  close : Ev (∀ i t, wnorm (spat 2) (atTime (angel i - note i.tone) t) ≤ M ^ (0.41 : ℝ))
  image : Ev (∀ (i : Cal) (t : ℝ), i.vol ≤ mid / 2 → |t| ≤ M ^ (-1.0015 : ℝ) →
    wnorm 1 (atTime (opPi (angel i)) t - mixAt t (spool.B t (Tune.one i))) ≤ M ^ (1.2 : ℝ))

end

/-- This allows unrestricted use of hyper-indices `HCal`. -/
theorem cal_nonempty [UIdx] : Nonempty Cal := by
  have h : 2 ≤ S 181 :=
    calc
      _ ≤ Request.k + 1 := Nat.succ_le_succ Request.pos
      _ ≤ Slot.step Request.k := Slot.lt_step _
      _ ≤ _ := S_start (by decide)
  have g : 2 * S 181 ≤ S 600 :=
    calc
      _ ≤ S 181 ^ 2 := by rw [sq]; gcongr
      _ ≤ S 181 ^ (S 181 + 2 ^ 4096) := pow_le_pow_right₀ (by omega) (Nat.le_add_right_of_le h)
      _ ≤ _ := (Slot.pow_step _).le.trans (S_step (by decide) (by decide) (by decide))
  rw [S_eq_c (q := 181) (by decide)] at g h
  have hi : (0 : ℝ) < c 181 := Nat.cast_pos.mpr (by omega)
  have hr : 2 ≤ (S 600 : ℝ) / c 181 := (le_div_iff₀ hi).mpr (by exact_mod_cast g)
  have hb : 1 ≤ -Real.log d := by simpa only [pow_zero] using Scene.tiny.log (Nat.zero_le _)
  have three : 3 ≤ mid := by
    rw [mid, chi, Real.rpow_def_of_pos M_pos, M, Real.log_rpow d_pos]
    refine (le_trans ?_ (Real.add_one_le_exp 2)).trans (Real.exp_le_exp.mpr ?_)
    · norm_num
    · calc
        2 = 2 * 1 := (mul_one _).symm
        _ ≤ (S 600 : ℝ) / c 181 * -Real.log d := mul_le_mul hr hb zero_le_one (by positivity)
        _ = _ := by ring
  exact ⟨⟨(.pos, ⟨0, 0, 0⟩), by change ((3 : ℕ) : ℝ) ≤ mid; exact_mod_cast three⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
