module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthStd

-- internal

/-!
# Rounding and log costs

Helpers to price the number of dyadic levels and similar discreteness costs.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale

set_option autoImplicit false

variable {K : Scale} {a : ℝ} {x : ℋ ℝ}

theorem Bd.ceil (hx : K.Bd a x) (ha : 0 ≤ a) :
    K.Bd a (Nat.cast (R := ℝ) ⌈x⌉₊) := by
  refine (hx.norm.add ((K.const_bd 1).mono ha)).mono_left ?_
  evt []
  rw [Real.norm_natCast]
  exact (Nat.cast_le.mpr (Nat.ceil_mono (Real.le_norm_self _))).trans
    ((Nat.ceil_lt_add_one (norm_nonneg x)).le.trans (le_abs_self _))

theorem Mag.ceil (hx : K.Mag a x) (ha : 0 ≤ a) (hx0 : Ev (0 ≤ x)) :
    K.Mag a (Nat.cast (R := ℝ) ⌈x⌉₊) := by
  refine ⟨hx.bd.ceil ha, hx.lo.mono_left ?_⟩
  evt [hx0]
  rw [Real.norm_of_nonneg hx0, Real.norm_natCast]
  exact Nat.le_ceil _

theorem ceil_pow_mag (K : Scale) (ha : 0 ≤ a) :
    K.Mag a (Nat.cast (R := ℝ) ⌈K.val ^ a⌉₊) :=
  (K.pow_mag a).ceil ha <| Ev.all <| Real.rpow_nonneg K.pos.le _

/-- Taking a log of a moderate, non-negligible quantity costs subpower. -/
theorem Mag.log (hx : K.Mag a x) : K.Bd 0 (Real.log x) := /-impl-/ by
  have hm : K.Mag a (Real.exp (Real.log x)) := by
    refine hx.norm.congr ?_
    evt [hx.lo.ne_zero] with hn
    rw [Real.norm_eq_abs, ← Real.log_abs, Real.exp_log (abs_pos.mpr hn)]
  have h := Bd.of_tendsto (K := K) (K.mag_exp_cv_iff.mp hm)
  refine ((h.mul K.log_mag.bd).mono (zero_add _).le).congr ?_
  exact Ev.all (div_mul_cancel₀ _ (Real.log_pos K.one_lt).ne')

theorem Modt.log (hm : K.Modt x) (hn : ¬ K.Negl x) : K.Bd 0 (Real.log x) :=
  let ⟨_, h⟩ := hm.mag hn
  h.log

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale
