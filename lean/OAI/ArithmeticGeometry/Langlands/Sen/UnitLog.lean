module

public import OAI.ArithmeticGeometry.Langlands.PadicBanachLog
public import OAI.ArithmeticGeometry.Langlands.Sen.UnitLogDefs
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic

/-!
# Logarithm on the p-adic units
-/

public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen

open RingTheory.Langlands

variable {p : ℕ} [Fact p.Prime]

lemma norm_unit_pow_sub_one (x : ℤ_[p]ˣ) :
    ‖(x.val : ℚ_[p]) ^ (p - 1) - 1‖ < 1 := by
  have h : ‖x.val ^ (p - 1) - 1‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_sub, map_pow, map_one, sub_eq_zero]
    exact ZMod.pow_card_sub_one_eq_one (x.isUnit.map PadicInt.toZMod).ne_zero
  simpa using (show ‖((x.val ^ (p - 1) - 1 : ℤ_[p]) : ℚ_[p])‖ < 1 from h)

@[simp]
lemma unitLog_one : unitLog (1 : ℤ_[p]ˣ) = 0 := by simp [unitLog]

lemma unitLog_mul (x y : ℤ_[p]ˣ) :
    unitLog (x * y) = unitLog x + unitLog y := by
  rw [unitLog, unitLog, unitLog, Units.val_mul, PadicInt.coe_mul, mul_pow,
    pLog_mul p (norm_unit_pow_sub_one x) (norm_unit_pow_sub_one y), add_div]

lemma unitLog_of_near {x : ℤ_[p]ˣ} (hx : ‖(x.val : ℚ_[p]) - 1‖ < 1) :
    unitLog x = pLog (x.val : ℚ_[p]) := by
  have h := (Fact.out : p.Prime).one_lt
  rw [unitLog, pLog_pow p hx, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (by omega)

lemma continuous_unitLog : Continuous (unitLog (p := p)) := by
  have h : Continuous (fun x : ℤ_[p]ˣ ↦ (x.val : ℚ_[p]) ^ (p - 1)) :=
    ((Isometry.of_dist_eq (fun _ _ ↦ rfl) : Isometry ((↑) : ℤ_[p] → ℚ_[p])).continuous.comp
      (Units.continuous_val (M := ℤ_[p]))).pow _
  unfold unitLog
  apply Continuous.div_const
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousAt_pLog p (norm_unit_pow_sub_one x)).comp
    (f := fun x : ℤ_[p]ˣ ↦ (x.val : ℚ_[p]) ^ (p - 1)) h.continuousAt

end OAI.ArithmeticGeometry.Langlands.Sen
