module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Slots
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Proto-frame

For constructing systems in an ordinary frame `F` by selection, first
set up data in a larger frame `F.proto`. This includes extra slots
for independent repetitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter Topology Selection

namespace Selection.Slot

open Combinatorics.Langlands

/-- Extra slots: multiplicity factor in proto-frame. -/
def count (n : ℕ) : ℕ+ := ⟨n.factorial * 2^(2^n : ℕ), by positivity⟩

theorem count_real (n) : (count n : ℝ) = n.factorial * 2^(2^n : ℕ) := by
  simp [count]

theorem tendsto_card (t : Time) :
    Tendsto (fun n => Fintype.card (Slot t n) / (count n : ℝ)) atTop (𝓝 t.val) := by
  apply (tendsto_scaledNat t.property.le).congr'
  filter_upwards [copies_eq t] with n hn
  simp [Slot, Bits, Dim, hn, count_real]
  rw [mul_div_mul_right _ _ (by positivity)]

theorem count_small :
    Tendsto (fun n : ℕ => Real.log (count n) / n.factorial) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n : ℕ => Real.log n.factorial / n.factorial) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)
  have h₂ := (FloorSemiring.tendsto_pow_div_factorial_atTop (2:ℝ)).mul_const (Real.log 2)
  rw [zero_mul] at h₂
  rw [← add_zero 0]
  apply (h₁.add h₂).congr
  intro n
  rw [count_real, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_pow, Nat.cast_ofNat, add_div, ← div_mul_eq_mul_div]

theorem card_small (t : Time) :
    Tendsto (fun n : ℕ => Real.log (Fintype.card (Slot t n)) / n.factorial)
      atTop (𝓝 0) := by
  have h := ((tendsto_card t).log t.property.ne').div_atTop
    (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop)
  rw [← add_zero 0]
  apply (h.add count_small).congr
  intro n
  dsimp only [Function.comp_apply]
  rw [Real.log_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by positivity), sub_div, sub_add_cancel]

end Selection.Slot

namespace OrdFrame

/-- Enlarge by extra slots. -/
abbrev proto (F : OrdFrame) : OrdFrame where
  U := F.U
  free := F.free
  M n := F.M n * Slot.count n
  small := by
    rw [← add_zero 0]
    apply (F.small.add (Slot.count_small.mono_left F.free)).congr
    intro n
    rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

@[simp] theorem proto_U (F : OrdFrame) : F.proto.U = F.U := rfl

theorem proto_M (F : OrdFrame) (n) : F.proto.M n = F.M n * Slot.count n := rfl

theorem proto_R (F : OrdFrame) (n) :
    F.proto.R n = F.R n * Slot.count n := by
  simp [R, mul_assoc]

end OrdFrame

end OAI.NumberTheory.Langlands.ArithmeticIntersections
