module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.WireBasic
import Mathlib.Data.Nat.Cast.Field

/-! # Rational binary wires -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock

open Filter Topology
open scoped NNRat

variable {I : Type} (c : Clock I)

def bits (t : ℚ≥0) (i : I) : ℕ := t.num * ((c.n i)^2 / t.den)

@[simp] theorem bits_one (i : I) : c.bits 1 i = (c.n i)^2 := by
  simp [bits]

theorem eventually_bits (t : ℚ≥0) :
    ∀ᶠ i in c.U.f, (c.bits t i : ℝ) = t * (c.n i : ℝ)^2 := by
  filter_upwards [c.dvd _ t.den_pos] with i hi
  have hd : t.den ∣ (c.n i)^2 := by rw [sq]; exact dvd_mul_of_dvd_left hi _
  rw [bits, Nat.cast_mul, Nat.cast_div_charZero hd,
    Nat.cast_pow, NNRat.cast_def, div_mul_eq_mul_div, mul_div_assoc]

/-- The pure wire W_t (allow also t=0). -/
def binary (t : ℚ≥0) : PureWire c :=
  c.ofBits (c.bits t) ⟨_, (c.eventually_bits t).mono fun _ h ↦ h.le⟩

theorem binary_one : c.binary 1 = c.bit := by
  unfold binary bit
  congr 1
  exact funext c.bits_one

@[simp] theorem mass_binary (t : ℚ≥0) : (c.binary t).mass = 1 := c.mass_ofBits ..

theorem eventually_energy_binary (t : ℚ≥0) :
    ∀ᶠ i in c.U.f, (c.binary t).energy i = (t * Real.log 2) * (c.n i : ℝ)^2 := by
  filter_upwards [c.eventually_bits t] with i hi
  exact (congrArg (· * Real.log 2) hi).trans (mul_right_comm ..)

@[simp] theorem duration_binary (t : ℚ≥0) :
    (c.binary t).duration = t * Real.log 2 := by
  apply tendsto_nhds_unique (c.binary t).tendsto_duration
  apply tendsto_const_nhds.congr'
  filter_upwards [c.eventually_energy_binary t] with i hi
  rw [hi, mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (c.pos i).ne'))]

@[simp] theorem duration_bit : c.bit.duration = Real.log 2 := by
  rw [← c.binary_one, duration_binary, NNRat.cast_one, one_mul]

theorem same_binary_zero : (c.binary 0).Same c.unit := by
  refine ⟨?_, by simp⟩
  exact (c.eventually_energy_binary 0).mono fun i hi ↦ hi.trans (by simp [unit])

theorem same_binary_add (s t : ℚ≥0) :
    ((c.binary s).tensor (c.binary t)).Same (c.binary (s+t)) := by
  refine ⟨?_, by simp⟩
  unfold PureWire.Matches
  filter_upwards [c.eventually_energy_binary s, c.eventually_energy_binary t,
    c.eventually_energy_binary (s+t)] with i hs ht hst
  simp [hs, ht, hst, add_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock
