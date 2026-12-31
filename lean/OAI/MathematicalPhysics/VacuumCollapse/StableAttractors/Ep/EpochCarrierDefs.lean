module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams

/-!
# Carrier frequency for powers (Conv.1)
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

def K : Scale where
  val := Cur.n + 2
  one_lt := by
    exact lt_add_of_nonneg_of_lt (Nat.cast_nonneg _) (by norm_num)
  large c := by
    evt [Ev.le_n ⌈c⌉₊] with h
    exact le_trans ((Nat.le_ceil c).trans (Nat.cast_le.mpr h))
      (le_add_of_nonneg_right (by norm_num))

theorem a_pos [Epoch] : 0 < a := Epoch.tiny_pos _

/-- The smaller (but still power-sized) scale K^a, used e.g. to set
beam widths. Same as `Scale.power` in Calc.Rescale; direct to keep unfolding simple. -/
def H [Epoch] : Scale where
  val := K.val ^ a
  one_lt := Real.one_lt_rpow K.one_lt a_pos
  large c := by
    evt [K.large (|c| ^ a⁻¹)] with h
    exact (le_abs_self c).trans <|
      (Real.rpow_inv_le_iff_of_pos (abs_nonneg c) K.pos.le a_pos).mp h

/-- Slow scales. -/
def slow (i : ℕ) : ℋ ℕ := Growth.slot i Cur.n

theorem le_slow (i : ℕ) (f : (Fin i → ℕ) → ℕ) :
    Ev (f (fun j => slow j) ≤ slow i) := by
  unfold Ev curU
  exact Growth.le_slot i f

theorem slow_bd (i : ℕ) (f : (Fin i → ℕ) → ℝ) :
    K.Bd 0 (f (fun j => slow j)) := by
  intro c hc
  evt [le_slow i (fun v => ⌈‖f v‖ ^ c⁻¹⌉₊)] with h
  apply (Real.rpow_inv_le_iff_of_pos (norm_nonneg _) K.pos.le hc).mp
  refine le_trans (Nat.le_ceil _) ?_
  calc
    _ ≤ (Cur.n : ℝ) := Nat.cast_le.mpr (h.trans (Growth.slot_le_id i Cur.n))
    _ ≤ _ := le_add_of_nonneg_right (by norm_num)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
