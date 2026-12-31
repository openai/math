module

public import OAI.NumberTheory.Langlands.BTMetric
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Tactic.Ring

/-!
# Opposite BT lattices
-/

@[expose] public section

noncomputable section

open OrderDual
namespace OAI.NumberTheory.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X]

instance : BT Xᵒᵈ where
  mass := BT.mass X
  mass_nonneg := BT.mass_nonneg
  shift x t := toDual (shift (ofDual x) (-t))
  shift_zero x := by simp
  shift_shift x s t := by rw [neg_add]; simp
  shift_mono h g := toDual_le_toDual.mpr (shift_mono h (neg_le_neg g))
  rk_shift x t := by
    rw [rk_toDual, rk_shift, ← toDual_ofDual x, rk_toDual]
    simp
    ring
  integrable_gap x y := by
    rw [← toDual_ofDual y]
    simp only [gap_toDual, gap_shift_left, neg_neg]
    exact BT.integrable_gap ..

@[simp] theorem BT.mass_orderDual : BT.mass Xᵒᵈ = BT.mass X := rfl

theorem shift_toDual (x : X) (t : ℝ) :
    shift (toDual x) t = toDual (shift x (-t)) := rfl

theorem shift_ofDual (x : Xᵒᵈ) (t : ℝ) :
    shift (ofDual x) t = ofDual (shift x (-t)) := by
  rw [← toDual_ofDual x, shift_toDual]
  simp

@[simp] theorem sqGap_toDual (x y : X) : sqGap (toDual x) (toDual y) = sqGap y x := by
  simp [sqGap, shift_toDual, gap_shift_left]

@[simp] theorem d₂_toDual (x y : X) : d₂ (toDual x) (toDual y) = d₂ x y := by
  rw [← sq_eq_sq₀ (d₂_nonneg ..) (d₂_nonneg ..), d₂_sq, d₂_sq, sqGap_toDual, sqGap_toDual,
    add_comm]

instance [MetricSpace X] [BTMetric X] : BTMetric Xᵒᵈ where
  dist_eq_d₂ x y := (dist_eq_d₂ (ofDual x) (ofDual y)).trans (d₂_toDual ..).symm

end OAI.NumberTheory.Langlands
