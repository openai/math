module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Table.Table
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star.Shift
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star

open Flame Table
open scoped Real

def matrix := Matrix.of fun a i => 4 * (∫ t in (0:ℝ)..π/2, fan.density (i,false) a t).re

def printout := Matrix.of fun a i : Fin 2 =>
  if i = 0 then
    if a = 0 then (2.0862680153100859:ℝ) else -2.5255304106600472
  else
    if a = 0 then 4.5172358050786898 else -1.0690299716846257

def trapezoid (a i) := 2 * (π/256) *
  (∑ j ∈ Finset.range 256, target i a j).re

theorem analytic_error (a i) : |matrix a i - trapezoid a i| ≤ 1/10^19 := by
  have h : Day (fan.density (i,false) a) :=
    ⟨fan.periodic _ _, fan.mirror _ _, good.diff _ _, good.bound _ _⟩
  have b := h.approx (by decide : 0 < 256)
  norm_num only [Nat.cast_ofNat, show (256:ℝ)/4 = 64 by norm_num] at b
  apply b.trans
  have c : (2.7:ℝ)^64 ≤ Real.exp 64 := by
    have := pow_le_pow_left₀ (by norm_num)
      (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 64
    simpa [← Real.exp_nat_mul] using this
  rw [div_le_iff₀ (by linarith)]
  linarith [Real.pi_lt_four]

theorem trapezoid_error (a i) : |trapezoid a i - printout a i| ≤ 9/10^17 := by
  have h := mul_le_mul_of_nonneg_left (checkpoint i a)
    (by positivity : 0 ≤ 2 * (π/256))
  rw [← abs_of_pos (by positivity : 0 < 2*(π/256)), ← abs_mul,
    abs_of_pos (by positivity : 0 < 2*(π/256)), mul_sub, ← trapezoid] at h
  apply (abs_sub_le _ _ _).trans (le_trans (add_le_add_left h _) _)
  rw [← le_sub_iff_add_le', abs_le]
  fin_cases i <;> fin_cases a <;> norm_num [printout, mark] <;>
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem entries (a i) : |matrix a i - printout a i| ≤ 1/10^16 :=
  (abs_sub_le _ _ _).trans ((add_le_add (analytic_error a i) (trapezoid_error a i)).trans
    (by norm_num))

theorem product (i j) :
    |matrix 0 i * matrix 1 j - printout 0 i * printout 1 j| ≤ 11/10^16 := by
  have b (a k) : |printout a k| ≤ 5 := by
    fin_cases a <;> fin_cases k <;> norm_num [printout]
  have c : |matrix 1 j| ≤ 6 := by
    linarith [abs_sub_abs_le_abs_sub (matrix 1 j) (printout 1 j), entries 1 j, b 1 j]
  apply (abs_sub_le _ (printout 0 i * matrix 1 j) _).trans
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
  apply le_trans (add_le_add
    (mul_le_mul (entries ..) c (abs_nonneg _) (by norm_num))
    (mul_le_mul (b ..) (entries ..) (abs_nonneg _) (by norm_num)))
  norm_num

theorem area : J.period ∈ Set.Ioo 9.178133360515 9.178133360516 := by
  rw [show J.period = |matrix.det| from good.period_matrix, Matrix.det_fin_two]
  have p := abs_le.mp (product 0 1)
  have q := abs_le.mp (product 1 0)
  norm_num [printout] at p q
  rw [abs_of_pos (by linarith)]
  constructor <;> linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Star
