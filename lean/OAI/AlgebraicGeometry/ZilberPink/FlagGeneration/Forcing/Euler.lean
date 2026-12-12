/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.LinearAlgebra.Pi
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Kevin Buzzard, Yury Kudryashov, Eric Wieser
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.ScalarLinearity
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.CoordsProof

/-!
# Commuting coordinate multiplication with the Euler operator
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

universe u

variable {K : Type} [Field K] [CharZero K]
  {I : Type} [Fintype I] (B : Coords K) (A : Coeff K I)

open Coords

private lemma rule [DecidableEq B.ι] (i j : Option B.ι) (v) :
    B.dirA A i (key B j • v) = key B j • B.dirA A i v + (if i = j then v else 0) := by
  cases i <;> cases j <;>
    simp [dirA, covA, key, cov_smul, dsA, baseA_C, baseA_X, d_z]

private lemma notch_dir [DecidableEq B.ι] (T : Op K I) (i j) :
    coordCommutator (key B j) (T.comp (B.dirA A i)) =
      (coordCommutator (key B j) T).comp (B.dirA A i) + (if i = j then T else 0) := by
  refine LinearMap.ext fun v => ?_
  by_cases h : i = j <;> simp [notch_apply, rule, h]
  abel

variable [Fintype B.ι]

def euler : Op K I →ₗ[ℚ] Op K I where
  toFun T := ∑ i, (coordCommutator (key B i) T).comp (B.dirA A i)
  map_add' _ _ := by simp only [map_add, LinearMap.add_comp, Finset.sum_add_distrib]
  map_smul' q T := by simp only [map_smul, LinearMap.smul_comp, ← Finset.smul_sum]; rfl

lemma euler_apply (T : Op K I) :
    euler B A T = ∑ i, (coordCommutator (key B i) T).comp (B.dirA A i) :=
  rfl

lemma notch_euler (T : Op K I) (j) :
    coordCommutator (key B j) (euler B A T) =
      euler B A (coordCommutator (key B j) T) + coordCommutator (key B j) T := by
  classical
  simp only [euler_apply, map_sum, notch_dir, Finset.sum_add_distrib, notch_comm (key B j)]
  simp

def prune (T : Op K I) : ℕ → Op K I
  | 0 => T
  | n+1 => let U := prune T n; U - ((n+1 : ℚ)⁻¹ • euler B A U)

lemma prune_zero (T : Op K I) : prune B A T 0 = T := rfl

lemma prune_succ (T : Op K I) (n : ℕ) :
    prune B A T (n+1) = prune B A T n - (n+1 : ℚ)⁻¹ • euler B A (prune B A T n) :=
  rfl

private lemma scale_diff (T : Op K I) (n : ℕ) :
    (n+1 : ℚ) • (prune B A T (n+1) - prune B A T n) = -euler B A (prune B A T n) := by
  rw [prune_succ, sub_sub_cancel_left, smul_neg,
      smul_inv_smul₀ (by positivity : (n+1 : ℚ) ≠ 0)]

lemma notch_prune (T : Op K I) (j) (n : ℕ) :
    coordCommutator (key B j) (prune B A T (n+1)) =
      prune B A (coordCommutator (key B j) T) (n+1) - prune B A (coordCommutator (key B j) T) n := by
  have step (n : ℕ) :
      (n+1 : ℚ) • coordCommutator (key B j) (prune B A T (n+1)) =
        (n : ℚ) • coordCommutator (key B j) (prune B A T n) - euler B A (coordCommutator (key B j) (prune B A T n)) := by
    rw [prune_succ, map_sub, map_smul, smul_sub, smul_inv_smul₀ (by positivity : (n+1 : ℚ) ≠ 0),
        notch_euler, add_smul, one_smul]
    abel
  induction n with
  | zero =>
    apply smul_right_injective _ (by norm_num : ((0 : ℕ)+1 : ℚ) ≠ 0)
    beta_reduce
    rw [step, scale_diff]
    simp [prune_zero]
  | succ n ih =>
    apply smul_right_injective _ (by positivity : ((n+1 : ℕ)+1 : ℚ) ≠ 0)
    beta_reduce
    rw [step, scale_diff, ih, map_sub, Nat.cast_succ, scale_diff]
    abel

lemma prune_succ_of_cleared (T : Op K I) (n : ℕ)
    (h : ∀ j, coordCommutator (key B j) (prune B A T n) = 0) :
    prune B A T (n+1) = prune B A T n := by
  simp [prune_succ, euler_apply, h]

end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
