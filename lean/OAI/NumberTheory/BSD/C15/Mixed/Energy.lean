module

public import OAI.NumberTheory.BSD.AG.Widths.Gram
public import OAI.NumberTheory.BSD.C15.Mixed.Slot
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gram evaluation for the mixed auxiliary lines

A label indexes a standard direction. `energy X` is the contraction
against their Gram matrix; used to evaluate the energy on auxiliary
variables. In particular it annihilates squares of differences between
variables with the same label.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace

namespace OAI.NumberTheory.BSD.Mixed

variable (X : Case) (a b : Axis)

def vec : Axis → EuclideanSpace ℝ (Fin X.a × Fin 4) :=
  fun i => PiLp.single 2 (label X i) 1

def energy : Width →ₗ[ℝ] ℝ :=
  gram (vec X)

lemma vec_apply (k : Fin X.a × Fin 4) :
    vec X a k = if k = label X a then 1 else 0 :=
  PiLp.single_apply _ _ _ _ _

@[simp] lemma norm_vec : ‖vec X a‖ = 1 := by simp [vec]

lemma inner_vec :
    ⟪vec X a, vec X b⟫_ℝ = if label X a = label X b then 1 else 0 := by
  rw [vec, EuclideanSpace.inner_single_left, vec_apply, map_one, one_mul]

lemma vec_eq {X : Case} {a b : Axis} (h : label X a = label X b) :
    vec X a = vec X b := by simp [vec, h]

lemma energy_eq_sum {I : Scope} {w : Width} (hw : w.In I) :
    energy X w = ∑ i ∈ I, ∑ j ∈ I, if label X i = label X j then (w i j).re else 0 := by
  simp [energy, gram_eq_sum _ hw, inner_vec]

@[simp] lemma energy_row : energy X (FMat.outer a.row) = 1 := by simp [energy]

lemma energy_cross_row :
    energy X (crossW a.row b.row) = if label X a = label X b then 2 else 0 := by
  simp [energy, inner_vec]

lemma energy_outer {x : MarkRow} (hx : ∀ i, (x i).im = 0) :
    energy X (FMat.outer x) = ‖dotV (vec X) x‖ ^ 2 :=
  gram_outer _ hx

lemma energy_outer_sub {X : Case} {a b : Axis} (h : label X a = label X b) :
    energy X (FMat.outer (a.row - b.row)) = 0 := by
  rw [energy_outer, map_sub, dotV_row, dotV_row, vec_eq h, sub_self, norm_zero]
  · norm_num
  intro i
  simp only [Axis.row, Finsupp.sub_apply, Finsupp.single_apply, Complex.sub_im]
  split_ifs <;> simp

end OAI.NumberTheory.BSD.Mixed
