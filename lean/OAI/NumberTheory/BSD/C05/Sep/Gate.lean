module

public import OAI.NumberTheory.BSD.C05.Sep.Tests
public import OAI.NumberTheory.BSD.C05.Sep.StageFlag

import OAI.NumberTheory.BSD.Cat.Mat.Matrix
import OAI.NumberTheory.BSD.Cat.Mat.Reindex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Matrix gate displacement on categorical flags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep.Gate

open C02 (Slot)
open Fintype (card)
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj

variable {D : Slot} (g : Gate D)

lemma mat_isUnit [DecidableEq (g.k × D)] : IsUnit g.mat :=
  Matrix.mulVec_injective_iff_isUnit.mp g.bij.injective

variable {C : Stage} [C.Rational]

lemma act_bij (X : C.Obj) : Function.Bijective (g.act X) := by
  classical
  let e := piProd (fun _ : g.k × D => X)
  let M := X.matrixIso (C.rat.map X) g.mat_isUnit.unit
  have h : (g.act X : _ → _) = e ∘ M ∘ e.symm := by
    funext x i d
    change _ = M (e.symm x) (i, d)
    rw [act_apply, matrixIso_apply, matrix_apply, Fintype.sum_prod_type]
    simp [e]
  exact h.symm ▸ e.bijective.comp (M.bijective.comp e.symm.bijective)

def iso (X : C.Obj) :
    C.copies g.k (C.copies D X) ≅ₒ C.copies g.k (C.copies D X) :=
  ⟨g.act X, g.act_bij X⟩

lemma iso_hom (X : C.Obj) : (g.iso X).hom = g.act X := rfl

lemma iso_apply (X : C.Obj) (x) : g.iso X x = g.act X x := rfl

lemma swap_iso_apply (D : Slot) (X : C.Obj) (x : C.copies D (C.copies D X)) (i j : D) :
    (swap D).iso X x i j = x j i := by
  classical
  rw [iso_apply, act_apply]
  change ∑ b : D, ∑ c : D, C.rat.map X (sw D (i,j) (b,c)) (x b c) = _
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp [sw]
    · intro b _ h
      simp [sw, h]
    · simp
  · intro b _ h
    apply Finset.sum_eq_zero
    intro c _
    simp [sw, h]
  · simp

variable [C.Full] {X : C.Obj} (x : (C.copies D X).Flt)

/-- Displacement in units for `X.vol = 1`. -/
def δ : ℝ :=
  dist (Flt.copies g.k x) ((g.iso X).mapF (Flt.copies g.k x)) /
    Real.sqrt ((card D : ℝ) * card g.k)

lemma δ_nonneg : 0 ≤ g.δ x :=
  div_nonneg dist_nonneg (Real.sqrt_nonneg _)

lemma dist_eq :
    dist (Flt.copies g.k x) ((g.iso X).mapF (Flt.copies g.k x)) =
    g.δ x * Real.sqrt ((card D : ℝ) * card g.k) := by
  refine (div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr ?_))).symm
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

lemma dist_sq_eq :
    dist (Flt.copies g.k x) ((g.iso X).mapF (Flt.copies g.k x)) ^ 2 =
    g.δ x ^ 2 * card D * card g.k := by
  rw [dist_eq, mul_pow, Real.sq_sqrt (by positivity), mul_assoc]

end OAI.NumberTheory.BSD.Sep.Gate
