/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.Polynomial.Ideal
Copyright (c) 2019 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/

module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Trace tests and derivations

An interpolation step à la `OAI.NumberTheory.Transcendence.trace_match_aut`, and
an innerness calculation.
-/

public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace

open Matrix Set

variable {R n : Type*} [CommRing R] [Fintype n]
local notation "M" => Matrix n n R

/-- A matrix family is a linear image of a second one as soon as
trace tests on the former can be computed on the latter. -/
lemma interp {I J : Type*} (s : Set I) (t : Set J)
    (A B : I → M) (X Y : J → M)
    (span : Submodule.span R (A '' s) = ⊤)
    (tr : ∀ i ∈ s, ∀ j ∈ t, trace (A i * X j) = trace (B i * Y j)) :
    ∃ f : M →ₗ[R] M, ∀ j ∈ t, f (Y j) = X j := by
  classical
  have lifts (a : M) : ∃ b, ∀ j ∈ t, trace (a * X j) = trace (b * Y j) := by
    induction (span.ge (show a ∈ ⊤ by trivial)) using Submodule.span_induction with
    | mem a h =>
      obtain ⟨i,hi,rfl⟩ := h
      exact ⟨_,tr i hi⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih ik =>
      obtain ⟨b,hb⟩ := ih
      obtain ⟨c,hc⟩ := ik
      exact ⟨b + c, fun j hj => by simp [add_mul, hb j hj, hc j hj]⟩
    | smul r _ _ ih =>
      obtain ⟨b,hb⟩ := ih
      exact ⟨r • b, fun j hj => by simp [hb j hj]⟩
  choose g hg using lifts
  refine ⟨{ toFun := fun y => .of fun i k => trace (g (single k i 1) * y)
            map_add' := by intros; ext; simp [mul_add]
            map_smul' := by intros; ext; simp }, ?_⟩
  intro j hj
  ext
  simp [← hg _ j hj, trace_single_mul]

/-- Even a partial derivation is inner, by one column. -/
lemma deriv_inner (D : M →ₗ[R] M) :
    ∃ X : M, ∀ a : M, (∀ b, D (a*b) = D a * b + a * D b) →
      D a = X * a - a * X := by
  classical
  cases isEmpty_or_nonempty n
  · exact ⟨0, fun _ _ => Subsingleton.elim ..⟩
  obtain ⟨o⟩ := ‹Nonempty n›
  let X : M := .of fun i k => D (single k o 1) i o
  refine ⟨X, fun a ha => ?_⟩
  rw [eq_sub_iff_add_eq]
  ext i j
  have prod : a * single j o 1 = ∑ k, a k j • single k o 1 := by
    ext k l
    rw [Matrix.sum_apply]
    by_cases e : l = o
    · subst l
      rw [mul_single_apply_same]
      simp [single]
    · rw [mul_single_apply_of_ne _ _ _ _ _ e]
      simp [single, Ne.symm e]
  calc
    _ = (D a * single j o 1 + a * D (single j o 1) : M) i o := by
      rw [Matrix.add_apply, Matrix.add_apply, mul_single_apply_same, mul_one]
      rfl
    _ = _ := by
      rw [← ha, prod, map_sum, Matrix.sum_apply, Matrix.mul_apply]
      simp [-smul_single, mul_comm, X]

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Trace
