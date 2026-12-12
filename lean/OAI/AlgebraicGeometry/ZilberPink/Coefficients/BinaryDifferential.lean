module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.NumberTheory.Transcendence.Shared.TensorPoly
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHMatrix

/-!
# Differentiating binary symmetric powers

Via Shared.TensorPoly. Nilpotence as in
OAI.NumberTheory.Transcendence.Exponential.Flow.Obstruction.Dense.nilpotent_tLie.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym

open OAI.NumberTheory.Transcendence Modularity.Pat
open Matrix

open Finset

variable {m : ℕ}

section

open TPower OAI.NumberTheory.Transcendence.MumfordTate.M.RH
open scoped Matrix.Norms.Elementwise

private def into (m : ℕ) : Matrix (DP.Bit m) (Fin (m+1)) ℂ :=
  .of fun p i => if DP.count p = i then 1 else 0

private lemma into_mul (A : DP.MatDP m ℂ) (p : DP.Bit m) (j) :
    (into m * A) p j = A (DP.count p) j := by
  simp [into, Matrix.mul_apply]

private lemma tmat_into_apply (A : DP.Mat ℂ) (p : DP.Bit m) (j) :
    (tmat (Fin m) A * into m) p j = DP.mat m A (DP.count p) j :=
  (DP.mat_count A p j).symm

private lemma tmat_into (A : DP.Mat ℂ) :
    tmat (Fin m) A * into m = into m * DP.mat m A := by
  ext
  rw [into_mul, tmat_into_apply]

private lemma diff {A : ℂ → DP.Mat ℂ} {X : DP.Mat ℂ} {z : ℂ}
    (ha : HasDerivAt A (A z * X) z) (p : DP.Bit m) (j) :
    HasDerivAt (fun t => DP.mat m (A t) (DP.count p) j)
      ((tmat (Fin m) (A z) * tLie (Fin m) X * into m) p j) z := by
  simp_rw [← tmat_into_apply]
  exact HasDerivAt.fun_sum fun _ _ =>
    (matrix_hasDerivAt.mp (hasDerivAt_tmat_right ha) _ _).mul_const _

private lemma tLie_bits (X : DP.Mat ℂ) (i j : Fin (m+1)) :
    (tLie (Fin m) X * into m) (bits i) j = tangent m X i j := by
  rw [tangent_apply, Matrix.mul_apply]
  simp only [into, of_apply, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [tLie_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [slot_apply']
  split
  · rename_i eq
    rw [prod_eq_one (fun t ht => by rw [eq t (mem_erase.mp ht).1, Matrix.one_apply_eq]), mul_one]
  · rename_i neq
    push Not at neq
    obtain ⟨t,ht,e⟩ := neq
    rw [prod_eq_zero (mem_erase.mpr ⟨ht,mem_univ t⟩), mul_zero]
    simp [e]

private lemma tLie_into (X : DP.Mat ℂ) :
    tLie (Fin m) X * into m = into m * tangent m X := by
  let A (z : ℂ) : DP.Mat ℂ := 1 + z • X
  have az : A 0 = 1 := by simp [A]
  have d : HasDerivAt A (A 0 * X) 0 := by
    simpa only [az, one_mul, one_smul] using!
      (((hasDerivAt_id' (0:ℂ)).smul_const X).const_add (1 : DP.Mat ℂ))
  ext p j
  rw [into_mul, ← tLie_bits]
  have h := diff d p j
  have g := diff d (bits (DP.count p)) j
  rw [count_bits] at g
  rw [az, tmat_one, one_mul] at h g
  exact h.unique g

lemma hasDerivAt_mat {A : ℂ → DP.Mat ℂ} {X : DP.Mat ℂ} {z : ℂ}
    (ha : ∀ i j, HasDerivAt (fun t => A t i j) ((A z * X) i j) z) (i j : Fin (m+1)) :
    HasDerivAt (fun t => DP.mat m (A t) i j)
      ((DP.mat m (A z) * tangent m X) i j) z := by
  obtain ⟨p,rfl⟩ := DP.count_surjective i
  have h := diff (matrix_hasDerivAt.mpr ha) p j
  rwa [Matrix.mul_assoc, tLie_into, ← Matrix.mul_assoc, tmat_into, Matrix.mul_assoc,
    into_mul] at h

lemma tangent_nilpotent {X : DP.Mat ℂ} (h : IsNilpotent X) :
    IsNilpotent (tangent m X) := by
  have nil : IsNilpotent (tLie (Fin m) X) := by
    -- Proof adapted from nilpotent_tLie
    rw [tLie_apply]
    apply Commute.isNilpotent_sum
    · intro k _
      let f : DP.Mat ℂ →+* Matrix (DP.Bit m) (DP.Bit m) ℂ :=
        { (slot k).toAddMonoidHom with
          map_one' := slot_one k
          map_mul' := slot_mul k }
      exact h.map f
    · intro k l _ _
      rcases eq_or_ne k l with rfl | ne
      · exact .refl _
      · exact slot_comm ne _ _
  have step (n : ℕ) : tLie (Fin m) X ^ n * into m = into m * tangent m X ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, tLie_into, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  obtain ⟨n,hn⟩ := nil
  refine ⟨n, ?_⟩
  ext i j
  obtain ⟨p,rfl⟩ := DP.count_surjective i
  rw [← into_mul (tangent m X ^ n), ← step, hn, Matrix.zero_mul]
  rfl

end

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym
