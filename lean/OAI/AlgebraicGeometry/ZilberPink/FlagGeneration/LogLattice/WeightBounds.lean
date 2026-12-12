module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Derivatives
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange
import Mathlib.Tactic.Module

/-!
# Weight degree bounds for a base direction
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

variable {A n : Type} [CommRing A]

private def lower (d : ℤ) (f : A[X]) : A[X] :=
  X * derivative f - C (d : A) * f

private lemma lower_coeff (d : ℤ) (f : A[X]) (m : ℕ) :
    (lower d f).coeff m = ((m : A)-d) * f.coeff m := by
  rw [lower,coeff_sub,coeff_C_mul,sub_mul]
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul,coeff_derivative,mul_comm (f.coeff _)];simp

private lemma lowered {d} {f : A[X]} (h : Deg f d) : Deg (lower d f) (d-1) := by
  intro m hm
  rw [lower_coeff]
  by_cases e : d = m
  · rw [e]; simp
  rw [h _ (by omega),mul_zero]

private lemma recover [IsDomain A] [CharZero A] {d d'} {f : A[X]}
    (h : Deg (lower d f) d') (le : d ≤ d') : Deg f d' := by
  intro m hm
  specialize h m hm
  rw [lower_coeff,mul_eq_zero,sub_eq_zero] at h
  exact h.resolve_left (fun e => (ne_of_gt (lt_of_le_of_lt le hm)) (by exact_mod_cast e))

def bound (δ : n → ℤ) (T : Matrix n n A[X]) (d : ℤ) : Prop :=
  ∀ i j, Deg (T i j) (d + δ i - δ j)

lemma bound.mono {δ : n → ℤ} {T : Matrix n n A[X]} {d d'}
    (h : bound δ T d) (w : d ≤ d') : bound δ T d' :=
  fun _ _ => (h _ _).mono (by omega)

variable [DecidableEq n]

def weightDiag (δ : n → ℤ) : Matrix n n A[X] :=
  diagonal (fun i => C (δ i : A))

def top (δ : n → ℤ) (N : Matrix n n A[X]) (g : A[X]) :=
  (X : A[X]) • N + g • weightDiag δ

lemma vertical_bound {δ : n → ℤ} {N : Matrix n n A[X]} {g d}
    (hg : Deg g d) (ht : bound δ (top δ N g) (d-1)) :
    bound δ N (d-1) := by
  intro i j
  have w : Deg (weightDiag (A := A) δ i j) (δ i - δ j) := by
    rw [weightDiag,diagonal_apply]
    split
    · subst j; rw [sub_self]; exact Deg.C _
    · exact Deg.zero
  have y := ((ht i j).mono (show _ ≤ d + (δ i - δ j) by omega)).sub (hg.mul w)
  simp only [top, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,add_sub_cancel_right] at y
  intro l hl
  simpa using y (l+1) (by omega)

variable [Fintype n] {δ : n → ℤ} {N T : Matrix n n A[X]}

omit [DecidableEq n] in
lemma bound.mul {d e} (h : bound δ N d) (k : bound δ T e) :
    bound δ (N*T) (d+e) := fun i j => Deg.sum (fun _ _ =>
      ((h i _).mul (k _ j)).mono (by omega))

private lemma shift (g : A[X]) (R : Matrix n n A[X]) (d : ℤ)
    (eq : g • T.map derivative - derivative g • T + N*T = R + T*N)
    (i j : n) :
    g * lower (d+δ i-δ j) (T i j) =
      X * R i j + (T * top δ N g) i j - (top δ N g * T) i j +
        lower d g * T i j := by
  rw [show R = _ from (eq_sub_of_add_eq eq.symm)]
  simp only [top,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, weightDiag,
    mul_diagonal,diagonal_mul,Matrix.map_apply,lower, Int.cast_sub, Int.cast_add,map_sub,map_add]
  ring

lemma absolute_bound [IsDomain A] [CharZero A] {g : A[X]} (ng : g ≠ 0)
    (ht : bound δ (top δ N g) (g.natDegree-1))
    {R : Matrix n n A[X]} (hR : bound δ R (g.natDegree + (g.natDegree-1)))
    (eq : g • T.map derivative - derivative g • T + N*T = R + T*N) :
    bound δ T g.natDegree := by
  let d : ℤ := g.natDegree
  have hg : Deg g d := Deg.natural
  obtain ⟨k,hk⟩ : ∃ k : ℕ, bound δ T (d+k) := by
    obtain ⟨m,h⟩ := (Set.finite_range (fun ij : n × n =>
      ((T ij.1 ij.2).natDegree : ℤ)+δ ij.2-δ ij.1-d)).bddAbove
    exact ⟨m.toNat,fun i j => Deg.natural.mono (by have := h (Set.mem_range_self (i,j)); dsimp only at this; omega)⟩
  induction k with
  | zero => exact hk.mono (by simp [d])
  | succ k ih =>
    apply ih
    intro i j
    have x : Deg (g * lower (d+δ i-δ j) (T i j)) (d + d + k + δ i - δ j) := by
      rw [shift g R d eq]
      exact ((((Deg.X.mul (hR i j)).mono (by omega)).add
        ((hk.mul ht i j).mono (by omega))).sub ((ht.mul hk i j).mono (by omega))).add
        (((lowered hg).mul (hk i j)).mono (by omega))
    exact (recover (x.of_mul_left ng) (by omega)).mono (by omega)
