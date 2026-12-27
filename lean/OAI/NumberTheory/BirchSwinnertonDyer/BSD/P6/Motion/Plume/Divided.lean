module

public import Mathlib.Algebra.Polynomial.Div
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Cheb
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Plume

open P3.Vol Polynomial

private abbrev lag {d : ℕ} (v : Fin (d+1) → ℝ) :=
  Lagrange.basis Finset.univ v

variable {d : ℕ} {lo hi : ℝ}

private theorem lag_interp {v : Fin (d+1) → ℝ} (hv : Function.Injective v)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    ∑ i, p.eval (v i) • lag v i = p := by
  have hd : p.degree < (Finset.univ (α := Fin (d+1))).card :=
    degree_le_natDegree.trans_lt (by simp; exact_mod_cast Nat.lt_succ_of_le hp)
  simpa [Lagrange.interpolate_apply, smul_eq_C_mul] using
    (Lagrange.eq_interpolate hv.injOn hd).symm

private theorem shift_det {v : Fin (d+1) → ℝ} (hv : Function.Injective v)
    (i : Fin (d+1)) (x : ℝ) :
    (Matrix.vandermonde (Function.update v i x)).det =
      (lag v i).eval x * (Matrix.vandermonde v).det := by
  suffices hm : Matrix.vandermonde (Function.update v i x) =
      (Matrix.vandermonde v).updateRow i
        (∑ j, (lag v j).eval x • Matrix.vandermonde v j) by
    rw [hm, Matrix.det_updateRow_sum (c := fun j => (lag v j).eval x)]
    rfl
  ext j k
  obtain rfl|h := eq_or_ne j i
  · have hp : (X ^ k.val : ℝ[X]).natDegree ≤ d := by
      simp only [natDegree_X_pow]; omega
    have e := congrArg (eval x) (lag_interp hv hp)
    simp [eval_finsetSum, mul_comm] at e ⊢
    simpa [mul_comm] using e.symm
  · simp [h]

@[expose] public section

/-- An interval-polynomial Auerbach basis dual to point evaluations. -/
structure Nodes (lo hi : ℝ) (d : ℕ) where
  pt : Fin (d+1) → ℝ
  basis : Fin (d+1) → ℝ[X]
  mem (i) : pt i ∈ Set.Icc lo hi
  degree (i) : (basis i).natDegree ≤ d
  test (i) : IsTest lo hi (basis i)
  interp {p : ℝ[X]} : p.natDegree ≤ d → ∑ i, p.eval (pt i) • basis i = p

theorem Nodes.exists (h : lo < hi) (d : ℕ) : Nonempty (Nodes lo hi d) := by
  have : Infinite (Set.Icc lo hi) := Set.Icc.infinite h
  let u (i : Fin (d+1)) := Infinite.natEmbedding (Set.Icc lo hi) i
  let S := {v : Fin (d+1) → ℝ | ∀ i, v i ∈ Set.Icc lo hi}
  have hS : IsCompact S := isCompact_pi_infinite fun _ => isCompact_Icc
  have hu : (fun i => (u i).val) ∈ S := fun i => (u i).property
  have hc : Continuous (fun v : Fin (d+1) → ℝ => (Matrix.vandermonde v).det) := by
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  obtain ⟨v, hv, hm⟩ := hS.exists_isMaxOn ⟨_,hu⟩ hc.abs.continuousOn
  have hp : 0 < |(Matrix.vandermonde v).det| := by
    refine lt_of_lt_of_le (abs_pos.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ?_)) (hm hu)
    exact Subtype.val_injective.comp ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  have hv' := Matrix.det_vandermonde_ne_zero_iff.mp (abs_pos.mp hp)
  refine ⟨v, lag v, hv, fun i => ?_, fun i x hx => ?_, lag_interp hv'⟩
  · rw [lag, Lagrange.natDegree_basis hv'.injOn (Finset.mem_univ i)]
    simp
  · have hw : Function.update v i x ∈ S := by
      intro j
      by_cases h : j = i
      · simpa [h] using hx
      · simpa [h] using hv j
    apply (mul_le_mul_iff_left₀ hp).mp
    rw [one_mul, ← abs_mul, ← shift_det hv']
    exact hm hw

private abbrev slope (p : ℝ[X]) (y : ℝ) := p /ₘ (X - C y)

private theorem slope_degree {p : ℝ[X]} (hp : p.natDegree ≤ d) (y : ℝ) :
    (slope p y).natDegree ≤ d := by
  rw [slope, natDegree_divByMonic p (monic_X_sub_C y)]
  omega

private theorem degree_move {p : ℝ[X]} (hp : p.natDegree ≤ d) (y : ℝ) :
    (X * slope p y).natDegree ≤ d := by
  have he := X_sub_C_mul_divByMonic_eq_sub_modByMonic p y
  rw [modByMonic_X_sub_C_eq_C_eval, sub_mul] at he
  rw [slope, sub_eq_iff_eq_add.mp he]
  refine (natDegree_add_le ..).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le ..).trans (max_le hp ?_)
    simp
  · refine (natDegree_mul_le ..).trans ?_
    simpa using slope_degree hp y

/-- Divided difference including diagonal derivative. -/
def dd (p : ℝ[X]) (x y : ℝ) : ℝ := (p /ₘ (X - C y)).eval x

theorem dd_mul (p : ℝ[X]) (x y : ℝ) :
    (x-y)*dd p x y = p.eval x - p.eval y := by
  have h := X_sub_C_mul_divByMonic_eq_sub_modByMonic p y
  simpa [dd, modByMonic_X_sub_C_eq_C_eval] using congrArg (eval x) h

theorem dd_self (p : ℝ[X]) (x : ℝ) :
    dd p x x = (derivative p).eval x := by
  have h := divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p x
  simpa [dd] using congrArg (eval x) h

theorem dd_symm (p : ℝ[X]) (x y : ℝ) : dd p x y = dd p y x := by
  obtain rfl|h := eq_or_ne x y
  · rfl
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  rw [dd_mul, ← neg_sub y x, neg_mul, dd_mul, neg_sub]

-- Rescaling argument as in [Delta](../../../P3/Vol/Bit/Vane/Delta.lean).
theorem dd_bound {p : ℝ[X]} {m x y : ℝ} (hp : p.natDegree ≤ d)
    (hw : 1 ≤ hi - lo) (hm : 0 < m)
    (hb : ∀ t ∈ Set.Icc lo hi, |p.eval t| ≤ m)
    (hx : x ∈ Set.Icc lo hi) (hy : y ∈ Set.Icc lo hi) :
    |dd p x y| ≤ m * (4*((d:ℝ)+1)^3) := by
  have ht : IsTest lo hi (m⁻¹ • p) := by
    intro t ht
    rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hm),
      inv_mul_le_iff₀ hm, mul_one]
    exact hb t ht
  have hder t (ht' : t ∈ Set.Icc lo hi) :
      |(derivative p).eval t| ≤ m * (4*((d:ℝ)+1)^3) := by
    have h := ht.derivative (by linarith) t ht'
    rw [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hm),
      inv_mul_le_iff₀ hm] at h
    refine h.trans (mul_le_mul_of_nonneg_left ((div_le_self ?_ hw).trans ?_) hm.le)
    · positivity
    gcongr
    exact (natDegree_smul_le ..).trans hp
  obtain rfl|hne := eq_or_ne x y
  · rw [dd_self]; exact hder _ hx
  apply (mul_le_mul_iff_left₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp
  rw [mul_comm, ← abs_mul, dd_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_Icc ..).norm_image_sub_le_of_norm_deriv_le (f := fun t => p.eval t)
    (fun t _ => (p.hasDerivAt _).differentiableAt) ?_ hy hx
  simpa [(p.hasDerivAt _).deriv, Real.norm_eq_abs] using hder

variable {J K : Type}

abbrev Fan (J : Type) (d : ℕ) := J × Fin (d+1)

/-- Promote a real matrix to R. -/
def raise (R : Type*) [Ring R] [Algebra ℝ R] (s : Matrix J K ℝ) :=
  s.map (algebraMap ℝ R)

/-- Repetition. -/
def repeatDiag (J : Type) [DecidableEq J] {R : Type*} [Zero R] (r : R) :
    Matrix J J R := Matrix.diagonal fun _ => r

namespace Nodes

variable (N : Nodes lo hi d)

/-- Samples packed on output. -/
def ascend (p : Matrix J K ℝ[X]) : Matrix (Fan J d) K ℝ :=
  .of fun i j => (p i.1 j).eval (N.pt i.2)

/-- Samples packed on input. -/
def descend (p : Matrix J K ℝ[X]) : Matrix J (Fan K d) ℝ :=
  .of fun i j => (p i j.1).eval (N.pt j.2)

/-- Coordinate matrix of the divided difference. -/
def coeff (p : Matrix J K ℝ[X]) : Matrix (Fan J d) (Fan K d) ℝ :=
  .of fun i j => dd (p i.1 j.1) (N.pt i.2) (N.pt j.2)

def diag (J : Type) [DecidableEq J] : Matrix (Fan J d) (Fan J d) ℝ :=
  Matrix.diagonal fun i => N.pt i.2

theorem comm (R : Type*) [Ring R] [Algebra ℝ R] [Fintype J] [DecidableEq J]
    (p : Matrix J J ℝ[X]) :
    raise R (N.diag J) * raise R (N.coeff p) - raise R (N.coeff p) * raise R (N.diag J) =
      raise R (N.ascend p) * raise R (N.descend (1 : Matrix J J ℝ[X])) -
        raise R (N.ascend (1 : Matrix J J ℝ[X])) * raise R (N.descend p) := by
  unfold raise
  simp only [← Matrix.map_mul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, ← map_sub]
  congr 1
  rw [diag, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm _ (N.pt j.2),
    ← sub_mul]
  simp [ascend, descend, coeff, dd_mul, Matrix.mul_apply, Matrix.one_apply, apply_ite,
    ite_mul]

end Nodes

/-- Operator synthesis in an idempotent corner. Only need multiplication by the variable. -/
structure Synthesis (R : Type*) [Ring R] [Algebra ℝ R] (e U : R) where
  run : ℝ[X] →ₗ[ℝ] R
  unit : run 1 = e
  left (p) : run (X * p) = U * run p
  right (p) : run (X * p) = run p * U

namespace Synthesis

variable {R : Type*} [Ring R] [Algebra ℝ R] {e U : R}
variable (s : Synthesis R e U) (N : Nodes lo hi d)

def form (p : Matrix J K ℝ[X]) : Matrix J K R := p.map s.run

theorem form_one (J : Type) [DecidableEq J] :
    s.form (1 : Matrix J J ℝ[X]) = repeatDiag J e := by
  ext i j
  by_cases h : i = j <;> simp [form, repeatDiag, h, unit]

def row (J : Type) [DecidableEq J] : Matrix J (Fan J d) R :=
  .of fun i j => if i = j.1 then s.run (N.basis j.2) else 0

def col (J : Type) [DecidableEq J] : Matrix (Fan J d) J R :=
  .of fun i j => if i.1 = j then s.run (N.basis i.2) else 0

theorem row_ascend [Fintype J] [DecidableEq J] (p : Matrix J K ℝ[X])
    (hp : ∀ i j, (p i j).natDegree ≤ d) :
    s.row N J * raise R (N.ascend p) = s.form p := by
  ext i k
  have h := congrArg s.run (N.interp (hp i k))
  have hmul (r : R) (x : ℝ) : r * algebraMap ℝ R x = x • r := by
    rw [← Algebra.commutes, Algebra.smul_def]
  simpa [Matrix.mul_apply, Fan, Fintype.sum_prod_type, row, raise, ite_mul, hmul,
    Nodes.ascend, form] using h

theorem descend_col [Fintype K] [DecidableEq K] (p : Matrix J K ℝ[X])
    (hp : ∀ i j, (p i j).natDegree ≤ d) :
    raise R (N.descend p) * s.col N K = s.form p := by
  ext i k
  have h := congrArg s.run (N.interp (hp i k))
  simpa [Matrix.mul_apply, Fan, Fintype.sum_prod_type, col, raise, mul_ite,
    ← Algebra.smul_def, Nodes.descend, form] using h

variable [Fintype J] [DecidableEq J]

theorem row_move (p : Matrix J J ℝ[X]) (hp : ∀ i j, (p i j).natDegree ≤ d) :
    s.row N J * (raise R (N.diag J) * raise R (N.coeff p)) =
      (s.row N J * raise R (N.coeff p)) * repeatDiag (Fan J d) U := by
  let q : Matrix J (Fan J d) ℝ[X] := .of fun i j => slope (p i j.1) (N.pt j.2)
  let z : Matrix J (Fan J d) ℝ[X] := .of fun i j => X * q i j
  have h : N.coeff p = N.ascend q := rfl
  have h' : raise R (N.diag J) * raise R (N.ascend q) = raise R (N.ascend z) := by
    unfold raise
    rw [← Matrix.map_mul]
    ext i j
    simp [Nodes.diag, Nodes.ascend, z]
  rw [h, h', row_ascend s N z (fun _ _ => degree_move (hp ..) _),
    row_ascend s N q (fun _ _ => slope_degree (hp ..) _)]
  ext i j
  simp [repeatDiag, form, z, right]

theorem col_move (p : Matrix J J ℝ[X]) (hp : ∀ i j, (p i j).natDegree ≤ d) :
    (raise R (N.coeff p) * raise R (N.diag J)) * s.col N J =
      raise R (N.coeff p) * (repeatDiag (Fan J d) U * s.col N J) := by
  have shift : repeatDiag (Fan J d) U * s.col N J = s.col N J * repeatDiag J U := by
    ext i j
    simp only [repeatDiag, Matrix.diagonal_mul, Matrix.mul_diagonal, col, Matrix.of_apply]
    split
    · rw [← s.left, s.right]
    · rw [zero_mul, mul_zero]
  let q : Matrix (Fan J d) J ℝ[X] := .of fun i j => slope (p i.1 j) (N.pt i.2)
  let z : Matrix (Fan J d) J ℝ[X] := .of fun i j => X * q i j
  have h : N.coeff p = N.descend q := Matrix.ext fun _ _ => dd_symm ..
  have h' : raise R (N.descend q) * raise R (N.diag J) = raise R (N.descend z) := by
    unfold raise
    rw [← Matrix.map_mul]
    ext i j
    simp [Nodes.diag, Nodes.descend, z, mul_comm]
  rw [h, h', shift, ← Matrix.mul_assoc, descend_col s N z (fun _ _ => degree_move (hp ..) _),
    descend_col s N q (fun _ _ => slope_degree (hp ..) _)]
  ext i j
  simp [repeatDiag, form, z, right]

end Synthesis
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Plume
