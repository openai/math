module

public import OAI.NumberTheory.BSD.RADCOM.C05.Gauss.Rotation
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Quadratic Gaussian identities
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace
open Topology

namespace OAI.NumberTheory.BSD.RADCOM.Gauss
public section

section algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {V : Type*} [AddCommGroup V] [Module ℝ V]
  (Q : QuadraticMap ℝ E V)
  {ι : Type*} [Fintype ι]

theorem associated_self (x : E) : Q.associated x x = Q x :=
  Q.associated_eq_self_apply ℝ x

theorem quad_add (x y : E) :
    Q (x + y) = Q x + Q y + (2 : ℝ) • Q.associated x y := by
  have h : Q.associated x y = ⅟(2 : ℝ) • (Q (x+y) - Q x - Q y) :=
    Q.associated_apply ℝ x y
  rw [h, smul_smul, mul_invOf_self, one_smul]
  abel

theorem quad_sub (x y : E) :
    Q (x - y) = Q x + Q y - (2 : ℝ) • Q.associated x y := by
  rw [sub_eq_add_neg, quad_add, Q.map_neg, map_neg, smul_neg]
  abel

theorem associated_hadamard (x y : E) :
    Q ((Real.sqrt 2)⁻¹ • (x + y)) - Q ((Real.sqrt 2)⁻¹ • (x - y)) =
      (2 : ℝ) • Q.associated x y := by
  rw [Q.map_smul, Q.map_smul, ← sq, inv_pow, Real.sq_sqrt (by positivity),
    quad_add, quad_sub]
  module

theorem quad_sum_smul (u : ι → E) (a : ι → ℝ) :
    Q (∑ i, a i • u i) = ∑ i, ∑ j, (a i * a j) • Q.associated (u i) (u j) := by
  conv => lhs; rw [← associated_self Q, map_sum Q.associated]
  simp only [LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

theorem quad_pi [DecidableEq ι] (F : QuadraticMap ℝ (ι → ℝ) V) (x : ι → ℝ) :
    F x = ∑ i, ∑ j, (x i * x j) • F.associated (Pi.single i 1) (Pi.single j 1) := by
  rw [← quad_sum_smul F _ x]; congr; ext i; simp [Pi.single_apply]

end algebra

section

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (Q : QuadraticMap ℝ E V)

@[fun_prop] theorem Pleasant.quadratic : Pleasant (fun x ↦ Q x) := by
  simpa only [associated_self] using Pleasant.bilinear Q.associated Pleasant.id Pleasant.id

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Std E] [Centered (gauss E)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [Std F] [Centered (gauss F)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem gauss_quad_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : QuadraticMap ℝ (ι → ℝ) V) :
    avg (gauss (ι → ℝ)) (fun x ↦ Q x) = ∑ i : ι, Q (Pi.single i 1) := by
  rw [avg_congr (quad_pi Q)]
  simp only [avg_sum, avg_smul_const, gauss_coord_mul, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, associated_self]

theorem gauss_quad_prod (Q : QuadraticMap ℝ (E × F) V) :
    avg (gauss (E × F)) (fun x ↦ Q x) =
      avg (gauss E) (fun x ↦ Q (x,0)) + avg (gauss F) (fun x ↦ Q (0,x)) := by
  have h (x y) : Q (x,y) = Q (x,0) + Q (0,y) + (2 : ℝ) • Q.associated (x,0) (0,y) := by
    rw [← quad_add]; simp
  rw [gauss_fubini (Pleasant.quadratic Q)]
  rw [avg_congr (fun x ↦ avg_congr (h x))]
  simp only [avg_pull, avg_id, Prod.mk_zero_zero, map_zero, smul_zero, add_zero]

/-- Polarization identity for Gaussian quadratic covariance. -/
theorem wick (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (Q : QuadraticMap ℝ E V) (R : QuadraticMap ℝ E W) :
    avg (gauss E) (fun x ↦ B (Q x) (R x)) =
      B (avg (gauss E) (fun x ↦ Q x)) (avg (gauss E) (fun x ↦ R x)) +
      2 * avg (gauss (E × E)) (fun x ↦ B (Q.associated x.1 x.2) (R.associated x.1 x.2)) := by
  have hp : Pleasant (fun x : E × E ↦ B (Q x.1 - Q x.2) (R x.1 - R x.2)) := by fun_prop
  have h := avg_comp preserving_hadamard _ hp
  rw [gauss_fubini hp] at h
  simp only [associated_hadamard, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub,
    LinearMap.sub_apply, avg_pull] at h
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem avg_associated_sq (Q : QuadraticMap ℝ E H) :
    avg (gauss (E × E)) (fun x ↦ ‖Q.associated x.1 x.2‖ ^ 2) =
      (avg (gauss E) (fun x ↦ ‖Q x‖ ^ 2) - ‖avg (gauss E) (fun x ↦ Q x)‖ ^ 2) / 2 := by
  have h := wick (innerₗ H) Q Q
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at h
  linarith

end
end OAI.NumberTheory.BSD.RADCOM.Gauss
