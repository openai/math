module

public import OAI.NumberTheory.BSD.RADCOM.C06.EPoly.Poly
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots

/-!
# Scalar restriction

`Poly.line x v p` is the ordinary polynomial `t ↦ p (x + t • v)`.
This file also proves analytic continuation, and that a directional derivative
defined as coefficient 1 of the line is polynomial.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Eul
namespace Poly

open Polynomial

private def scalarInv : Polynomial ℝ →ₐ[ℝ] Poly ℝ :=
  aeval (lin (ContinuousLinearMap.id ..))

private theorem scalarInv_apply (p : Polynomial ℝ) (t : ℝ) : scalarInv p t = p.eval t := by
  rw [scalarInv, ← ev_apply, ← aeval_algHom_apply, coe_aeval_eq_eval, ev_apply, lin_apply]
  rfl

private theorem scalarInv_bijective : Function.Bijective scalarInv := by
  constructor
  · intro p q h
    apply Polynomial.funext
    intro t
    rw [← scalarInv_apply, ← scalarInv_apply, h]
  · intro p
    induction p using Poly.induction with
    | algebraMap r => exact ⟨_, scalarInv.commutes r⟩
    | lin L =>
      refine ⟨Polynomial.X * C (L 1), ?_⟩
      ext t
      rw [scalarInv_apply, eval_mul, eval_X, eval_C, lin_apply]
      simpa using (map_smul L t (1 : ℝ)).symm
    | add p q hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨_, map_add _ _ _⟩
    | mul p q hp hq =>
      obtain ⟨p, rfl⟩ := hp
      obtain ⟨q, rfl⟩ := hq
      exact ⟨_, map_mul _ _ _⟩

/-- Scalar polynomials are ordinary polynomials. -/
def scalar : Poly ℝ ≃ₐ[ℝ] Polynomial ℝ :=
  (AlgEquiv.ofBijective scalarInv scalarInv_bijective).symm

@[simp] theorem scalar_symm_apply (p : Polynomial ℝ) (t : ℝ) :
    scalar.symm p t = p.eval t := scalarInv_apply ..

@[simp] theorem eval_scalar (p : Poly ℝ) (t : ℝ) : (scalar p).eval t = p t := by
  rw [← scalar_symm_apply, AlgEquiv.symm_apply_apply]

theorem ext_infinite {p q : Poly ℝ} {s : Set ℝ} (hs : s.Infinite)
    (h : Set.EqOn p q s) : p = q := by
  apply scalar.injective
  apply Polynomial.eq_of_infinite_eval_eq
  simp only [eval_scalar]
  exact hs.mono h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction to a line, `t ↦ p (x + t • v)`. -/
def line (x v : E) : Poly E →ₐ[ℝ] Polynomial ℝ :=
  scalar.toAlgHom.comp (aff (ContinuousLinearMap.toSpanSingleton ℝ v) x)

variable (x v : E) (p q : Poly E)

@[simp] theorem eval_line (t : ℝ) : (line x v p).eval t = p (x + t • v) := by
  simp [line]

@[simp] theorem coeff_zero_line : (line x v p).coeff 0 = p x := by
  simp [coeff_zero_eq_eval_zero]

theorem line_const (r : ℝ) : line x v (algebraMap _ _ r) = C r := by
  rw [AlgHom.commutes, algebraMap_eq]

theorem line_lin (L : E →L[ℝ] ℝ) : line x v (lin L) = C (L x) + X * C (L v) := by
  apply Polynomial.funext
  intro t
  rw [eval_line, eval_add, eval_mul, eval_X, eval_C, eval_C, lin_apply, map_add, map_smul, smul_eq_mul]

open Filter Topology

/-- Polynomial continuation. -/
theorem ext_nhds {p q : Poly E} {x : E} (h : p =ᶠ[𝓝 x] q) : p = q := by
  apply Poly.ext
  intro y
  have hh : line x (y - x) p = line x (y - x) q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds 0
    simp only [eval_line]
    have ht : Tendsto (fun t : ℝ => x + t • (y - x)) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x + t • (y - x)) := by fun_prop
      simpa using hc.tendsto 0
    exact ht.eventually h
  simpa using congrArg (eval (1 : ℝ)) hh

theorem ext_eqOn {p q : Poly E} {s : Set E} (hs : (interior s).Nonempty)
    (h : Set.EqOn p q s) : p = q := by
  obtain ⟨x, hx⟩ := hs
  exact ext_nhds (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx) h)

/-- Line coefficients are polynomial in both arguments (or any polynomial parameters). -/
theorem isPoly_coeff_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x v : F → E}
    (hx : ∀ L : E →L[ℝ] ℝ, IsPoly (fun y => L (x y)))
    (hv : ∀ L : E →L[ℝ] ℝ, IsPoly (fun y => L (v y)))
    (n : ℕ) :
    IsPoly (fun y => (line (x y) (v y) p).coeff n) := by
  induction p using Poly.induction generalizing n with
  | algebraMap r =>
    simp only [line_const]
    exact IsPoly.const _
  | lin L =>
    simp only [line_lin, coeff_add, coeff_C, coeff_mul_C]
    refine IsPoly.add ?_ (IsPoly.mul (IsPoly.const _) (hv L))
    by_cases hn : n = 0
    · simpa [hn] using hx L
    · simpa [hn] using (IsPoly.const (X := F) 0)
  | add p q hp hq =>
    simp only [map_add, coeff_add]
    exact (hp n).add (hq n)
  | mul p q hp hq =>
    simp only [map_mul, coeff_mul]
    exact IsPoly.sum fun i _ => (hp _).mul (hq _)

private theorem coeff_one_mul (p q : Polynomial ℝ) :
    (p * q).coeff 1 = p.coeff 1 * q.coeff 0 + p.coeff 0 * q.coeff 1 := by
  rw [coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  simp [Finset.sum_range_succ, add_comm]

private theorem isPoly_coeff_one : IsPoly (fun x => (line x v p).coeff 1) :=
  p.isPoly_coeff_line IsPoly.lin (fun _ => IsPoly.const _) 1

/-- Directional derivative. See the more convenient notation `d v • p` in `DiffOp`. -/
def directional (v : E) : Module.End ℝ (Poly E) where
  toFun p := (isPoly_coeff_one v p).poly
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

theorem directional_apply : directional v p x = (line x v p).coeff 1 :=
  IsPoly.poly_apply ..

theorem directional_const (r : ℝ) : directional v (algebraMap ℝ (Poly E) r) = 0 := by
  ext x
  rw [directional_apply, line_const, zero_apply, coeff_C]
  simp

theorem directional_lin (L : E →L[ℝ] ℝ) :
    directional v (lin L) = algebraMap ℝ (Poly E) (L v) := by
  ext x
  rw [directional_apply, line_lin, algebraMap_apply, coeff_add, coeff_mul_C, coeff_C]
  simp

theorem directional_mul : directional v (p * q) = directional v p * q + p * directional v q := by
  ext x
  simp only [add_apply, mul_apply, directional_apply, map_mul, coeff_one_mul, coeff_zero_line]

theorem directional_add (w : E) : directional (v + w) = directional v + directional w := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.add_apply]
  induction p using Poly.induction with
  | algebraMap r => simp [directional_const]
  | lin L => simp [directional_lin]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq, add_add_add_comm]
  | mul p q hp hq =>
    rw [directional_mul, directional_mul, directional_mul, hp, hq,
      add_mul, mul_add, add_add_add_comm]

theorem directional_smul (r : ℝ) : directional (r • v) = r • directional v := by
  apply LinearMap.ext
  intro p
  rw [LinearMap.smul_apply]
  induction p using Poly.induction with
  | algebraMap s => simp [directional_const]
  | lin L =>
    rw [directional_lin, directional_lin, map_smul, smul_eq_mul, map_mul, Algebra.smul_def r]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, smul_add]
  | mul p q hp hq =>
    rw [directional_mul, directional_mul, hp, hq, smul_mul_assoc, mul_smul_comm, smul_add]

theorem directional_commute (w : E) : Commute (directional v) (directional w) := by
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply, Module.End.mul_apply]
  induction p using Poly.induction with
  | algebraMap r => simp [directional_const]
  | lin L => simp [directional_lin, directional_const]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul p q hp hq =>
    simp only [directional_mul, map_add, hp, hq]
    rw [add_assoc, add_assoc]
    congr 1
    rw [add_left_comm]

end Poly

end OAI.NumberTheory.BSD.RADCOM.Eul
