module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.LaurentColumns
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology

/-!
# A laurentComplex for two-patch computations

We use finite Laurent polynomials for the
cohomology of a relative logarithmic connection.
-/
open LaurentPolynomial
open Polynomial hiding C eval₂
variable {R S : Type} [CommRing R] [CommRing S]
open Matrix
variable {n : Type} [DecidableEq n] [Fintype n] {d : ℕ}

/-- Data in Laurent coordinates. No conditions yet. -/
@[ext]
structure LaurentComplex (R : Type) [CommRing R] (d : ℕ) (n : Type) [DecidableEq n] [Fintype n] where
  δ : n → ℤ
  g : LP R
  N : Matrix n n (LP R)
  /-- Finite adapted coordinates. -/
  s : GL n (LP R)
  /-- Infinity adapted coordinates. -/
  t : GL n (LP R)
  Q : GL n (LP R)
  grade : n → ℤ
  w : ℤ

namespace LaurentComplex
variable (U : LaurentComplex R d n)

def map (φ : R →+* S) : LaurentComplex S d n where
  δ := U.δ
  g := lmap φ U.g
  N := U.N.map (lmap φ)
  s := GeneralLinearGroup.map (lmap φ) U.s
  t := GeneralLinearGroup.map (lmap φ) U.t
  Q := GeneralLinearGroup.map (lmap φ) U.Q
  grade := U.grade
  w := U.w

@[simp] lemma map_δ (φ : R →+* S) : (U.map φ).δ = U.δ := rfl
@[simp] lemma map_grade (φ : R →+* S) : (U.map φ).grade = U.grade := rfl
@[simp] lemma map_w (φ : R →+* S) : (U.map φ).w = U.w := rfl

/-- Relative logarithmic differential (forms written in dz/g). -/
def D : Col n R →ₗ[R] Col n R where
  toFun x := U.g • dzCol x + U.N *ᵥ x
  map_add' := by
    intro x y; rw [map_add, smul_add, mulVec_add, add_add_add_comm]
  map_smul' := by
    intro r x; rw [map_smul, smul_comm, mulVec_smul, RingHom.id_apply, smul_add]

lemma D_eq (x) :
    U.D x = U.g • dzCol x + U.N *ᵥ x := rfl

@[simp] lemma carry_D (φ : R →+* S) (x) :
    carry (lmap φ) (U.D x) = (U.map φ).D (carry (lmap φ) x) := by
  rw [D_eq, map_add, carry_smul, carry_mulVec, carry_dzCol]; rfl

def factor (k : ℤ) : ℚ := k - 2⁻¹

lemma factor_ne (k : ℤ) : factor k ≠ 0 := by
  intro h
  have h' : (k : ℚ) * 2 = 1 := by
    rw [sub_eq_zero.mp h]; norm_num
  have : k * 2 = 1 := by exact_mod_cast h'
  omega

variable [Algebra ℚ R]

def half (R : Type) [CommRing R] [Algebra ℚ R] := algebraMap ℚ R 2⁻¹

def errorMat : Matrix n n (LP R) :=
  (T 1 : LP R) • U.N + U.g • diagonal fun i => C ((U.δ i : R) + half R)

/-- The two ends. The error estimate is the log condition with
residue 1/2 at infinity. -/
structure Reg : Prop where
  g_plus : Lo U.g 0
  N_plus (i j) : Lo (U.N i j) 0
  g_up : Up U.g (d+1)
  g_top : cf (d+1) U.g = 1
  error (i j) : Up (U.errorMat i j) (d + U.δ i - U.δ j)

lemma D_euler (x) (i) :
    T 1 * U.D x i =
      U.g * alter (fun k => algebraMap ℚ R (factor (k-U.δ i))) (x i) +
      (U.errorMat *ᵥ x) i := by
  have e : alter (fun k => algebraMap ℚ R (factor (k-U.δ i))) (x i) =
      T 1 * dz (x i) - C ((U.δ i : R) + half R) * x i := by
    apply cf_ext; intro k
    rw [cf_alter, map_sub, cf_T_mul, cf_dz, sub_add_cancel, cf_C_mul]
    simp [factor, half]; ring
  rw [e, errorMat, add_mulVec, smul_mulVec, smul_mulVec, D_eq]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dzCol_apply, mulVec_diagonal]
  ring

namespace Reg
variable {U} (r : U.Reg) {x : Col n R} {k : ℤ}
include r

lemma D_plus (hx : Plus x) : Plus (U.D x) :=
  (hx.dz_plus.scale r.g_plus).add (hx.mulVec_plus r.N_plus)

lemma error_wt (hx : Wt U.δ x k) :
    Wt U.δ (U.errorMat *ᵥ x) (k+d) :=
  hx.mulVec fun i j => (r.error i j).mono (by omega)

lemma D_wt (hx : Wt U.δ x k) :
    Wt U.δ (U.D x) (k+d) := by
  intro i
  have h : Up (T 1 * U.D x i) ((d+1)+(k+U.δ i)) := by
    rw [D_euler]
    exact (r.g_up.mul ((hx i).alter _)).add ((r.error_wt hx i).mono (by dsimp only; omega))
  intro j hj
  rw [← add_sub_cancel_right j 1, ← cf_T_mul]
  exact h _ (by dsimp only at hj; omega)

lemma D_top (hx : Wt U.δ x k) (i) :
    cf (k+U.δ i+d) (U.D x i) = algebraMap ℚ R (factor k) * cf (k+U.δ i) (x i) := by
  rw [show k+U.δ i+d = (d+1)+(k+U.δ i)-1 by omega, ← cf_T_mul, D_euler, map_add,
    r.error_wt hx i _ (by dsimp only; omega), add_zero,
    r.g_up.top_mul ((hx i).alter _), r.g_top, one_mul, cf_alter, add_sub_cancel_right]

lemma D_top_ne (hx : Wt U.δ x k) {i}
    (hi : cf (k+U.δ i) (x i) ≠ 0) :
    cf (k+U.δ i+d) (U.D x i) ≠ 0 := by
  rw [r.D_top hx]
  exact (((isUnit_iff_ne_zero.mpr (factor_ne k)).map _).mul_right_eq_zero).not.mpr hi

lemma D_wt_iff :
    Wt U.δ (U.D x) (k+d) ↔ Wt U.δ x k := by
  refine ⟨fun h => wt_reflect fun l hl hu => hu.wt_down fun i => ?_, r.D_wt⟩
  by_contra hn
  exact r.D_top_ne hu hn (h i _ (by dsimp only; omega))

lemma D_minus :
    Wt U.δ (U.D x) d ↔ Wt U.δ x 0 :=
  zero_add (d:ℤ) ▸ r.D_wt_iff (k := 0)

lemma D_injective : Function.Injective U.D := by
  refine (injective_iff_map_eq_zero U.D).mpr fun x h =>
    eq_zero_of_wt (δ := U.δ) fun _ => r.D_wt_iff.mp ?_
  rw [h]; exact Caps.zero

lemma D_low (hx : Plus x) (hl : UpTo (U.D x) (d-1)) : x = 0 := by
  refine eq_zero_of_wt (δ := U.δ) fun _ => wt_reflect fun k _ hu =>
    hu.wt_down fun i => ?_
  by_contra hn
  have := (hx i).of_ne hn
  exact r.D_top_ne hu hn (hl i _ (by dsimp only at *; omega))
