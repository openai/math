module

public import OAI.NumberTheory.Beal.Edwards.Form
public import Mathlib.Basic.Real.Basic

import OAI.NumberTheory.Beal.Tactic.PackedRing

/-!
# Icosahedral identities

See Form for context/credits. We use the classical icosahedral binary forms
(Klein), here scaled to allow easy calculations over the reals. We include
explicit polar and transformation formulas.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

@[ext] structure Point where
  u : ℝ
  v : ℝ

def add (P Q : Point) : Point := ⟨P.u + Q.u, P.v + Q.v⟩
def dil (a : ℝ) (P : Point) : Point := ⟨a * P.u, a * P.v⟩
def det (P Q : Point) : ℝ := P.u * Q.v - P.v * Q.u

def Z (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  -1728 * (u^11 * v + 11*u^6*v^6 - u*v^11)

def Y (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  -20736 * (u^20 - 228*u^15*v^5 + 494*u^10*v^10 + 228*u^5*v^15 + v^20)

def X (P : Point) : ℝ :=
  let u := P.u; let v := P.v;
  2985984 * (-u^30 - 522*u^25*v^5 + 10005*u^20*v^10 + 10005*u^10*v^20 +
    522*u^5*v^25 - v^30)

/-- (-Z_v, Z_u) / 12 -/
def WZ (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨144 * (u^11 + 66*u^6*v^5 - 11*u*v^10),
   -144 * (11*u^10*v + 66*u^5*v^6 - v^11)⟩

/-- (-Y_v, Y_u) / 20 -/
def WY (P : Point) : Point :=
  let u := P.u; let v := P.v;
  ⟨20736*v^4 * (-57*u^15 + 247*u^10*v^5 + 171*u^5*v^10 + v^15),
   20736*u^4 * (-u^15 + 171*u^10*v^5 - 247*u^5*v^10 - 57*v^15)⟩

/-! ## Polar coefficients of the degree-twelve Klein form

In `Z (u P + v Q)` the coefficient of `u^(12-i) v^i` is the polar
coefficient times `choose(12,i)`, divided by seven when `i = 6`.
This is the basis of `Form`. Swapping `P` and `Q` gives the opposite slot.
-/

/-- Slot 1 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff1 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (11 * a * u^10 * v + 66 * a * u^5 * v^6 - a * v^11 + b * u^11 + 66 * b * u^6 * v^5 - 11 *
    b * u * v^10)

/-- Slot 2 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff2 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (10 * a^2 * u^9 * v + 30 * a^2 * u^4 * v^6 + 2 * a * b * u^10 + 72 * a * b * u^5 * v^5 -
    2 * a * b * v^10 + 30 * b^2 * u^6 * v^4 - 10 * b^2 * u * v^9)

/-- Slot 3 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff3 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (9 * a^3 * u^8 * v + 12 * a^3 * u^3 * v^6 + 3 * a^2 * b * u^9 + 54 * a^2 * b * u^4 * v^5
    + 54 * a * b^2 * u^5 * v^4 - 3 * a * b^2 * v^9 + 12 * b^3 * u^6 * v^3 - 9 * b^3 * u * v^8)

/-- Slot 4 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff4 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (8 * a^4 * u^7 * v + 4 * a^4 * u^2 * v^6 + 4 * a^3 * b * u^8 + 32 * a^3 * b * u^3 * v^5 +
    60 * a^2 * b^2 * u^4 * v^4 + 32 * a * b^3 * u^5 * v^3 - 4 * a * b^3 * v^8 + 4 * b^4 * u^6 *
    v^2 - 8 * b^4 * u * v^7)

/-- Slot 5 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff5 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (7 * a^5 * u^6 * v + a^5 * u * v^6 + 5 * a^4 * b * u^7 + 15 * a^4 * b * u^2 * v^5 + 50 *
    a^3 * b^2 * u^3 * v^4 + 50 * a^2 * b^3 * u^4 * v^3 + 15 * a * b^4 * u^5 * v^2 - 5 * a * b^4 *
    v^7 + b^5 * u^6 * v - 7 * b^5 * u * v^6)

/-- Slot 6 of the degree-twelve form `Z` in the polar basis of `Form`. -/
def polarCoeff6 (P Q : Point) : ℝ :=
  let u := P.u; let v := P.v;
  let a := Q.u; let b := Q.v;
  -144 * (42 * a^6 * u^5 * v + a^6 * v^6 + 42 * a^5 * b * u^6 + 36 * a^5 * b * u * v^5 + 225 * a^4
    * b^2 * u^2 * v^4 + 400 * a^3 * b^3 * u^3 * v^3 + 225 * a^2 * b^4 * u^4 * v^2 + 36 * a * b^5 *
    u^5 * v - 42 * a * b^5 * v^6 + b^6 * u^6 - 42 * b^6 * u * v^5)

def polar (P Q : Point) : Form ℝ :=
  ⟨Z P, polarCoeff1 P Q, polarCoeff2 P Q, polarCoeff3 P Q, polarCoeff4 P Q, polarCoeff5 P Q,
   polarCoeff6 P Q,
   polarCoeff5 Q P, polarCoeff4 Q P, polarCoeff3 Q P, polarCoeff2 Q P, polarCoeff1 Q P, Z Q⟩

variable (P Q : Point)

local macro "klein_ident" : tactic => `(tactic|
  (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6,
    add, dil, det, X, Y, Z, WZ, WY]
   all_goals packed_ring))

lemma syzygy : Z P ^ 5 + Y P ^ 3 + X P ^ 2 = 0 := by klein_ident

lemma Z_dil (a : ℝ) : Z (dil a P) = a^12 * Z P := by klein_ident

lemma Y_dil (a : ℝ) : Y (dil a P) = a^20 * Y P := by klein_ident

lemma hessian :
    Y P * (det P Q)^2 = Z P * polarCoeff2 P Q - polarCoeff1 P Q ^ 2 := by klein_ident

lemma jacobian :
    2 * (det P Q ^ 3 * X P) =
    Z P * (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q)
    - 2 * polarCoeff1 P Q * (Y P * det P Q ^ 2) := by klein_ident

lemma transvectant :
    Z P * polarCoeff4 P Q - 4 * polarCoeff1 P Q * polarCoeff3 P Q + 3 * polarCoeff2 P Q ^ 2 = 0 := by
  klein_ident

/-- Candidate second vector in the frame constructed from a target solution. -/
def partner (P : Point) (a b : ℝ) : Point := add (dil a (WZ P)) (dil b (WY P))

lemma det_partner (a b : ℝ) :
    det P (partner P a b) = a * Z P + b * Y P := by
  unfold partner
  klein_ident

lemma Z_partner (a b : ℝ) :
    dil (Z P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WZ P)) (dil (-b * X P) P) := by
  unfold partner; ext <;> klein_ident

lemma Y_partner (a b : ℝ) :
    dil (Y P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WY P)) (dil (a * X P) P) := by
  unfold partner; ext <;> klein_ident

lemma Z_vector :
    dil (Z P) Q = add (dil (det P Q) (WZ P)) (dil (polarCoeff1 P Q) P) := by
  ext <;> klein_ident

lemma Y_vector :
    dil (2 * Y P * det P Q ^ 2) Q =
      add (dil 2 (dil (det P Q ^ 2 * det P Q) (WY P)))
        (dil (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) P) := by
  ext <;> klein_ident

/- Form identities -/

local macro "form_ident" : tactic => `(tactic|
  (refine Form.ext fun i => ?_
   cases i <;>
    dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;>
    (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;>
    klein_ident))

lemma swap_polar : polar Q P = (polar P Q).swap := by form_ident

lemma scale_polar (a : ℝ) : polar P (dil a Q) = (polar P Q).scale a := by form_ident

lemma shear_polar (a : ℝ) :
    polar P (add Q (dil a P)) = (polar P Q).shear a := by form_ident

lemma polar_WZ : polar P (WZ P) = chartZ (X P) (Y P) (Z P) := by form_ident

lemma polar_WY : polar P (WY P) = chartY (X P) (Y P) (Z P) := by form_ident

lemma eval_polar (m : ℝ) (n : ℕ) :
    (polar P Q).eval m n =
      (Z (add (dil m P) (dil n Q)), Y (add (dil m P) (dil n Q)) * det P Q ^ 2) := by
  apply Prod.ext <;>
    simp only [polar, Form.eval, Form.hor10, nsmul_eq_mul, Nat.cast_ofNat] <;>
    generalize (n : ℝ) = t <;>
    klein_ident

private lemma scale_one (v : Form ℝ) : v.scale 1 = v := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, one_pow, one_mul]

lemma scale_chartZ (x y z : ℝ) {a : ℝ} (ha : a^2 = 1) :
    (chartZ x y z).scale a = chartZ (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · form_ident

lemma scale_chartY (x y z : ℝ) {a : ℝ} (ha : a^2 = 1) :
    (chartY x y z).scale a = chartY (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · form_ident

lemma recoverZ (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (Z P) =
      (chartZ (det P Q * X P) (Y P) (Z P)).shear (polarCoeff1 P Q) := by
  rw [← scale_polar, Z_vector, shear_polar, scale_polar, polar_WZ, scale_chartZ _ _ _ h]

lemma recoverY (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (2 * Y P) =
      ((chartY (det P Q * X P) (Y P) (Z P)).scale 2).shear
        (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) := by
  have e := Y_vector P Q
  rw [h, mul_one, one_mul] at e
  rw [← scale_polar, e, shear_polar, scale_polar, scale_polar, polar_WY, scale_chartY _ _ _ h]

end
end OAI.NumberTheory.Beal.Edwards
