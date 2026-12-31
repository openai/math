module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Duo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Static even-parity Ricci calculation

In area-radius Cartesian coordinates, about Schwarzschild. We use two
types of angular dependence: constant or quadrupolar. This file treats
the general form and reduces the equation to scalar radial expressions.
The calculation is in a differential ring.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Radial

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped TensorLinear

open EE
open scoped Matrix

local notation "I" => Fin 4
local notation "V" R:max => I → R
local notation "M" R:max => Matrix I I R
local notation "C" R:max => I → I → I → R

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-! ## Connection verification -/

structure Connection (D : CoordD I R) (g h : M R) (Γ δ : C R) : Prop where
  metric : IsMetric g
  tors : ∀ i j k, Γ i j k = Γ i k j
  dtors : ∀ i j k, δ i j k = δ i k j
  comp : ∀ i j k, D.dm g i j k =
    ∑ a, (g k a * Γ a i j + g j a * Γ a i k)
  dcomp : ∀ i j k, D.dm h i j k =
    ∑ a, (g k a * δ a i j + g j a * δ a i k + h k a * Γ a i j + h j a * Γ a i k)

namespace Connection

variable {D : CoordD I R} {g h : M R} {Γ δ : C R}
variable (H : Connection D g h Γ δ)
include H

lemma christ : D.christ g = Γ := by
  tensor_linear over ℚ unfolding [CoordD.christ, EE.christ, half]
    [H.comp, H.tors, Matrix.nonsing_inv_mul g H.metric.isUnit_det]

lemma linChrist : D.linChrist g h = δ := by
  tensor_linear over ℚ unfolding [CoordD.linChrist, EE.linChrist, linInv, raise, EE.christ, half]
    [H.dcomp, H.comp, H.dtors, H.tors, Matrix.nonsing_inv_mul g H.metric.isUnit_det]

def tr (Γ : C R) (i : I) : R := ∑ a, Γ a a i

def div (D : CoordD I R) (δ : C R) (i j : I) : R :=
  ∑ a, D a (δ a i j)

def cross (Γ δ : C R) (i j : I) : R :=
  ∑ a, ∑ b, δ a i b * Γ b j a

lemma ric (ht : ∀ i, tr Γ i = 0) (i j : I) :
    D.linRicci g h i j =
      div D δ i j - D j (tr δ i)
      + (∑ a, tr δ a * Γ a i j)
      - cross Γ δ i j - cross Γ δ j i := by
  have hd : D.linDChrist g h = fun p i j k => D p (δ i j k) := by
    rw [← H.linChrist]
    funext p i j k
    exact (D.deriv_linChrist H.metric.isUnit_det h p i j k).symm
  change contract (curl (D.linDChrist g h)
    + wedge (D.linChrist g h) (D.christ g) + wedge (D.christ g) (D.linChrist g h)) i j = _
  rw [hd, H.linChrist, H.christ]
  unfold tr
  rw [map_sum]
  have dt (p i j k : I) : D p (δ i j k) = D p (δ i k j) := congrArg _ (H.dtors ..)
  tensor_linear over ℚ unfolding [contract, curl, wedge, div, tr, cross]
    [ht, H.tors, H.dtors, dt]

end Connection

open Connection

/-! ## Radial-angular algebra -/

/-- Coordinate frame in round Cartesian coordinates,
`t` the unit time covector and `n` the unit radial covector. `z=1/r`. -/
structure Frame (R : Type) [CommRing R] [Algebra ℚ R] where
  D : CoordD I R
  t : V R
  n : V R
  P : M R
  z : R
  /-- Schwarzschild coefficient and its inverse. -/
  f : R
  y : R
  tt : t ⬝ᵥ t = 1
  nn : n ⬝ᵥ n = 1
  tn : t ⬝ᵥ n = 0
  proj : P + Matrix.vecMulVec t t + Matrix.vecMulVec n n = 1
  schwarz : f = 1 - 2*z
  fy : f * y = 1
  Dt : ∀ i j, D i (t j) = 0
  Dn : ∀ i j, D i (n j) = z * P i j
  Dz : ∀ i, D i z = -(z^2) * n i

namespace Frame

variable (W : Frame R)
local notation "t" => W.t
local notation "n" => W.n
local notation "P" => W.P
local notation "D" => W.D

lemma Pt : P *ᵥ t = 0 := by tensor_linear over ℚ [W.proj, W.tt, W.tn]
lemma Pn : P *ᵥ n = 0 := by tensor_linear over ℚ [W.proj, W.nn, W.tn]
lemma Ps : Pᵀ = P := by tensor_linear over ℚ [W.proj]

lemma PP : P * P = P := by tensor_linear over ℚ [W.proj, W.Pn, W.Pt]
lemma Ptr : (∑ a, P a a) = 2 := by tensor_linear over ℚ [W.proj, W.tt, W.nn]

lemma DP (i j k : I) : D i (P j k) = -W.z * (P i j * n k + P i k * n j) := by
  have h := Matrix.ext_iff.mpr W.proj j k
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at h
  have u := congrArg (D i) h
  simp only [map_add, Derivation.leibniz, W.Dn, W.Dt, smul_eq_mul, mul_zero,
    Matrix.one_apply, apply_ite (D i), Derivation.map_one_eq_zero, map_zero, ite_self] at u
  tensor_linear over ℚ [u]

/-- Radial derivative. -/
def diff : Derivation ℚ R R := ∑ i, n i • D i

lemma diff_eq (x : R) : W.diff x = ∑ i, n i * D i x := by
  simp only [diff, Fin.sum_univ_four]
  rfl

structure IsRad (x : R) : Prop where
  eqn : ∀ i, D i x = n i * W.diff x

variable {W} {x x' : R}

lemma isRad_of (h : ∀ i, D i x = x' * n i) : W.IsRad x ∧ W.diff x = x' := by
  have e : W.diff x = x' := by rw [diff_eq]; tensor_linear over ℚ [h, W.nn]
  exact ⟨⟨fun i => by rw [h, e, mul_comm]⟩, e⟩

namespace IsRad

lemma add (h : W.IsRad x) (g : W.IsRad x') : W.IsRad (x+x') :=
  ⟨fun i => by rw [map_add, h.eqn, g.eqn, map_add, mul_add]⟩

lemma neg (h : W.IsRad x) : W.IsRad (-x) :=
  ⟨fun i => by rw [map_neg, map_neg, mul_neg, h.eqn]⟩

lemma sub (h : W.IsRad x) (g : W.IsRad x') : W.IsRad (x-x') :=
  sub_eq_add_neg x x' ▸ h.add g.neg

lemma mul (h : W.IsRad x) (g : W.IsRad x') : W.IsRad (x*x') := by
  refine ⟨fun i => ?_⟩
  rw [Derivation.leibniz, Derivation.leibniz, h.eqn, g.eqn, mul_add]
  exact congrArg₂ _ (mul_left_comm ..) (mul_left_comm ..)

lemma one : W.IsRad 1 :=
  ⟨fun _ => by rw [Derivation.map_one_eq_zero, Derivation.map_one_eq_zero, mul_zero]⟩
lemma der_num (d : Derivation ℚ R R) {m : ℕ} [m.AtLeastTwo] : d (ofNat(m)) = 0 :=
  d.map_natCast m
lemma num {m : ℕ} [m.AtLeastTwo] : W.IsRad (ofNat(m)) := ⟨fun _ => by simp only [der_num, mul_zero]⟩
lemma rat (q : ℚ) : W.IsRad (algebraMap ℚ R q) :=
  ⟨fun _ => by rw [Derivation.map_algebraMap, Derivation.map_algebraMap, mul_zero]⟩
lemma pow (h : W.IsRad x) (m : ℕ) : W.IsRad (x^m) := by
  induction m with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma diff (h : W.IsRad x) : W.IsRad (W.diff x) := by
  have c (i j : I) := W.D.commute i j x
  simp only [h.eqn, Derivation.leibniz, W.Dn] at c
  have s (i j) : n j * D i (W.diff x) = n i * D j (W.diff x) := by
    tensor_linear over ℚ [c, W.Ps]
  refine ⟨fun i => ?_⟩
  rw [diff_eq W (W.diff x)]
  tensor_linear over ℚ [s, W.nn]

end IsRad

lemma rad_z (W : Frame R) : W.IsRad W.z := (isRad_of W.Dz).1
lemma rad_f (W : Frame R) : W.IsRad W.f := W.schwarz ▸ IsRad.one.sub (IsRad.num.mul W.rad_z)
lemma rad_y (W : Frame R) : W.IsRad W.y := by
  have e : W.y * W.f = 1 := (mul_comm ..).trans W.fy
  refine ⟨fun i => ?_⟩
  rw [Derivation.leibniz_of_mul_eq_one _ e, Derivation.leibniz_of_mul_eq_one W.diff e,
    W.rad_f.eqn]
  exact mul_left_comm ..

/-- Connection coefficients `f'/(2f)`, `f f'/2`, `(1-f)/r`. We write
`f'` as `z(1-f)` to separate radial powers. -/
def F (W : Frame R) := half * W.z * (1-W.f) * W.y
def Rtt (W : Frame R) := W.f^2 * W.F
def J (W : Frame R) := W.z * (1-W.f)

variable (W)

lemma diff_z : W.diff W.z = -(W.z^2) := (isRad_of W.Dz).2

lemma diff_f : W.diff W.f = W.z * (1-W.f) := by
  rw [W.schwarz, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, IsRad.der_num, W.diff_z]
  tensor_linear over ℚ

lemma diff_f' : W.diff W.f = 2 * W.f * W.F := by
  rw [W.diff_f]; tensor_linear over ℚ unfolding [F, half] [W.fy]

lemma diff_y : W.diff W.y = -(W.y^2) * W.diff W.f :=
  W.diff.leibniz_of_mul_eq_one ((mul_comm ..).trans W.fy)

lemma diff_y' : W.diff W.y = -2 * W.y * W.F := by
  rw [W.diff_y, W.diff_f']
  tensor_linear over ℚ [W.fy]

def g : M R := Matrix.of fun i j => -W.f * t i * t j + W.y * n i * n j + P i j

def Γ : C R := fun k i j =>
  t k * W.F * (t i * n j + t j * n i) +
    n k * (W.Rtt * t i * t j - W.F * n i * n j + W.J * P i j)

lemma metric : IsMetric W.g := by
  let u : M R := Matrix.of fun i j => -W.y * t i * t j + W.f * n i * n j + P i j
  refine ⟨?_, IsUnit.of_mul_eq_one u.det ?_⟩
  · change W.gᵀ = _
    tensor_linear over ℚ unfolding [g] [W.Ps]
  rw [← Matrix.det_mul]
  refine (congrArg _ ?_).trans Matrix.det_one
  unfold u
  tensor_linear over ℚ unfolding [g]
    [W.Ps, W.Pt, W.Pn, W.fy, W.tt, W.nn, W.tn, W.PP, W.proj]

lemma tors (k i j : I) : W.Γ k i j = W.Γ k j i := by
  tensor_linear over ℚ unfolding [Γ] [W.Ps]

lemma tr_zero (i : I) : tr W.Γ i = 0 := by
  tensor_linear over ℚ unfolding [tr, Γ] [W.tt, W.nn, W.tn, W.Pn, W.Ps]

lemma comp (i j k : I) : W.D.dm W.g i j k =
    ∑ l, (W.g k l * W.Γ l i j + W.g j l * W.Γ l i k) := by
  simp only [CoordD.dm, Matrix.map_apply, g, Matrix.of_apply, map_add, Derivation.leibniz, map_neg,
    W.rad_f.eqn, W.rad_y.eqn, W.diff_f', W.diff_y', W.Dt, W.Dn, W.DP]
  tensor_linear over ℚ unfolding [Γ, Rtt, J]
    [W.tt, W.nn, W.tn, W.Pn, W.Pt, W.Ps, W.fy]

/-- Angular channel data. `lam` is half the spherical eigenvalue;
`U` is angular gradient, `T` tracefree angular Hessian. -/
structure Angle where
  lam : R
  Y : R
  U : V R
  T : M R
  Ut : U ⬝ᵥ t = 0
  Un : U ⬝ᵥ n = 0
  Tt : T *ᵥ t = 0
  Tn : T *ᵥ n = 0
  Ts : Tᵀ = T
  Ttr : (∑ a, T a a) = 0
  DY : ∀ i, D i Y = W.z * U i
  DU : ∀ i j, D i (U j) = W.z * (T i j - lam * Y * P i j - n j * U i)
  DT : ∀ i j k, D i (T j k) = W.z *
    (-P i j * U k - P i k * U j + P j k * U i - n j * T i k - n k * T i j)

structure Amps where
  A : R
  B : R
  H : R
  S : R
  rA : W.IsRad A
  rB : W.IsRad B
  rH : W.IsRad H
  rS : W.IsRad S

variable {W}
section
variable (hue : W.Angle)
local notation "Y" => hue.Y
local notation "U" => hue.U
local notation "T" => hue.T
local notation "lam" => hue.lam
local notation "z" => W.z

lemma Angle.PU : P *ᵥ U = U := by tensor_linear over ℚ [W.proj, hue.Ut, hue.Un]
lemma Angle.PT : P * T = T := by tensor_linear over ℚ [W.proj, hue.Ts, hue.Tt, hue.Tn]

/-- Even-parity symmetric tensor with five radial coefficients. -/
def Angle.table (M₀ B₀ K₀ V₀ D₀ : R) : M R :=
  Matrix.of fun i j =>
    Y * (M₀ * t i * t j + B₀ * n i * n j + V₀ * P i j)
    + K₀ * (n i * U j + n j * U i)
    + D₀ * T i j

namespace Amps

variable (s : W.Amps)

/-- The metric perturbation. -/
def perturb : M R := hue.table (-W.f * s.A) (W.y * s.B) 0 s.H s.S

/-! ### Connection variation

Named coefficients below to keep track of all the blocks.
-/

def a := half * W.diff s.A
def e := z * half * s.A
def b := half * W.diff s.B
def k := z * half * s.B
def c := half * W.diff s.H
def d := half * W.diff s.S

def m := W.f^2 * (s.a + W.F * (s.A-s.B))
def v := W.f * (z * (s.B-s.H) - s.c)
def w := -W.f * (z * s.S + s.d)
def u := W.f * s.e
def h := -W.y * s.k
def p := z * half * (s.H + s.S)
def q := -(z * half * (s.H + 3*s.S))

def l := s.a + s.b + 2*s.c
def L := s.e + s.k + z*s.H

def timeRow : M R := Matrix.of fun i j =>
  s.a * Y * (t i * n j + t j * n i) + s.e * (t i * U j + t j * U i)

def radialRow := hue.table s.m s.b s.k s.v s.w

def angular : C R := fun r i j =>
  U r * (s.u * t i * t j + s.h * n i * n j + s.q * P i j)
    + n i * (s.c * Y * P r j + s.d * T r j)
    + n j * (s.c * Y * P r i + s.d * T r i)
    + s.p * (P r i * U j + P r j * U i)

def δ : C R := fun r i j =>
  t r * s.timeRow hue i j + n r * s.radialRow hue i j + s.angular hue r i j

lemma dtors (r i j : I) : s.δ hue r i j = s.δ hue r j i := by
  tensor_linear over ℚ unfolding [δ, timeRow, radialRow, angular, Angle.table] [W.Ps, hue.Ts]

lemma ang_t (i j : I) : (∑ r, t r * s.angular hue r i j) = 0 := by
  tensor_linear over ℚ unfolding [angular] [hue.Ut, W.Ps, W.Pt, hue.Ts, hue.Tt]

lemma ang_n (i j : I) : (∑ r, n r * s.angular hue r i j) = 0 := by
  tensor_linear over ℚ unfolding [angular] [hue.Un, W.Ps, W.Pn, hue.Ts, hue.Tn]

lemma δ_t (i j : I) :
    (∑ r, t r * s.δ hue r i j) = s.timeRow hue i j := by
  tensor_linear over ℚ unfolding [δ] [W.tt, W.tn, s.ang_t hue]

lemma δ_n (i j : I) :
    (∑ r, n r * s.δ hue r i j) = s.radialRow hue i j := by
  tensor_linear over ℚ unfolding [δ] [W.nn, W.tn, s.ang_n hue]

lemma δ_P (i j k₀ : I) :
    (∑ r, P k₀ r * s.δ hue r i j) = s.angular hue k₀ i j := by
  unfold δ
  tensor_linear over ℚ [W.Pn, W.Pt, W.proj, s.ang_t hue, s.ang_n hue]

lemma lower (i j k₀ : I) : (∑ r, W.g k₀ r * s.δ hue r i j) =
    -W.f * t k₀ * s.timeRow hue i j + W.y * n k₀ * s.radialRow hue i j
      + s.angular hue k₀ i j := by
  tensor_linear over ℚ unfolding [g] [s.δ_t hue, s.δ_n hue, s.δ_P hue]

lemma lower' (i j k₀ : I) : (∑ r, s.perturb hue k₀ r * W.Γ r i j) =
    -W.f * t k₀ * s.A * Y * W.F * (t i * n j + t j * n i) +
    W.y * n k₀ * s.B * Y *
      (W.Rtt * t i * t j - W.F * n i * n j + W.J * P i j) := by
  tensor_linear over ℚ unfolding [perturb, Angle.table, Γ]
    [W.tt, W.nn, W.tn, W.Pn, W.Pt, hue.Tt, hue.Tn]

lemma connection : Connection D W.g (s.perturb hue) W.Γ (s.δ hue) where
  metric := W.metric
  tors := W.tors
  dtors := s.dtors hue
  comp := W.comp
  dcomp i j k₀ := by
    simp only [Finset.sum_add_distrib, s.lower hue, s.lower' hue]
    simp only [CoordD.dm, Matrix.map_apply, perturb, Angle.table, Matrix.of_apply, zero_mul,
      add_zero, map_add, Derivation.leibniz, map_neg, hue.DY, hue.DT, W.DP, W.Dt, W.Dn,
      W.rad_f.eqn, W.rad_y.eqn, W.diff_f', W.diff_y', s.rA.eqn, s.rB.eqn, s.rH.eqn, s.rS.eqn]
    tensor_linear over ℚ unfolding [timeRow, radialRow, Angle.table, angular,
      m, v, w, u, h, p, q, a, e, b, k, c, d, half, J, Rtt] [W.fy, W.Ps, hue.Ts]

lemma trace (i : I) : tr (s.δ hue) i = s.l * Y * n i + s.L * U i := by
  tensor_linear over ℚ unfolding [δ, timeRow, radialRow, Angle.table, angular, tr,
    l, L, p, q, half] [W.tt, W.nn, W.tn, W.Ps, W.Pn, hue.Ts, hue.Tn, hue.Ut,
    hue.Un, W.Ptr, hue.PU, hue.Ttr]

/-- The connection-trace term in Ricci. -/
lemma traceTerm (i j : I) : (∑ r, tr (s.δ hue) r * W.Γ r i j) =
    hue.table (s.l*W.Rtt) (-s.l*W.F) 0 (s.l*W.J) 0 i j := by
  tensor_linear over ℚ unfolding [Γ, Angle.table] [s.trace hue, W.nn, W.tn, hue.Ut, hue.Un]

/-- Cross contraction. -/
lemma cross' (i j : I) :
    cross W.Γ (s.δ hue) i j =
      Y * ((W.F*s.m + W.Rtt*s.a) * t i * t j + W.F*(s.a-s.b) * n i * n j +
        W.J*s.c * P i j)
      + W.F*(s.e-s.k) * U i * n j + W.J*s.h * n i * U j + W.J*s.d * T i j := by
  tensor_linear over ℚ unfolding
    [Γ, cross, timeRow, radialRow, Angle.table, angular]
    [s.δ_t hue, s.δ_n hue, s.δ_P hue, W.tt, W.nn, W.tn, W.Ps, W.Pn, W.Pt, hue.Ts, hue.Tn,
    hue.Tt, hue.Un, hue.Ut]

lemma crossTerm (i j : I) :
    cross W.Γ (s.δ hue) i j + cross W.Γ (s.δ hue) j i =
      hue.table (2*(W.F*s.m + W.Rtt*s.a)) (2*W.F*(s.a-s.b))
        (W.F*(s.e-s.k) + W.J*s.h) (2*W.J*s.c) (2*W.J*s.d) i j := by
  tensor_linear over ℚ unfolding [Angle.table] [s.cross' hue, W.Ps, hue.Ts]

/-! ### Derivatives -/

lemma rad_a : W.IsRad s.a := (IsRad.rat _).mul s.rA.diff
lemma rad_b : W.IsRad s.b := (IsRad.rat _).mul s.rB.diff
lemma rad_c : W.IsRad s.c := (IsRad.rat _).mul s.rH.diff
lemma rad_d : W.IsRad s.d := (IsRad.rat _).mul s.rS.diff
lemma rad_e : W.IsRad s.e := (W.rad_z.mul (IsRad.rat _)).mul s.rA
lemma rad_k : W.IsRad s.k := (W.rad_z.mul (IsRad.rat _)).mul s.rB
lemma rad_p : W.IsRad s.p := (W.rad_z.mul (IsRad.rat _)).mul (s.rH.add s.rS)
lemma rad_q : W.IsRad s.q :=
  ((W.rad_z.mul (IsRad.rat _)).mul (s.rH.add (IsRad.num.mul s.rS))).neg
lemma rad_u : W.IsRad s.u := W.rad_f.mul s.rad_e
lemma rad_h : W.IsRad s.h := W.rad_y.neg.mul s.rad_k
lemma rad_l : W.IsRad s.l := (s.rad_a.add s.rad_b).add (IsRad.num.mul s.rad_c)
lemma rad_L : W.IsRad s.L := (s.rad_e.add s.rad_k).add (W.rad_z.mul s.rH)

lemma diff_L : W.diff s.L = z * (s.l-s.L) := by
  simp only [L, e, k, half, map_add, Derivation.leibniz, Derivation.map_algebraMap, W.diff_z]
  tensor_linear over ℚ unfolding [l, a, b, c, half]

lemma traceDer (i j : I) :
    D j (tr (s.δ hue) i) =
      hue.table 0 (W.diff s.l) (z*(s.l-s.L)) (z*(s.l-lam*s.L)) (z*s.L) i j := by
  simp only [s.trace hue, map_add, Derivation.leibniz, hue.DU, hue.DY,
    W.Dn, s.rad_l.eqn, s.rad_L.eqn, s.diff_L]
  tensor_linear over ℚ unfolding [Angle.table] [W.Ps, hue.Ts]

lemma timeDer (i j : I) :
    (∑ r, D r (t r * s.timeRow hue i j)) = 0 := by
  simp only [timeRow, Matrix.of_apply, Derivation.leibniz, W.Dt, map_add,
    W.Dn, hue.DY, hue.DU, s.rad_a.eqn, s.rad_e.eqn, smul_zero, add_zero]
  tensor_linear over ℚ [hue.Ut, W.tn, W.Ps, W.Pt, hue.Ts, hue.Tt]

def plus (W : Frame R) (x : R) : R := W.diff x + 2*W.z*x

lemma radialDer (i j : I) :
    (∑ r, D r (n r * s.radialRow hue i j)) =
      hue.table (plus W s.m) (plus W s.b) (plus W s.k) (plus W s.v) (plus W s.w) i j := by
  simp only [radialRow, Angle.table, Matrix.of_apply, Derivation.leibniz, map_add, W.Dn,
    W.Dt, hue.DY, hue.DU, hue.DT, W.DP, plus, diff_eq, smul_zero, zero_add]
  tensor_linear over ℚ [W.Ps, W.Pn, hue.Ts, hue.Tn, hue.Un, W.Ptr]

lemma angularDer (i j : I) :
    (∑ r, D r (s.angular hue r i j)) =
      z * hue.table (-2*lam*s.u) (-2*lam*s.h - 4*s.c)
        (s.h - s.q + s.c - 2*s.d - 3*s.p)
        (-2*lam*(s.q+s.p) + 2*s.c) (2*(s.d+s.p)) i j := by
  simp only [angular, map_add, Derivation.leibniz, W.Dt, W.Dn, hue.DY, hue.DU, hue.DT,
    W.DP, s.rad_c.eqn, s.rad_d.eqn, s.rad_u.eqn, s.rad_h.eqn, s.rad_p.eqn, s.rad_q.eqn,
    smul_zero, zero_add]
  tensor_linear over ℚ unfolding [Angle.table] [W.Ps, W.Pn, W.Ptr, hue.PU, hue.Ttr, hue.Un,
    hue.PT, W.PP, hue.Tn, hue.Ts]

/-! ## Scalar operators and result -/

def timeOp (L₂ : R) :=
  plus W s.m + z*(-2*L₂*s.u)
    + s.l*W.Rtt - 2*(W.F*s.m + W.Rtt*s.a)

def radialOp (L₂ : R) :=
  plus W s.b + z*(-2*L₂*s.h - 4*s.c) - W.diff s.l
    - s.l*W.F - 2*W.F*(s.a-s.b)

def mixedOp :=
  plus W s.k + z*(s.h - s.q + s.c - 2*s.d - 3*s.p)
    - z*(s.l-s.L) - (W.F*(s.e-s.k) + W.J*s.h)

def traceOp (L₂ : R) :=
  plus W s.v + z*(-2*L₂*(s.q+s.p) + 2*s.c)
    - z*(s.l-L₂*s.L) + s.l*W.J - 2*W.J*s.c

def fringeOp :=
  plus W s.w + z*(2*(s.d+s.p))
    - z*s.L - 2*W.J*s.d

theorem linRicci :
    W.D.linRicci W.g (s.perturb hue) =
      hue.table (s.timeOp lam) (s.radialOp lam)
        s.mixedOp (s.traceOp lam) s.fringeOp := by
  ext i j
  rw [(s.connection hue).ric W.tr_zero, s.traceTerm hue, sub_sub _ (cross ..),
    s.crossTerm hue, s.traceDer hue]
  simp only [div, δ, map_add, Finset.sum_add_distrib, s.timeDer hue,
    s.radialDer hue, s.angularDer hue]
  tensor_linear over ℚ unfolding [Angle.table, timeOp, radialOp, mixedOp, traceOp, fringeOp]

/-! ## Reduced expressions -/

lemma F_eq (W : Frame R) : W.F = W.z ^ 2 * W.y := by
  tensor_linear over ℚ unfolding [F, half] [W.schwarz]

lemma diff_f'' (W : Frame R) : W.diff W.f = 2 * W.z^2 := by
  tensor_linear over ℚ [W.diff_f, W.schwarz]

lemma diff_F (W : Frame R) :
    W.diff W.F = -2 * W.F * (W.F + W.z) := by
  rw [F_eq, sq, Derivation.leibniz, Derivation.leibniz, W.diff_z, W.diff_y, diff_f'']
  tensor_linear over ℚ

lemma diff_A : W.diff s.A = 2 * s.a := by tensor_linear over ℚ unfolding [a, half]
lemma diff_B : W.diff s.B = 2 * s.b := by tensor_linear over ℚ unfolding [b, half]
lemma diff_H : W.diff s.H = 2 * s.c := by tensor_linear over ℚ unfolding [c, half]
lemma diff_S : W.diff s.S = 2 * s.d := by tensor_linear over ℚ unfolding [d, half]

lemma time_eq (L₂ : R) :
    s.timeOp L₂ = W.f^2 * (W.diff s.a + 2*z*s.a + W.F*(3*s.a-s.b+2*s.c-L₂*s.A)) := by
  simp only [timeOp, plus, m, sq, Derivation.leibniz, map_add, map_sub,
    W.diff_f', diff_F, diff_A, diff_B]
  tensor_linear over ℚ unfolding [l, u, e, Rtt, half] [F_eq W, W.fy]

lemma radial_eq (L₂ : R) :
    s.radialOp L₂ = -W.diff s.a - 2*W.diff s.c + 2*z*(s.b-2*s.c)
      - W.F*(3*s.a-s.b+2*s.c-L₂*s.B) := by
  simp only [radialOp, l, map_add, Derivation.leibniz, IsRad.der_num]
  tensor_linear over ℚ unfolding [plus, h, k, half] [F_eq W]

lemma mixed_eq :
    s.mixedOp = z*(s.k-s.a-s.c+s.e-2*s.d) - W.F*(s.e-s.k) := by
  simp only [mixedOp, plus, k, half, Derivation.leibniz, W.diff_z,
    Derivation.map_algebraMap, diff_B]
  tensor_linear over ℚ unfolding [l, L, h, k, J, p, q, half] [W.fy]

lemma fringe_eq :
    s.fringeOp = -W.f*(W.diff s.d+2*z*s.d) - 2*z^2*s.d - z*(s.e+s.k) := by
  simp only [fringeOp, plus, w, Derivation.leibniz, map_add, map_neg,
    diff_f'', W.diff_z, diff_S]
  tensor_linear over ℚ unfolding [L, p, J, half] [W.schwarz]

lemma trace_eq (L₂ : R) :
    s.traceOp L₂ = -W.f*(W.diff s.c+z*(s.a-s.b+4*s.c))
      + z^2*(s.B-s.H-2*s.c+L₂*(2*s.S+s.H+half*(s.A+s.B))) := by
  simp only [traceOp, plus, v, Derivation.leibniz, map_sub, diff_B, diff_H, diff_f'', W.diff_z]
  tensor_linear over ℚ unfolding [l, L, e, k, p, q, J, half] [W.schwarz]

end Amps

/-! ## Model amplitudes -/

open Amps

variable (W)
/-- Radial input for explicit solutions. The auxiliary scalar `s` is a
logarithm of `f`, up to constant. -/
structure Seed where
  r : R
  s : R
  rz : r * W.z = 1
  Dr : ∀ i, D i r = 1 * n i
  Ds : ∀ i, D i s = (2*W.F) * n i

namespace Seed
variable {W}
variable (e : W.Seed)
local notation "r" => e.r
local notation "s" => e.s
local notation "Q" => algebraMap ℚ R

lemma rad_r : W.IsRad r := (isRad_of e.Dr).1
lemma rad_s : W.IsRad s := (isRad_of e.Ds).1
lemma diff_r : W.diff r = 1 := (isRad_of e.Dr).2
lemma diff_s : W.diff s = 2*W.F := (isRad_of e.Ds).2

/-- Partial fractions. The relations `rz`, `zy`, `ry` suffice to reduce
any product to a sum of polynomials in single variables. -/
lemma zy (W : Frame R) : 2 * W.z * W.y = W.y - 1 := by
  have a := W.fy
  rw [W.schwarz] at a
  tensor_linear over ℚ [a => [1]]

lemma ry : r * W.y = r + 2*W.y := by
  have a : 2*z*W.y*r = (W.y-1)*r := by rw [zy]
  tensor_linear over ℚ [a => [1], e.rz]

def static : W.Amps where
  A := r^2 + Q (8/3)*r + 10
  B := r^2 + Q (20/3)*r - 3
  H := Q (2/3)*(r^2 + 7*r) + 7
  S := 0
  rA := ((e.rad_r.pow _).add ((IsRad.rat _).mul e.rad_r)).add .num
  rB := ((e.rad_r.pow _).add ((IsRad.rat _).mul e.rad_r)).sub .num
  rH := ((IsRad.rat _).mul ((e.rad_r.pow _).add (IsRad.num.mul e.rad_r))).add .num
  rS := ⟨fun _ => by rw [map_zero, map_zero, mul_zero]⟩

def legendre := r*(r-2)*s + 2*r - 2 - Q (8/15)*z*W.y - Q (4/5)*z

lemma rad_legendre : W.IsRad e.legendre :=
  (((((e.rad_r.mul (e.rad_r.sub .num)).mul e.rad_s).add (IsRad.num.mul e.rad_r)).sub .num).sub
    (((IsRad.rat _).mul W.rad_z).mul W.rad_y)).sub ((IsRad.rat _).mul W.rad_z)

def electric : W.Amps where
  A := -e.legendre
  B := e.legendre
  H := (r^2 - Q (12/5))*s + 2*r + Q (118/75) - Q (8/5)*z
  S := Q (2/15)*s + Q (32/225)
  rA := e.rad_legendre.neg
  rB := e.rad_legendre
  rH := (((((e.rad_r.pow _).sub (.rat _)).mul e.rad_s).add (IsRad.num.mul e.rad_r)).add
    (.rat _)).sub ((IsRad.rat _).mul W.rad_z)
  rS := ((IsRad.rat _).mul e.rad_s).add (.rat _)

/-- Differentiate any remaining scalar formulas, then use partial fractions. -/
local macro "radial_eqn " W:ident  e:ident : tactic =>
  `(tactic|
    (simp only [Amps.e, k, static, electric, legendre, half, sq, map_add, map_sub, map_neg,
        Derivation.leibniz, IsRad.der_num, Derivation.map_one_eq_zero, Derivation.map_algebraMap,
        diff_z, diff_r, diff_s, diff_y', smul_zero, zero_add, add_zero] <;>
     tensor_linear over ℚ [F_eq $W, schwarz $W, rz $e, zy $W, ry $e]))

lemma static_a : e.static.a = r + Q (4/3) := by unfold a; radial_eqn W e
lemma static_b : e.static.b = r + Q (10/3) := by unfold b; radial_eqn W e
lemma static_c : e.static.c = Q (2/3)*r + Q (7/3) := by unfold c; radial_eqn W e

lemma electric_a : e.electric.a = -e.electric.b := by
  unfold a b
  change half * W.diff (-e.legendre) = -(half * W.diff e.legendre)
  rw [map_neg, mul_neg]

lemma electric_b : e.electric.b = (r-1)*s + 2 + Q (4/15)*(z*W.y)^2 + Q (2/5)*z^2 := by
  unfold b; radial_eqn W e

lemma electric_c :
    e.electric.c = r*s + 2 + Q (4/5)*(z*W.y) + Q (6/5)*z + Q (4/5)*z^2 := by
  unfold c; radial_eqn W e

lemma electric_d :
    e.electric.d = Q (1/15)*(z*W.y-z) := by
  unfold d; radial_eqn W e

lemma static_time : e.static.timeOp 0 = 3*W.f := by
  rw [time_eq, static_a, static_b, static_c]
  radial_eqn W e

lemma static_radial : e.static.radialOp 0 = -3*W.y := by
  rw [radial_eq, static_a, static_b, static_c]
  radial_eqn W e

lemma static_trace : e.static.traceOp 0 = -3 := by
  rw [trace_eq, static_a, static_b, static_c]
  radial_eqn W e

lemma electric_time : e.electric.timeOp 3 = 0 := by
  rw [time_eq, electric_a, electric_b, electric_c]
  apply mul_eq_zero_of_right
  radial_eqn W e

lemma electric_radial : e.electric.radialOp 3 = 0 := by
  rw [radial_eq, electric_a, electric_b, electric_c]
  radial_eqn W e

lemma electric_trace : e.electric.traceOp 3 = 0 := by
  rw [trace_eq, electric_a, electric_b, electric_c]
  radial_eqn W e

lemma electric_mixed : e.electric.mixedOp = 0 := by
  rw [mixed_eq, electric_a, electric_b, electric_c, electric_d]
  radial_eqn W e

lemma electric_fringe : e.electric.fringeOp = 0 := by
  rw [fringe_eq, electric_d]
  radial_eqn W e

end Seed
end

variable (W)

/-! ## Monopole and quadrupole -/

def mono : W.Angle where
  lam := 0
  Y := 1
  U := 0
  T := 0
  Ut := zero_dotProduct _
  Un := zero_dotProduct _
  Tt := Matrix.zero_mulVec _
  Tn := Matrix.zero_mulVec _
  Ts := Matrix.transpose_zero
  Ttr := by simp
  DY _ := by rw [Derivation.map_one_eq_zero, Pi.zero_apply, mul_zero]
  DU _ _ := by simp
  DT _ _ _ := by simp

structure STF where
  S : M R
  symm : Sᵀ = S
  trace : (∑ i, S i i) = 0
  spatial : S *ᵥ t = 0
  const : ∀ i j k, D i (S j k) = 0

namespace STF

variable {W} (s : W.STF)

def Y := n ⬝ᵥ (s.S *ᵥ n)
def U := (2 : R) • (P *ᵥ (s.S *ᵥ n))
def T := (2 : R) • (P * s.S * P) + s.Y • P

lemma DY (i : I) : D i s.Y = W.z * s.U i := by
  simp only [Y, Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, W.Dn, s.const]
  tensor_linear over ℚ unfolding [U] [W.Ps, s.symm]

lemma DU (i j : I) :
    D i (s.U j) = W.z * (s.T i j - 3 * s.Y * P i j - n j * s.U i) := by
  simp only [U, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Derivation.leibniz,
    map_sum, IsRad.der_num, W.Dn, W.DP, s.const]
  tensor_linear over ℚ unfolding [T, Y] [W.Ps, s.symm]

lemma DT (i j k : I) :
    D i (s.T j k) = W.z *
      (-P i j * s.U k - P i k * s.U j + P j k * s.U i - n j * s.T i k - n k * s.T i j) := by
  simp only [T, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    map_add, map_sum, Derivation.leibniz, s.DY, W.DP, IsRad.der_num, s.const]
  tensor_linear over ℚ unfolding [U] [W.Ps, s.symm]

def quad : W.Angle where
  lam := 3
  Y := s.Y
  U := s.U
  T := s.T
  Ut := by tensor_linear over ℚ unfolding [U] [W.Ps, W.Pt]
  Un := by tensor_linear over ℚ unfolding [U] [W.Ps, W.Pn]
  Tt := by tensor_linear over ℚ unfolding [T] [W.Pt]
  Tn := by tensor_linear over ℚ unfolding [T] [W.Pn]
  Ts := by tensor_linear over ℚ unfolding [T] [W.Ps, s.symm]
  Ttr := by tensor_linear over ℚ unfolding [T, Y] [W.PP, W.Ptr, W.proj, s.spatial, s.trace]
  DY := s.DY
  DU := s.DU
  DT := s.DT

end STF

variable {W}

theorem Seed.static_ric (e : W.Seed) :
    W.D.linRicci W.g (e.static.perturb W.mono) = (-3:R) • W.g := by
  rw [Amps.linRicci, show W.mono.lam = 0 from rfl, e.static_time, e.static_radial, e.static_trace]
  ext i j
  simp only [mono, Angle.table, Matrix.of_apply]
  tensor_linear over ℚ unfolding [g]

theorem Seed.electric_ric (e : W.Seed) (s : W.STF) :
    W.D.linRicci W.g (e.electric.perturb s.quad) = 0 := by
  rw [Amps.linRicci, show s.quad.lam = 3 from rfl, e.electric_time, e.electric_radial,
    e.electric_trace, e.electric_mixed, e.electric_fringe]
  tensor_linear over ℚ unfolding [Angle.table]

end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tide.Radial
