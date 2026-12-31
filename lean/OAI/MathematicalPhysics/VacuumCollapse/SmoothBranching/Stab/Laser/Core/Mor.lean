module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Stress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Morawetz identity near an axis

Write `a` for the contravariant principal metric. Near an axis
moving approximately normally to the slices (for an approximate
metric `m`),
write `X` for spatial displacement and `r` for regularized spatial
distance. We test by

    r⁻ᵖ (X·∂u + u)

with `p` **slightly** less than 1. There are no dyadic partitions.
For wavelength scale `1/K` we will take `1-p=1/log K`. The
identity measures `r⁻¹` times the square of both `∂u` and `u/r`,
including in the innermost core, with logarithmic loss. This loss
is harmless against power savings in the coefficients of the
potentially concentrated terms. Regularized radius and multiplier
are in physical coordinates (no chart estimate needed).

This file treats pointwise current bounds and positivity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core

set_option autoImplicit false

noncomputable section

@[expose] public section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open _root_.Filter _root_.Set MeasureTheory WJ

sb_fix_matrix

section
namespace Mor

local notation "X4" => V 4
local notation "M4" => Mat 4 4

/-- Potential convention: `u` is scalar here. -/
def mult (X q : X4) (u : ℝ) : ℝ :=
  2 * (q ⬝ᵥ X + u)

def pressure (p : ℝ) (a : M4) (q : X4) (z : ℝ) : ℝ :=
  p * z^2 - bil a q q

def current (p : ℝ) (a : M4) (X q : X4) (r u : ℝ) : X4 :=
  (r ^ (-p)) • (mult X q u • (a *ᵥ q) + pressure p a q (u/r) • X)

/-- The algebraically coercive term. Dimensionless variables
`l = dr`, `Y = X/r`, `z = u/r`. -/
def bulk (p : ℝ) (a : M4) (T l Y q : X4) (z : ℝ) : ℝ :=
  (1 + p * (l ⬝ᵥ Y)) * bil a q q -
    2 * (q ⬝ᵥ T) * (a *ᵥ q) 0 -
    p * mult Y q z * bil a l q +
    2 * p * z * (q ⬝ᵥ Y) +
    p * z^2 * (3 - (p+2) * (l ⬝ᵥ Y))

section Identity

open ContinuousLinearMap

local notation "D" => fderiv ℝ
local notation "Div" => Gate.currentDiv

variable {u : X4 → ℝ} {x : X4}

theorem hess_symm (hu : ContDiffAt ℝ 2 u x) (v w : X4) :
    D (grad u) x v ⬝ᵥ w = D (grad u) x w ⬝ᵥ v := by
  rw [← sum_smul_grad (grad u), ← sum_smul_grad (grad u), ← hess_grad hu]
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold hess
  rw [pd_comm hu]
  ring

theorem div_eq {F : X4 → X4} (h : DifferentiableAt ℝ F x) :
    Div F x = ∑ i, pd i F x i :=
  Finset.sum_congr rfl fun i _ => pd_apply h i

variable {a : X4 → M4} {X : X4 → X4} {T : X4} {r : X4 → ℝ}

theorem div_grad (ha : DifferentiableAt ℝ a x) (hu : ContDiffAt ℝ 2 u x) :
    Div (fun x => a x *ᵥ grad u x) x =
      (∑ i, (grad a x i *ᵥ grad u x) i) + wavePrincipal (a x) u x := by
  have hq := (hu.grad (k := 1) le_rfl).differentiableAt (by decide)
  rw [div_eq (ha.matrix_mulVec hq), wavePrincipal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_matrix_mulVec ha hq]
  change _ + (a x *ᵥ grad (grad u) x i) i = _
  rw [← hess_grad hu]
  rfl

theorem div_axis (hx : DifferentiableAt ℝ X x)
    (h : ∀ v, D X x v = v - (v 0) • T) (ht : T 0 = 1) :
    Div X x = 3 := by
  rw [div_eq hx, Fin.sum_univ_succ]
  simp [pd, h, ht]
private theorem diff_z (du : DifferentiableAt ℝ u x)
    (dr : DifferentiableAt ℝ r x) (pr : 0 < r x) :
    DifferentiableAt ℝ (fun y => u y / r y) x := by
  simp only [div_eq_mul_inv]
  exact du.mul (dr.inv pr.ne')

private theorem dq (du : DifferentiableAt ℝ u x)
    (dr : DifferentiableAt ℝ r x) (pr : 0 < r x) (v : X4) :
    D (fun x => u x / r x) x v =
      (grad u x ⬝ᵥ v - u x / r x * (grad r x ⬝ᵥ v)) / r x := by
  have h : (fun y => u y / r y * r y) =ᶠ[𝓝 x] u :=
    (dr.continuousAt.eventually_ne pr.ne').mono fun _ hr => div_mul_cancel₀ _ hr
  rw [grad_dot, grad_dot, eq_div_iff pr.ne']
  conv => rhs; lhs; rw [← h.fderiv_eq (𝕜 := ℝ)]
  rw [fderiv_fun_mul (diff_z du dr pr) dr, add_apply, smul_apply, smul_apply]
  simp only [smul_eq_mul]; ring

/-- Cross derivative contribution. The second derivatives cancel. -/
private theorem cross (p : ℝ)
    (ha : DifferentiableAt ℝ a x) (sym : (a x).IsSymm)
    (hx : DifferentiableAt ℝ X x) (h : ∀ v, D X x v = v - (v 0) • T)
    (dr : DifferentiableAt ℝ r x) (pr : 0 < r x)
    (hu : ContDiffAt ℝ 2 u x) :
    let q := grad u x
    let z := u x / r x
    D (fun x => mult (X x) (grad u x) (u x)) x (a x *ᵥ q) +
      D (fun x => pressure p (a x) (grad u x) (u x / r x)) x (X x) =
      4 * bil (a x) q q - 2 * (q ⬝ᵥ T) * (a x *ᵥ q) 0 -
      bil (D a x (X x)) q q +
      2 * p * z * ((q ⬝ᵥ X x - z * (grad r x ⬝ᵥ X x)) / r x) := by
  dsimp only [mult, pressure]
  have du := hu.differentiableAt (by decide)
  have dh := (hu.grad (k := 1) le_rfl).differentiableAt (by decide)
  have hm := (dh.dotProduct hx).fun_add du
  have dz := diff_z du dr pr
  rw [fderiv_const_mul hm, smul_apply, fderiv_fun_add (dh.dotProduct hx) du, add_apply,
    isBoundedBilinearMap_dotProduct.fderiv_comp_apply dh hx,
    fderiv_fun_sub ((dz.fun_pow 2).const_mul p) (ha.bil dh dh), sub_apply,
    fderiv_bil ha dh dh,
    fderiv_const_mul (dz.fun_pow 2), fderiv_fun_pow _ dz, smul_apply, smul_apply]
  rw [dq du dr pr, h, dotProduct_sub, dotProduct_smul, ← grad_dot u,
    hess_symm hu, sym.bil_comm (grad u x) (D (grad u) x (X x))]
  norm_num only [bil, smul_eq_mul, nsmul_eq_mul]
  ring

theorem identity (p : ℝ)
    (ha : DifferentiableAt ℝ a x) (sym : (a x).IsSymm)
    (hx : DifferentiableAt ℝ X x) (h : ∀ v, D X x v = v - (v 0) • T) (ht : T 0 = 1)
    (dr : DifferentiableAt ℝ r x) (pr : 0 < r x)
    (hu : ContDiffAt ℝ 2 u x) :
    Div (fun x => current p (a x) (X x) (grad u x) (r x) (u x)) x =
      let q := grad u x
      r x ^ (-p) *
        (bulk p (a x) T (grad r x) ((r x)⁻¹ • X x) q (u x / r x) -
          bil (D a x (X x)) q q +
          mult (X x) q (u x) * Div (fun x => a x *ᵥ grad u x) x) := by
  have du := hu.differentiableAt (by decide)
  have dh := (hu.grad (k := 1) le_rfl).differentiableAt (by decide)
  have dz := diff_z du dr pr
  have dm : DifferentiableAt ℝ (fun x => mult (X x) (grad u x) (u x)) x :=
    ((dh.dotProduct hx).add du).const_mul _
  have dp : DifferentiableAt ℝ
      (fun x => pressure p (a x) (grad u x) (u x / r x)) x :=
    ((dz.pow 2).const_mul p).sub (ha.bil dh dh)
  have d1 := dm.fun_smul (ha.matrix_mulVec dh)
  have d2 := dp.fun_smul hx
  have df := dr.hasFDerivAt.rpow_const (p := -p) (Or.inl pr.ne')
  unfold current
  rw [Gate.currentDiv_smul df.differentiableAt (d1.fun_add d2), df.fderiv, smul_apply,
    ← grad_dot r, dotProduct_add, dotProduct_smul, dotProduct_smul,
    Gate.currentDiv_add d1 d2, Gate.currentDiv_smul dm (ha.matrix_mulVec dh),
    Gate.currentDiv_smul dp hx, div_axis hx h ht]
  conv_lhs =>
    rhs; rhs
    rw [add_add_add_comm]
  rw [cross p ha sym hx h dr pr hu, Real.rpow_sub_one pr.ne']
  simp only [bulk, pressure, mult, dotProduct_smul, bil, smul_eq_mul]
  ring

end Identity

section Frozen

def dt : X4 := Pi.single 0 1

def vel (m : M4) : X4 := -(m *ᵥ dt)

def density (p : ℝ) (m : M4) (q : X4) (z : ℝ) : ℝ :=
  bil m q q + 2 * (bil m dt q)^2 + p * z^2

variable {m : M4} {Y q : X4} {z p : ℝ}

theorem bil_dt (hm : GoodA m) : bil m dt dt = -1 :=
  (bil_single ..).trans hm.2

theorem shear_nonneg (hm : GoodA m) (q : X4) :
    0 ≤ bil m q q + (bil m dt q)^2 := by
  have h := hm.1.cauchy (v := dt) (by rw [bil_dt hm]; norm_num) q
  rw [bil_dt hm] at h
  linarith

theorem inv_space_pos (hm : GoodA m) (hy : Y 0 = 0) (hn : Y ≠ 0) :
    0 < bil m⁻¹ Y Y := by
  rw [← hm.1.bil_raise]
  apply hm.1.perp_pos (v := dt) (by rw [bil_dt hm]; norm_num)
  · rw [hm.1.bil_raise_right]
    simp [dt, hy]
  · intro h
    have := mulVec_inv_mulVec₀ hm.1.det_ne Y
    rw [h, Matrix.mulVec_zero] at this
    exact hn this.symm

theorem inv_space_nonneg (hm : GoodA m) (hy : Y 0 = 0) : 0 ≤ bil m⁻¹ Y Y := by
  rcases eq_or_ne Y 0 with rfl|h
  · rw [bil_zero_left]
  · exact (inv_space_pos hm hy h).le

theorem density_pos (hm : GoodA m) (hp : 0 < p) (hne : q ≠ 0 ∨ z ≠ 0) :
    0 < density p m q z := by
  rw [density, two_mul, ← add_assoc]
  rcases hne with h|h
  · refine add_pos_of_pos_of_nonneg ?_ (by positivity)
    rcases eq_or_ne (bil m dt q) 0 with e|e
    · rw [e, zero_pow (by decide), add_zero, add_zero]
      exact hm.1.perp_pos (by rw [bil_dt hm]; norm_num) e h
    · exact add_pos_of_nonneg_of_pos (shear_nonneg hm q) (sq_pos_of_ne_zero e)
  · exact add_pos_of_nonneg_of_pos (add_nonneg (shear_nonneg hm q) (sq_nonneg _))
      (mul_pos hp (sq_pos_of_ne_zero h))

theorem frozen (hm : GoodA m) (hp : 0 ≤ p) (hy : Y 0 = 0)
    (hθ : bil m⁻¹ Y Y ≤ 1) :
    (1 - p) * density p m q z ≤ bulk p m (vel m) (m⁻¹ *ᵥ Y) Y q z := by
  have e : bil m dt (m⁻¹ *ᵥ Y) = 0 := by
    rw [hm.1.bil_raise_right]; simp [dt, hy]
  have h := shear_nonneg hm (q - (q ⬝ᵥ Y) • (m⁻¹ *ᵥ Y))
  rw [bil_sub_self hm.1.isSymm, bil_smul_right, bil_smul_smul, hm.1.bil_raise,
    hm.1.bil_raise_right, dotProduct_comm Y q,
    bil_sub_right, bil_smul_right, e, mul_zero, sub_zero] at h
  have v : q ⬝ᵥ vel m = -bil m dt q := by
    rw [hm.1.isSymm.bil_comm, vel, dotProduct_neg]; rfl
  have y : (m⁻¹ *ᵥ Y) ⬝ᵥ Y = bil m⁻¹ Y Y := dotProduct_comm _ _
  rw [density, bulk, y, v, ← show bil m dt q = _ from bil_single_left ..,
    hm.1.bil_raise_left, dotProduct_comm Y q, mult]
  exact arithmetic _ _ _ _ (inv_space_nonneg hm hy) (sub_nonneg.mpr hθ) h
where
  arithmetic (b t Y θ : ℝ) (nn : 0 ≤ θ) (le : 0 ≤ 1 - θ)
      (h : 0 ≤ b - 2*(Y*Y) + Y^2*θ + t^2) :
      (1-p) * (b + 2*t^2 + p*z^2) ≤
        (1+p*θ)*b - 2*(-t)*t - p*(2*(Y+z))*Y +
          2*p*z*Y + p*z^2*(3 - (p+2)*θ) := by
    rw [← sub_nonneg]
    apply le_of_le_of_eq (add_nonneg (mul_nonneg (show 0 ≤ p*(1+θ) by positivity) h)
      (mul_nonneg (mul_nonneg hp le)
        (show 0 ≤ t^2 + (p+2)*z^2 + θ*Y^2 by positivity)))
    ring

end Frozen

/-- The motion around which to measure concentration and the metric on it. -/
structure Frame where
  z : ℝ → V 3
  m : ℝ → M4

namespace Frame

def line (f : Frame) (t : ℝ) : X4 := tx t (f.z t)

def mat (f : Frame) (x : X4) : M4 := f.m (x 0)

def g (f : Frame) (x : X4) : M4 := (f.mat x)⁻¹

def X (f : Frame) (x : X4) : X4 := x - f.line (x 0)

def speed (f : Frame) (x : X4) : X4 := deriv f.line (x 0)

def drift (f : Frame) (x : X4) : X4 := f.speed x - vel (f.mat x)

structure Good (f : Frame) (t : ℝ) : Prop where
  metric : GoodA (f.m t)
  cd_m : ContDiffAt ℝ 1 f.m t
  cd : ContDiffAt ℝ 1 f.line t
  inv : ContDiffAt ℝ 1 (fun t => (f.m t)⁻¹) t

def radius (f : Frame) (k : ℝ) (x : X4) : ℝ :=
  √(bil (f.g x) (f.X x) (f.X x) + k^2)

variable {f : Frame} {x : X4} {k : ℝ}

theorem X_zero : f.X x 0 = 0 := by simp [X, line]

theorem Good.metric' (h : f.Good (x 0)) : GoodA (f.mat x) := h.metric

theorem Good.X_cd (h : f.Good (x 0)) : ContDiffAt ℝ 1 f.X x :=
  contDiffAt_id.sub (h.cd.comp x (contDiff_apply ℝ ℝ 0).contDiffAt)

theorem Good.deriv (h : f.Good (x 0)) : HasDerivAt f.line (f.speed x) (x 0) :=
  (h.cd.differentiableAt (by decide)).hasDerivAt

theorem Good.dX (h : f.Good (x 0)) (v : X4) :
    (fderiv ℝ f.X x) v = v - v 0 • f.speed x := by
  have hx := (hasFDerivAt_id (𝕜 := ℝ) x).sub
    (h.deriv.hasFDerivAt.comp (f := fun x : X4 => x 0) x (hasFDerivAt_apply 0 x))
  exact DFunLike.congr_fun hx.fderiv v

theorem Good.speed_zero (h : f.Good (x 0)) : f.speed x 0 = 1 := by
  have e := hasDerivAt_pi.mp h.deriv 0
  simp only [line, tx_zero] at e
  exact e.unique (hasDerivAt_id' _)

theorem Good.g_cd (h : f.Good (x 0)) : ContDiffAt ℝ 1 f.g x :=
  h.inv.comp (f := fun x : X4 => x 0) (g := fun t => (f.m t)⁻¹) x (contDiff_apply ℝ ℝ 0).contDiffAt

theorem Good.pos (h : f.Good (x 0)) (hp : 0 < k) :
    0 < bil (f.g x) (f.X x) (f.X x) + k^2 :=
  add_pos_of_nonneg_of_pos (inv_space_nonneg h.metric' X_zero) (by positivity)

theorem Good.rpos (h : f.Good (x 0)) (hp : 0 < k) : 0 < f.radius k x :=
  Real.sqrt_pos.mpr (h.pos hp)

theorem Good.rsq (h : f.Good (x 0)) (hp : 0 < k) :
    (f.radius k x)^2 = bil (f.g x) (f.X x) (f.X x) + k^2 :=
  Real.sq_sqrt (h.pos hp).le

theorem Good.r_cd (h : f.Good (x 0)) (hp : 0 < k) :
    ContDiffAt ℝ 1 (f.radius k) x :=
  ((h.g_cd.bil h.X_cd h.X_cd).add contDiffAt_const).sqrt (h.pos hp).ne'

def Y (f : Frame) (k : ℝ) (x : X4) : X4 :=
  (f.radius k x)⁻¹ • f.X x

def dual (f : Frame) (k : ℝ) (x : X4) : X4 :=
  f.g x *ᵥ f.Y k x

theorem Good.Y_safe (h : f.Good (x 0)) (hp : 0 < k) :
    (f.Y k x) 0 = 0 ∧ bil (f.g x) (f.Y k x) (f.Y k x) ≤ 1 := by
  constructor
  · simp [Y, X_zero]
  · rw [Y, bil_smul_smul, inv_pow, inv_mul_le_iff₀ (pow_pos (h.rpos hp) _), mul_one,
      h.rsq hp]
    exact le_add_of_nonneg_right (sq_nonneg k)

theorem Good.dr (h : f.Good (x 0)) (hp : 0 < k) (i : Fin 4) :
    (SmoothBranching.grad (f.radius k) x - f.dual k x) i =
      bil (pd i f.g x) (f.X x) (f.X x) / (2 * f.radius k x) -
        (Pi.single i 1 : X4) 0 * bil (f.g x) (f.drift x) (f.X x) / f.radius k x := by
  have ortho : bil (f.g x) (vel (f.mat x)) (f.X x) = 0 := by
    rw [vel, g, bil_neg_left, bil_lower_left h.metric'.1.isSymm h.metric'.1.det_ne]
    simp [dt, X_zero]
  have sym : (f.g x).IsSymm := h.metric'.1.isSymm.inv
  have dg := h.g_cd.differentiableAt (by decide)
  have dx := h.X_cd.differentiableAt (by decide)
  have d := (dg.bil dx dx).hasFDerivAt
  have e := ((d.add_const (k^2)).sqrt (h.pos hp).ne').fderiv

  change fderiv ℝ (f.radius k) x = _ at e
  rw [Pi.sub_apply, SmoothBranching.grad, pd, e, smul_apply, fderiv_bil dg dx dx,
    sym.bil_comm (f.X x) (fderiv ℝ f.X x _), h.dX,
    bil_sub_left, bil_smul_left, drift, bil_sub_left, ortho, bil_single_left, smul_eq_mul,
    dual, Y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  unfold radius pd
  ring

def field (f : Frame) (p k : ℝ) (a : X4 → M4) (u : X4 → ℝ) (x : X4) : X4 :=
  current p (a x) (f.X x) (SmoothBranching.grad u x) (f.radius k x) (u x)

variable {a : X4 → M4} {u : X4 → ℝ} {p : ℝ}

theorem Good.field_cd (h : f.Good (x 0)) (hp : 0 < k)
    (ha : ContDiffAt ℝ 1 a x) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (f.field p k a u) x := by
  have du := hu.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
  have dq := hu.grad (k := 1) le_rfl
  have r := h.r_cd hp
  have z := du.div r (h.rpos hp).ne'
  have m := (contDiffAt_const (c := (2 : ℝ))).mul ((dq.dotProduct h.X_cd).add du)
  have n := ((contDiffAt_const (c := p)).mul (z.pow 2)).sub (ha.bil dq dq)
  exact (r.rpow contDiffAt_const (h.rpos hp).ne').smul
    ((m.smul (ha.matrix_mulVec dq)).add (n.smul h.X_cd))

theorem field_zero (hz : j1 u x = 0) : f.field p k a u x = 0 := by
  have e : u x = 0 := congrArg Prod.fst hz
  have d : grad u x = 0 := congrArg Prod.snd hz
  simp [field, current, pressure, mult, e, d, bil_zero_left]

end Frame

end Mor
end

open scoped FilterAll Ultra.Grow

open Ultra

/-! ## Absolute compactness utilities -/

section Compact
open Ultra.Extensions

variable {E : Type*} [NormedAddCommGroup E]

theorem limited_of_near {x : Hy E} {a} (hx : Near (𝓝 a) x) : ‖x‖ ≲ 1 := by
  obtain ⟨C, h⟩ := hx.bounded
  ugrow [h]

theorem exists_shadow [ProperSpace E] {x : Hy E} (hx : ‖x‖ ≲ 1) :
    ∃ a, Near (𝓝 a) x := by
  obtain ⟨C, h⟩ := hx
  apply exists_near_of_norm_le (C := C)
  simpa using h.2

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sharp comparison with homogeneous expression via compactness of unit sphere.
Allows closed constraints by passing the relevant positivity conclusion. -/
theorem quadratic (q : Hy (E → ℝ)) (x : Hy E)
    (pos : ∀ y : Hy E, Ev (y = ‖x‖⁻¹ • x) → Ev (‖y‖ = 1) →
      ∀ a, Near (𝓝 a) y → a ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ Near (𝓝 c) (q y))
    (hom : Ev (∀ r : ℝ, q (r • x) = r^2 * q x)) :
    q x ≐ ‖x‖^2 := by
  by_cases hn : Ev (x ≠ 0)
  · let y : Hy E := ‖x‖⁻¹ • x
    have hy : Ev (‖y‖ = 1) := by
      filter_upwards [hn] with i hi
      simp [y, norm_smul, hi]
    obtain ⟨a, ha, hya⟩ := (isCompact_sphere (0 : E) 1).exists_near
      (x := y) (hy.mono fun _ => by simpa [Metric.mem_sphere])
    have na : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨c, hc, he⟩ := pos y (.of_forall rfl) hy a hya na
    have lo : Ev (|c| / 2 < |q y|) :=
      he.tendsto.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hc)))
    have hi := limited_of_near he
    simp only [Real.norm_eq_abs] at hi
    have eq : Ev (q y = (‖x‖⁻¹)^2 * q x) := hom.mono fun h => h _
    ugrow [lo, hi, hc, eq]
  · have e : Ev (‖x‖ = 0 ∧ q x = 0) := by
      rw [ev_not, not_not] at hn
      filter_upwards [hn, hom] with i hi he
      simpa [hi] using he 0
    ugrow [e]

end Compact

namespace Mor

local notation "X4" => V 4
local notation "M4" => Mat 4 4

def d (s : Scale) : Hy ℝ := (Real.log s.K)⁻¹

def exponent (s : Scale) : Hy ℝ := 1 - d s

theorem d_pos (s : Scale) : Ev (0 < d s) :=
  s.log_pos.mono fun h => inv_pos.mpr h

theorem d_sub (s : Scale) : d s ≐[s.sub] 1 := by
  unfold d
  ugrow [s.log_slim, s.slim_le]

theorem d_near (s : Scale) : Near (𝓝 0) (d s) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop.2 fun b =>
    (s.huge.log.const_lt b).mono fun h => h.le)

theorem exponent_near (s : Scale) : Near (𝓝 1) (exponent s) := by
  have t := (tendsto_const_nhds (x := (1 : ℝ))).sub (d_near s).tendsto
  rw [sub_zero] at t
  exact t

theorem radialWeight {s : Scale} {r : Hy ℝ}
    (hlo : Ev (s.K⁻¹ ≤ r)) (hi : r ≲ 1) :
    r ^ (-(exponent s)) ≐ r⁻¹ := by
  have e : Ev ((s.K⁻¹) ^ (d s) = Real.exp (-1)) := by
    filter_upwards [s.K_pos, s.log_pos] with i h hp
    rw [Real.rpow_def_of_pos (inv_pos.mpr h), Real.log_inv, d, neg_mul,
      mul_inv_cancel₀ hp.ne']
  have hr : Ev (0 < r) := by ugrow [hlo, s.K_pos]
  have hd : Ev (d s < 1) := (d_near s).tendsto.eventually (gt_mem_nhds zero_lt_one)
  have b : Ev (Real.exp (-1) ≤ r ^ d s ∧ r ^ d s ≤ 1 + r) := by
    filter_upwards [hd, d_pos s, hr, hlo, e, s.K_pos] with i hd dp hr hlo he hk
    constructor
    · rw [← he]; gcongr
    · rcases le_total r 1 with h|h
      · exact (Real.rpow_le_one hr.le h dp.le).trans (le_add_of_nonneg_right hr.le)
      · exact (Real.rpow_le_self_of_one_le h hd.le).trans (le_add_of_nonneg_left zero_le_one)
  unfold exponent
  ugrow [hr, b, hi, Real.exp_pos (-1)]

theorem density_est {m : Hy M4} {m₀ : M4} (hm : GoodA m₀) (hn : Near (𝓝 m₀) m)
    (s : Scale) (w : Hy (X4 × ℝ)) :
    density (exponent s) m w.1 w.2 ≐ ‖w‖^2 := by
  refine quadratic (fun y : X4 × ℝ => density (exponent s) m y.1 y.2) w ?_ ?_
  · intro y _ _ a ha na
    have p := (continuous_fst.tendsto a).comp ha.tendsto
    refine ⟨density 1 m₀ a.1 a.2, (density_pos hm zero_lt_one ?_).ne', ?_⟩
    · by_contra! h; exact na (Prod.ext h.1 h.2)
    · exact ((hn.tendsto.bil p p).add (tendsto_const_nhds.mul
        ((hn.tendsto.bil tendsto_const_nhds p).pow 2))).add
        ((exponent_near s).tendsto.mul (((continuous_snd.tendsto a).comp ha.tendsto).pow 2))
  · exact .of_forall fun r => by
      simp only [density, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, bil_smul_left,
        bil_smul_right]
      ring

namespace Frame

abbrev R (f : Hy Frame) (s : Scale) (x : Hy X4) : Hy ℝ := f.radius s.K⁻¹ x

structure NearGood (f : Hy Frame) (x : Hy X4) : Prop where
  ev : Ev (f.Good (x 0))
  near_mat : ∃ m₀, GoodA m₀ ∧ Near (𝓝 m₀) (f.mat x)
  displacement : ‖f.X x‖ ≲ 1
  regular : ∀ i, ‖pd i f.g x‖ ≲ 1
  motion : ‖f.speed x‖ ≲ 1

variable {f : Hy Frame} {x : Hy X4}

theorem NearGood.near_inv (h : NearGood f x) :
    ∃ m₀, GoodA m₀ ∧ Near (𝓝 m₀⁻¹) (f.g x) := by
  obtain ⟨m,g,n⟩ := h.near_mat
  exact ⟨m,g,n.tendsto.matrix_inv g.1.det_ne⟩

theorem NearGood.r_metric (h : NearGood f x) :
    bil (f.g x) (f.X x) (f.X x) ≐ ‖f.X x‖^2 := by
  apply quadratic (fun y => bil (f.g x) y y)
  · obtain ⟨m,g,n⟩ := h.near_inv
    intro y ey _ a ha na
    have e : a 0 = 0 :=
      tendsto_nhds_unique ((tendsto_pi_nhds.mp ha.tendsto) 0)
        (tendsto_const_nhds.congr' (ey.mono fun e => by simp [e, X_zero]))
    exact ⟨_, (inv_space_pos g e na).ne', n.tendsto.bil ha.tendsto ha.tendsto⟩
  · exact .of_forall fun _ => bil_smul_smul ..

theorem NearGood.k_le (h : NearGood f x) (s : Scale) : Ev (s.K⁻¹ ≤ R f s x) := by
  filter_upwards [h.ev, s.K_pos] with i g hk
  have hp := inv_pos.mpr hk
  unfold R
  rw [← sq_le_sq₀ hp.le (g.rpos hp).le, g.rsq hp]
  exact le_add_of_nonneg_left (inv_space_nonneg g.metric' X_zero)

theorem NearGood.r_pos (h : NearGood f x) (s : Scale) : Ev (0 < R f s x) := by
  ugrow [h.k_le s, s.K_pos]

theorem NearGood.r_eq (h : NearGood f x) (s : Scale) :
    R f s x ≐ ‖f.X x‖ + s.K⁻¹ := by
  have e : Ev (0 ≤ bil (f.g x) (f.X x) (f.X x)) :=
    h.ev.mono fun g => inv_space_nonneg g.metric' X_zero
  unfold R radius
  ugrow [e, h.r_metric, s.K_pos]

theorem NearGood.X_est (h : NearGood f x) (s : Scale) : ‖f.X x‖ ≲ R f s x := by
  ugrow [h.r_eq s, s.K_pos]

theorem NearGood.r_limited (h : NearGood f x) (s : Scale) : R f s x ≲ 1 := by
  ugrow [h.displacement, s.huge.one_lt, h.r_eq s]

theorem NearGood.weight (h : NearGood f x) (s : Scale) :
    R f s x ^ (-(exponent s)) ≐ (R f s x)⁻¹ :=
  radialWeight (h.k_le s) (h.r_limited s)

end Frame
end Mor

theorem sum_est {I : Type*} {E : Type*} [SeminormedAddCommGroup E]
    {f : Hy (I → E)} {r : Hy ℝ} {S : Finset I}
    (h : ∀ i ∈ S, ‖f i‖ ≲ r) : ‖∑ i ∈ S, f i‖ ≲ r := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; ugrow []
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    vgrow [h i (by simp), ih (fun j hj => h _ (by simp [hj]))]

theorem pi_est {I : Type*} [Fintype I] {E : Type*} [SeminormedAddCommGroup E]
    {f : Hy (I → E)} {r : Hy ℝ}
    (h : ∀ i : I, ‖f i‖ ≲ r) : ‖f‖ ≲ r := by
  have a : Ev (‖f‖ ≤ ∑ i, ‖f i‖) :=
    .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr
      fun i => Finset.single_le_sum (f := fun i => ‖f i‖) (by intros; positivity)
        (Finset.mem_univ i))
  have b : ‖∑ i, ‖f i‖‖ ≲ r :=
    sum_est (f := fun i => ‖f i‖) (fun i _ => by simpa using h i)
  simp only [Real.norm_eq_abs] at b
  ugrow [a,b]

local notation "X4" => V 4
local notation "M4" => Mat 4 4

theorem mv_est {I J E : Type*} [Fintype I] [Fintype J] [NormedRing E]
    (a : Hy (Matrix I J E)) (q : Hy (J → E)) :
    ‖a *ᵥ q‖ ≲ ‖a‖ * ‖q‖ := by
  apply pi_est
  intro i
  apply sum_est (f := fun j => a i j * q j)
  intro j _
  have e : Ev (‖a i j * q j‖ ≤ ‖a‖ * ‖q‖) :=
    .of_forall ((norm_mul_le ..).trans (mul_le_mul
      ((norm_le_pi_norm (a i) j).trans (norm_le_pi_norm a i)) (norm_le_pi_norm q j)
      (norm_nonneg _) (norm_nonneg _)))
  ugrow [e]

theorem dot_est (q y : Hy X4) : q ⬝ᵥ y ≲ ‖q‖ * ‖y‖ := by
  have h : ‖dotProductB q y‖ ≲ ‖q‖ * ‖y‖ := by vgrow []
  change ‖q ⬝ᵥ y‖ ≲ _ at h
  simp only [Real.norm_eq_abs] at h
  ugrow [h]

theorem bil_est (a : Hy M4) (q y : Hy X4) :
    bil a q y ≲ ‖a‖ * ‖q‖ * ‖y‖ := by
  unfold bil
  ugrow [mv_est a y, dot_est q (a *ᵥ y)]

namespace Mor
namespace Frame

variable {f : Hy Frame} {x : Hy X4}

theorem NearGood.grad_radius (h : NearGood f x) (s : Scale) :
    ‖grad (f.radius s.K⁻¹) x - f.dual s.K⁻¹ x‖ ≲ R f s x + ‖f.drift x‖ := by
  refine pi_est fun i => ?_
  simp only [Real.norm_eq_abs]
  have e : Ev ((grad (f.radius s.K⁻¹) x - f.dual s.K⁻¹ x) i =
      bil (pd i f.g x) (f.X x) (f.X x) / (2 * R f s x) -
        (Pi.single i 1 : X4) 0 * bil (f.g x) (f.drift x) (f.X x) / R f s x) :=
    filter_all _ => (¡h.ev).dr (inv_pos.mpr ¡s.K_pos) i
  obtain ⟨_,_,g⟩ := h.near_inv
  ugrow [e, bil_est (pd i f.g x) (f.X x) (f.X x),
    bil_est (f.g x) (f.drift x) (f.X x), limited_of_near g,
    h.regular i, h.X_est s, h.r_pos s]

theorem NearGood.Y_limited (h : NearGood f x) (s : Scale) :
    ‖f.Y s.K⁻¹ x‖ ≲ 1 := by
  change ‖(R f s x)⁻¹ • f.X x‖ ≲ _
  vgrow [h.X_est s]

theorem NearGood.dual_limited (h : NearGood f x) (s : Scale) :
    ‖f.dual s.K⁻¹ x‖ ≲ 1 := by
  obtain ⟨_,_,z⟩ := h.near_inv
  unfold dual
  ugrow [mv_est (f.g x) (f.Y s.K⁻¹ x), h.Y_limited s, limited_of_near z]

end Frame

/-! ## Algebra of the error bounds -/

theorem mult_est {B : Hy ℝ}
    {y q : Hy X4} {z : Hy ℝ}
    (hy : ‖y‖ ≲ 1) (hq : ‖q‖ ≲ B) (hz : z ≲ B) :
    mult y q z ≲ B := by
  unfold mult
  ugrow [dot_est q y, hy, hq, hz]

theorem bulk_a {p : Hy ℝ} (hp : p ≲ 1)
    (a m : Hy M4) {T l y : Hy X4}
    (ht : ‖T‖ ≲ 1) (hl : ‖l‖ ≲ 1) (hy : ‖y‖ ≲ 1)
    {q : Hy X4} {z B : Hy ℝ}
    (hq : ‖q‖ ≲ B) (hz : z ≲ B) :
    bulk p a T l y q z - bulk p m T l y q z ≲ ‖a-m‖ * B^2 := by
  have mv : ((a-m) *ᵥ q) 0 ≲ ‖a-m‖ * ‖q‖ := by
    have t : Ev (|((a-m) *ᵥ q) 0| ≤ ‖(a-m) *ᵥ q‖) := .of_forall (norm_le_pi_norm ((a-m) *ᵥ q) 0)
    ugrow [t, mv_est (a-m) q]
  have v : q ⬝ᵥ T ≲ B := by ugrow [dot_est q T, hq,ht]
  have e : 1 + p * (l ⬝ᵥ y) ≲ 1 := by ugrow [hp, dot_est l y,hl,hy]
  have w : p * mult y q z * bil (a-m) l q ≲ ‖a-m‖ * B^2 := by
    ugrow [mult_est hy hq hz, bil_est (a-m) l q, hp,hl,hq]
  simp only [alg]
  ugrow [e,v,bil_est (a-m) q q, mv,hq,w]
where
  alg p a m T l y q z : bulk p a T l y q z - bulk p m T l y q z =
      (1+p*(l ⬝ᵥ y)) * bil (a-m) q q - 2*(q ⬝ᵥ T)*((a-m) *ᵥ q) 0 -
        p * mult y q z * bil (a-m) l q := by
    rw [bulk, bulk, sub_bil, sub_bil, Matrix.sub_mulVec, Pi.sub_apply]
    ring

theorem bulk_l {p : Hy ℝ} (hp : p ≲ 1)
    {a : Hy M4} (ha : ‖a‖ ≲ 1) (T l m : Hy X4)
    {y : Hy X4} (hy : ‖y‖ ≲ 1)
    {q : Hy X4} {z B : Hy ℝ}
    (hq : ‖q‖ ≲ B) (hz : z ≲ B) :
    bulk p a T l y q z - bulk p a T m y q z ≲ ‖l-m‖ * B^2 := by
  have k : bil a q q - (p+2)*z^2 ≲ B^2 := by ugrow [hp,ha,bil_est a q q,hq,hz]
  simp only [alg]
  ugrow [mult_est hy hq hz, bil_est a (l-m) q, dot_est (l-m) y, hy,hq,ha,hp,k]
where
  alg p a T l m y q z : bulk p a T l y q z - bulk p a T m y q z =
      p * (((l-m) ⬝ᵥ y) * (bil a q q - (p+2)*z^2) - mult y q z * bil a (l-m) q) := by
    rw [bulk,bulk,sub_dotProduct,bil_sub_left]
    ring

theorem bulk_T (p : Hy ℝ)
    {a : Hy M4} (ha : ‖a‖ ≲ 1) (T V l y : Hy X4)
    {q : Hy X4} {B : Hy ℝ} (hq : ‖q‖ ≲ B) (z : Hy ℝ) :
    bulk p a T l y q z - bulk p a V l y q z ≲ ‖T-V‖ * B^2 := by
  have t : Ev (|(a *ᵥ q) 0| ≤ ‖a *ᵥ q‖) := .of_forall (norm_le_pi_norm (a *ᵥ q) 0)
  simp only [alg]
  ugrow [dot_est q (T-V), mv_est a q, t, ha, hq]
where
  alg p a T V l y q z : bulk p a T l y q z - bulk p a V l y q z =
      -2 * (q ⬝ᵥ (T-V)) * (a *ᵥ q) 0 := by
    rw [bulk, bulk, dotProduct_sub]; ring

namespace Frame

variable {f : Hy Frame} {x : Hy X4} {s : Scale} {a : Hy (X4 → M4)}

theorem NearGood.field_le (h : NearGood f x) {u : Hy (X4 → ℝ)} {B : Hy ℝ}
    (ha : ‖a x‖ ≲ 1) (hq : ‖grad u x‖ ≲ B) (hu : u x ≲ R f s x * B) :
    ‖f.field (exponent s) s.K⁻¹ a u x‖ ≲ B^2 := by
  have hp := limited_of_near (exponent_near s)
  simp only [Real.norm_eq_abs] at hp
  have hm : mult (f.X x) (grad u x) (u x) ≲ R f s x * B := by
    unfold mult; ugrow [dot_est (grad u x) (f.X x), hq, hu, h.X_est s]
  have hn : pressure (exponent s) (a x) (grad u x) (u x / R f s x) ≲ B^2 := by
    unfold pressure; ugrow [bil_est (a x) (grad u x) (grad u x), hq, ha, hp, hu]
  unfold field current
  vgrow [hm, hn, mv_est (a x) (grad u x), hq, ha, h.X_est s, h.weight s]

abbrev B0 (f : Hy Frame) (s : Scale) (x : Hy X4)
    (q : Hy X4) (z : Hy ℝ) : Hy ℝ :=
  bulk (exponent s) (f.mat x) (vel (f.mat x)) (f.dual s.K⁻¹ x) (f.Y s.K⁻¹ x) q z

abbrev B1 (f : Hy Frame) (s : Scale) (x : Hy X4) (a : Hy M4)
    (q : Hy X4) (z : Hy ℝ) : Hy ℝ :=
  bulk (exponent s) a (f.speed x) (grad (f.radius s.K⁻¹) x) (f.Y s.K⁻¹ x) q z

theorem NearGood.coercive (h : NearGood f x) (s : Scale) (q : Hy X4) (z : Hy ℝ) :
    Ev (0 ≤ B0 f s x q z) ∧ d s * ‖(q,z)‖^2 ≲ B0 f s x q z := by
  have hp : Ev (0 < exponent s) := (exponent_near s).tendsto.eventually (lt_mem_nhds zero_lt_one)
  have e : Ev (0 ≤ d s * density (exponent s) (f.mat x) q z ∧
      d s * density (exponent s) (f.mat x) q z ≤ B0 f s x q z) := by
    filter_upwards [hp, h.ev, s.K_pos, d_pos s] with i hp g hk hd
    constructor
    · apply mul_nonneg hd.le
      by_cases hn : q ≠ 0 ∨ z ≠ 0
      · exact (density_pos g.metric' hp hn).le
      · push Not at hn
        simp [density, hn, bil_zero_right]
    · have hs := g.Y_safe (inv_pos.mpr hk)
      simpa +unfoldPartialApp only [B0, dual, Frame.g, exponent, sub_sub_cancel] using frozen (q := q) (z := z) g.metric' hp.le hs.1 hs.2
  obtain ⟨m,hm,hn⟩ := h.near_mat
  ugrow [e, density_est hm hn s (q,z)]

theorem NearGood.discrepancy (h : NearGood f x) (s : Scale) (a : Hy M4)
    {q : Hy X4} {z B : Hy ℝ} (hq : ‖q‖ ≲ B) (hz : z ≲ B) :
    B1 f s x a q z - B0 f s x q z ≲ (‖a - f.mat x‖ + R f s x + ‖f.drift x‖) * B^2 := by
  have hp : exponent s ≲ 1 := by
    have b := limited_of_near (exponent_near s); simp only [Real.norm_eq_abs] at b
    ugrow [b]
  obtain ⟨m, hm, hn⟩ := h.near_mat
  have ma := limited_of_near hn
  have tv : ‖vel (f.mat x)‖ ≲ 1 := by
    unfold vel; vgrow [ma, mv_est (f.mat x) dt]
  have gv : ‖grad (f.radius s.K⁻¹) x‖ ≲ 1 := by
    have d : ‖f.drift x‖ ≲ 1 := by unfold drift; vgrow [h.motion,tv]
    vgrow! [h.dual_limited s, h.grad_radius s, h.r_limited s,d]
  have A := bulk_a hp a (f.mat x) h.motion gv (h.Y_limited s) hq hz
  have C := bulk_l hp ma (vel (f.mat x)) (grad (f.radius s.K⁻¹) x)
    (f.dual s.K⁻¹ x) (h.Y_limited s) hq hz
  let mid : Hy ℝ := bulk (exponent s) (f.mat x) (vel (f.mat x))
    (grad (f.radius s.K⁻¹) x) (f.Y s.K⁻¹ x) q z
  have D : B1 f s x (f.mat x) q z - mid ≲ ‖f.drift x‖ * B^2 :=
    bulk_T _ ma _ _ _ _ hq z
  ugrow [A,C,D,h.grad_radius s,h.r_pos s,
    split (B1 f s x a q z) (B1 f s x (f.mat x) q z) mid (B0 f s x q z)]
where
  split (x y m z : Hy ℝ) : Ev (x-z = x-y+(y-m)+(m-z)) := .of_forall (by intro; ring)

theorem fder_est (a : Hy (X4 → M4)) (x : Hy X4) :
    ‖fderiv ℝ a x‖ ≲ ‖grad a x‖ := by
  have e : Ev (‖fderiv ℝ a x‖ ≤ Fintype.card (Fin 4) * ‖grad a x‖) := by
    refine .of_forall ((norm_fderiv_le_sum_pd ..).trans ?_)
    simpa using! Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_le_pi_norm (grad a x) i
  ugrow [e]

theorem da_trace (da : Hy (Fin 4 → M4)) (q : Hy X4) :
    (∑ i, (da i *ᵥ q) i) ≲ ‖da‖ * ‖q‖ := by
  suffices b : ‖∑ i, (da i *ᵥ q) i‖ ≲ ‖da‖ * ‖q‖ by
    simp only [Real.norm_eq_abs] at b; ugrow [b]
  refine sum_est (f := fun i => (da i *ᵥ q) i) fun i _ => ?_
  have h : Ev (‖(da i *ᵥ q) i‖ ≤ ‖da i *ᵥ q‖) := .of_forall (norm_le_pi_norm _ i)
  have k : Ev (‖da i‖ ≤ ‖da‖) := .of_forall (norm_le_pi_norm da i)
  simp only [Real.norm_eq_abs] at *
  ugrow [h,k,mv_est (da i) q]

/-- Pointwise bulk modulo work. `L` is a bound scale for coefficient gradients
(and for metric error and drift over radius), `B` bound scale for the weighted jet.
`F` includes forcing as well as `L B`. -/
theorem NearGood.error (h : NearGood f x) {u : Hy (X4 → ℝ)} {B L F : Hy ℝ}
    (ha : Ev (DifferentiableAt ℝ a x)) (hu : Ev (ContDiffAt ℝ 2 u x))
    (sym : Ev ((a x).IsSymm))
    (one : 1 ≲ L)
    (lip : ‖grad a x‖ ≲ L) (err : ‖a x - f.mat x‖ ≲ R f s x * L)
    (dr : ‖f.drift x‖ ≲ R f s x * L)
    (hq : ‖grad u x‖ ≲ B) (hz : u x / R f s x ≲ B)
    (wave : wavePrincipal (a x) u x ≲ F) (work : L * B ≲ F) :
    Gate.currentDiv (f.field (exponent s) s.K⁻¹ a u) x -
      R f s x ^ (-(exponent s)) * B0 f s x (grad u x) (u x / R f s x)
      ≲ B * F := by
  have div : Gate.currentDiv (fun x => a x *ᵥ grad u x) x ≲ F := by
    have e : Ev (Gate.currentDiv (fun x => a x *ᵥ grad u x) x =
        (∑ i, (grad a x i *ᵥ grad u x) i) + wavePrincipal (a x) u x) :=
      filter_all _ => div_grad ¡ha ¡hu
    ugrow [e, da_trace (grad a x) (grad u x), lip,hq,work,wave]
  have bil' : bil (fderiv ℝ a x (f.X x)) (grad u x) (grad u x) ≲
      R f s x * B * F := by
    vgrow [bil_est (fderiv ℝ a x (f.X x)) (grad u x) (grad u x),
      fder_est a x, h.X_est s,lip,hq,work]
  have m : mult (f.X x) (grad u x) (u x) ≲ R f s x * B := by
    unfold mult
    ugrow [dot_est (grad u x) (f.X x), h.X_est s,hq,hz,h.r_pos s]
  have disc : B1 f s x (a x) (grad u x) (u x / R f s x) -
      B0 f s x (grad u x) (u x / R f s x) ≲ R f s x * B * F := by
    ugrow [h.discrepancy s (a x) hq hz, one, err, dr, work]
  have e : Ev (Gate.currentDiv (f.field (exponent s) s.K⁻¹ a u) x -
        R f s x ^ (-(exponent s)) * B0 f s x (grad u x) (u x / R f s x) =
      R f s x ^ (-(exponent s)) *
      (B1 f s x (a x) (grad u x) (u x / R f s x) -
        B0 f s x (grad u x) (u x / R f s x) -
        bil (fderiv ℝ a x (f.X x)) (grad u x) (grad u x) +
        mult (f.X x) (grad u x) (u x) *
          Gate.currentDiv (fun x => a x *ᵥ grad u x) x)) := by
    filter_upwards [ha,hu,h.ev,sym,s.K_pos] with i ha hu g sym hk
    have dx := g.X_cd.differentiableAt (by decide)
    have dr := (g.r_cd (inv_pos.mpr hk)).differentiableAt (by decide)
    apply algebra
    exact identity (exponent s) ha sym dx g.dX g.speed_zero dr (g.rpos (inv_pos.mpr hk)) hu
  ugrow [e,m,disc,bil',div,h.weight s]
where
  algebra {d w x y z t : ℝ} (e : d = w * (x-z+t)) :
      d - w*y = w*(x-y-z+t) := by rw [e]; ring

end Frame
end Mor

/-! ## Pointwise estimates for the ordinary energy -/

section

open Gate (Fiber PosFiber stress StressAPI)
open Gate (rawbulk freeTerm freebulk dStressCoeff)

theorem sum_est_real {I : Type*} {f : Hy (I → ℝ)} {r : Hy ℝ} {S : Finset I}
    (h : ∀ i ∈ S, f i ≲ r) : (∑ i ∈ S, f i) ≲ r := by
  have t := sum_est (f := f) (r := r) (S := S) fun i hi => by
    simp only [Real.norm_eq_abs]; ugrow [h i hi]
  simp only [Real.norm_eq_abs] at t
  ugrow [t]

theorem entry (a : Hy M4) (i j : Fin 4) : a i j ≲ ‖a‖ := by
  have e : Ev (|a i j| ≤ ‖a‖) :=
    .of_forall ((norm_le_pi_norm (a i) j).trans (norm_le_pi_norm a i))
  ugrow [e]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Hy M4} {c L F : Hy ℝ} {h : Hy (Jet1 E)}

theorem stress_coercive [FiniteDimensional ℝ E] [StressAPI]
    {B : Fiber E} (hB : PosFiber B)
    {m} (hm : Gate.GoodWave m) (hn : Near (𝓝 m) a) (h : Hy (Jet1 E)) :
    stress a B h 0 ≐ ‖h‖^2 := by
  refine quadratic (fun k => stress a B k 0) h ?_ ?_
  · intro y _ _ k hk nk
    refine ⟨stress m B k 0, (StressAPI.positive hm hB nk).ne', ?_⟩
    have ct : Continuous (fun z : M4 × Jet1 E => stress z.1 B z.2) :=
      Gate.continuous_stress continuous_fst continuous_const continuous_snd
    have t := (ct.tendsto (m,k)).comp (hn.tendsto.prodMk_nhds hk.tendsto)
    have t0 := tendsto_pi_nhds.mp t 0
    exact t0
  · exact .of_forall fun r => by rw [Gate.stress_smul]; rfl

theorem stressBulk (B : Fiber E) (ha : ‖a‖ ≲ 1) (hh : ‖h‖ ≲ c)
    {da : Hy (Fin 4 → M4)} (hd : ‖da‖ ≲ L) (one : 1 ≲ L)
    {f : Hy E} (hf : ‖f‖ ≲ F) (work : L * c ≲ F) :
    rawbulk a da B 0 h f ≲ c * F := by
  have bb (x y : Hy E) : B x y ≲ ‖x‖ * ‖y‖ := by
    have e : ‖B x y‖ ≲ ‖x‖ * ‖y‖ := by vgrow []
    simp only [Real.norm_eq_abs] at e; ugrow [e]
  have h0 : ‖h.1‖ ≲ c := by vgrow [hh]
  have h1 (i : Fin 4) : ‖h.2 i‖ ≲ c := by vgrow [hh]
  have t : ‖∑ i, a 0 i • h.2 i‖ ≲ c :=
    sum_est (f := fun i => a 0 i • h.2 i) fun i _ => by
      vgrow [entry a 0 i, ha, h1 i]
  suffices e : freebulk a da B 0 h ≲ c * F by
    unfold rawbulk; ugrow [e, bb (∑ i, a 0 i • h.2 i) f, t,hf]
  unfold freebulk
  apply sum_est_real
  intro k _
  have A (i j : Fin 4) : a i j ≲ 1 := by ugrow [entry a i j,ha]
  have D (i j : Fin 4) : da k i j ≲ L := by
    have l : Ev (‖da k‖ ≤ ‖da‖) := .of_forall (norm_le_pi_norm da k)
    ugrow [entry (da k) i j,hd,l]
  have p (i j : Fin 4) : dStressCoeff a (da k) k i j ≲ L := by
    unfold dStressCoeff
    ugrow [A k i,A 0 j,D k i,D 0 j,A 0 k,A i j,D 0 k,D i j]
  have s : (∑ i, ∑ j, dStressCoeff a (da k) k i j * B (h.2 i) (h.2 j)) ≲ c * F := by
    apply sum_est_real
    intro i _
    apply sum_est_real
    intro j _
    ugrow [p i j, bb (h.2 i) (h.2 j), h1 i, h1 j, work]
  simp [freeTerm]
  ugrow [s,A 0 k,D 0 k,bb h.1 h.1,bb (h.2 k) h.1,h0,h1 k,work,one]

end

section

open Gate (GoodWave StressAPI Fiber PosFiber stress)

theorem goodWave_near {a₀ : M4} (hg : GoodWave a₀) {a : Hy M4}
    (hn : Near (𝓝 a₀) a) (hs : Ev (a.IsSymm)) : Ev (GoodWave a) := by
  have c : Continuous (fun a : M4 => a 0 0) := by fun_prop
  exact ev_and.mpr ⟨ev_imp.mp (hn.tendsto.eventually hg.1.eventually_symm) hs,
    ((c.tendsto a₀).comp hn.tendsto).eventually (gt_mem_nhds hg.2)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Fiber E :=
  Classical.epsilon PosFiber

def energyCurrent (a : X4 → M4) (u : X4 → E) (x : X4) : X4 :=
  stress (a x) (fiber E) (j1 u x)

variable {u : X4 → E} {a : X4 → M4} {x : X4}

theorem energyCurrent_cd (ha : ContDiffAt ℝ 1 a x) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 1 (energyCurrent a u) x :=
  Gate.contDiffAt_stress ha contDiffAt_const (j1_cd hu le_rfl)

theorem energyCurrent_zero (hz : j1 u x = 0) : energyCurrent a u x = 0 := by
  simp only [energyCurrent, hz]
  simpa using Gate.stress_smul (a x) (fiber E) 0 0

variable [FiniteDimensional ℝ E] [StressAPI]

theorem fiber_pos : PosFiber (fiber E) :=
  Classical.epsilon_spec (StressAPI.exists_posFiber E)

theorem energyCurrent_nonneg (ha : GoodWave (a x)) : 0 ≤ energyCurrent a u x 0 := by
  by_cases hz : j1 u x = 0
  · rw [energyCurrent_zero hz]; exact le_rfl
  · exact (StressAPI.positive ha fiber_pos hz).le

theorem energyCurrent_div (ha : ContDiffAt ℝ 1 a x) (hu : ContDiffAt ℝ 2 u x)
    (hg : GoodWave (a x)) :
    Gate.currentDiv (energyCurrent a u) x =
      Gate.rawbulk (a x) (grad a x) (fiber E) 0 (j1 u x) (wavePrincipal (a x) u x) := by
  have e : grad (fun _ : X4 => fiber E) x = 0 := funext fun _ => pd_const _
  rw [← e]
  exact StressAPI.divergence ha contDiffAt_const hu hg fiber_pos

variable {u : Hy (X4 → E)} {a : Hy (X4 → M4)} {x : Hy X4} {m : M4}

theorem energyCurrent_coercive (hm : GoodWave m) (hn : Near (𝓝 m) (a x)) :
    energyCurrent a u x 0 ≐ ‖j1 u x‖ ^ 2 :=
  stress_coercive fiber_pos hm hn _

theorem energyCurrent_div_le
    (ha : Ev (ContDiffAt ℝ 1 a x)) (hu : Ev (ContDiffAt ℝ 2 u x))
    (hg : Ev (GoodWave (a x))) (lim : ‖a x‖ ≲ 1)
    {F L : Hy ℝ} (one : 1 ≲ L) (hd : ‖grad a x‖ ≲ L)
    (wave : ‖wavePrincipal (a x) u x‖ ≲ F)
    (work : L * ‖j1 u x‖ ≲ F) :
    Gate.currentDiv (energyCurrent a u) x ≲ ‖j1 u x‖ * F := by
  have e : Ev (Gate.currentDiv (energyCurrent a u) x =
      Gate.rawbulk (a x) (grad a x) (fiber E) 0 (j1 u x) (wavePrincipal (a x) u x)) :=
    filter_all _ => energyCurrent_div ¡ha ¡hu ¡hg
  ugrow [e, stressBulk (h := j1 u x) (fiber E) lim (by ugrow []) hd one wave work]

theorem energyCurrent_est
    (ha : Ev (ContDiffAt ℝ 1 a x)) (hu : Ev (ContDiffAt ℝ 2 u x))
    (sym : Ev ((a x).IsSymm)) (hm : GoodWave m) (hn : Near (𝓝 m) (a x))
    (hd : ‖grad a x‖ ≲ 1) :
    Ev (0 ≤ energyCurrent a u x 0) ∧
    energyCurrent a u x 0 ≐ ‖j1 u x‖ ^ 2 ∧
    Gate.currentDiv (energyCurrent a u) x ≲
      ‖j1 u x‖ * (‖j1 u x‖ + ‖wavePrincipal (a x) u x‖) := by
  have hg := goodWave_near hm hn sym
  refine ⟨hg.mono fun h => energyCurrent_nonneg h, energyCurrent_coercive hm hn,
    energyCurrent_div_le ha hu hg (limited_of_near hn) (by ugrow []) hd ?_ ?_⟩ <;> ugrow []

end

section

variable {I E : Type} [Fintype I] [NormedRing E]

theorem lower_est (p : Hy (LC I E)) (j : Hy (Jet1 (I → E))) :
    ‖p.lower j‖ ≲ ‖p.b‖ * ‖j.2‖ + ‖p.c‖ * ‖j.1‖ := by
  have e : ‖∑ i, p.b i *ᵥ j.2 i‖ ≲ ‖p.b‖ * ‖j.2‖ :=
    sum_est (f := fun i => p.b i *ᵥ j.2 i) fun i _ => by
      vgrow [mv_est (p.b i) (j.2 i)]
  unfold LC.lower
  vgrow [e, mv_est p.c j.1]

variable [NormedAlgebra ℝ E]

theorem wavePrincipal_est (P : Hy (X4 → LC I E)) (u : Hy (X4 → I → E)) (x : Hy X4) :
    ‖wavePrincipal (P x).a u x‖ ≲
      ‖wc P u x‖ + ‖(P x).b‖ * ‖grad u x‖ + ‖(P x).c‖ * ‖u x‖ := by
  have e : Ev (‖wavePrincipal (P x).a u x‖ ≤ ‖wc P u x‖ + ‖(P x).lower (j1 u x)‖) :=
    .of_forall (by
      intro
      rw [wc, LC.resid, norm_neg]
      simpa using! norm_sub_le (wavePrincipal (P x).a u x + (P x).lower (j1 u x))
        ((P x).lower (j1 u x)))
  have h := lower_est (P x) (j1 u x)
  change ‖(P x).lower (j1 u x)‖ ≲ ‖(P x).b‖ * ‖grad u x‖ + ‖(P x).c‖ * ‖u x‖ at h
  ugrow [e,h]

variable {P : Hy (X4 → LC I E)} {u : Hy (X4 → I → E)} {x : Hy X4}

theorem energyCurrent_wc [FiniteDimensional ℝ E] [Gate.StressAPI]
    (ha : Ev (ContDiffAt ℝ 1 (fun y => (P y).a) x)) (hu : Ev (ContDiffAt ℝ 2 u x))
    (hg : Ev (Gate.GoodWave (P x).a)) (hl : ‖(P x).a‖ ≲ 1)
    (hd : ‖grad (fun y => (P y).a) x‖ ≲ 1)
    (hb : ‖(P x).b‖ ≲ 1) (hc : ‖(P x).c‖ ≲ 1) :
    Gate.currentDiv (energyCurrent (fun y => (P y).a) u) x ≲
      ‖j1 u x‖ * (‖j1 u x‖ + ‖wc P u x‖) := by
  refine energyCurrent_div_le ha hu hg hl (by ugrow []) hd ?_ (by ugrow [])
  have e : Ev (‖u x‖ ≤ ‖j1 u x‖) := .of_forall (norm_fst_le (j1 u x))
  have e' : Ev (‖grad u x‖ ≤ ‖j1 u x‖) := .of_forall (norm_snd_le (j1 u x))
  ugrow [e,e',wavePrincipal_est P u x,hb,hc]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core
