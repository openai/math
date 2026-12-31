module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Tensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Reduced Einstein systems in a metric chart (Ha2)

Scale-separated variables. Local equations with settings and source fields, no nonlocal
feedback here. Main objects in `EAlg.Reduced`:

* `decode`, `encode`: choice of global analytic metric variables
* `Param`: settings, scale, stress and cosmological parameter
* `form`: the reduced system as a quasilinear wave operator
* `C` (constraint), `B` (stress correction from constraint/one-form), `D` (divergence),
  `J` (action by vector fields)
* `cw`, `xw`: auxiliary wave equations for one-forms and vector fields
* `sC`, `sJ`: principal symbols of the constraint and diffeomorphism operators
* `proj0`, `proj1`, `proj2`: orthogonal projectors for the three-step filtration at null
  covectors
* `Damped` certificate (Ha2.2), pointwise

Here we develop the metric chart, establish analyticity of the operators, and provide
some basic algebra. Differential identities (including the Einstein interpretation),
transport, etc., are separate. Related files: `SmoothBranching.PDE.Ein.Defs`,
`SmoothBranching.EAlg.Tensor`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open _root_.Matrix WJ
open PDE.Ein (Settings)
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {n : ℕ∞ω}

section Chart

/-! ## Analytic variables

Normalize by the spatial entry (1,1), with the corresponding variable replaced
by a log half-scale. This is a slight modification of the scale separation in Ha2.1
and has the same property of translating under constant rescalings.
-/

def sizeL : G →L[ℝ] ℝ := ContinuousLinearMap.proj (ix 1 1)

def size (u : G) : ℝ := sizeL u

def scale : G := Pi.single (ix 1 1) 1

def dBody : G →L[ℝ] G :=
  ContinuousLinearMap.id ℝ G - sizeL.smulRight scale

def body (u : G) : G := dBody u + scale

def Good (u : G) : Prop := Sliced (mat (body u))

def decode (u : G) : M := Real.exp (2 * size u) • mat (body u)

def encode (m : M) : G :=
  (m 1 1)⁻¹ • dBody (ten m) + (Real.log (m 1 1) / 2) • scale

/-- Derivative of `decode` with exponential factor omitted. -/
def lift (u : G) : N :=
  samples fun k => dBody k + (2 * size k) • body u

theorem size_apply (u) : size u = u (ix 1 1) := rfl

theorem size_scale : size scale = 1 := Pi.single_eq_same _ _

theorem size_add (u v) : size (u + v) = size u + size v := rfl

theorem size_sub (u v) : size (u - v) = size u - size v := rfl

theorem size_smul (r : ℝ) (u) : size (r • u) = r * size u := rfl

theorem dBody_eq (u) : dBody u = u - size u • scale := rfl

theorem size_dBody (u) : size (dBody u) = 0 := by
  rw [dBody_eq, size_sub, size_smul, size_scale, mul_one, sub_self]

theorem dBody_scale : dBody scale = 0 := by
  rw [dBody_eq, size_scale, one_smul, sub_self]

theorem dBody_dBody (u) : dBody (dBody u) = dBody u := by
  rw [dBody_eq, size_dBody, zero_smul, sub_zero]

theorem size_body (u) : size (body u) = 1 := by
  rw [body, size_add, size_dBody, size_scale, zero_add]

theorem dBody_body (u) : dBody (body u) = dBody u := by
  rw [body, map_add, dBody_scale, dBody_dBody, add_zero]

theorem recover (u) : dBody u + size u • scale = u := by
  rw [dBody_eq, sub_add_cancel]

theorem body_shift (u) (r : ℝ) : body (u + r • scale) = body u := by
  rw [body, map_add, map_smul, dBody_scale, smul_zero, add_zero]
  rfl

theorem size_shift (u) (r : ℝ) : size (u + r • scale) = size u + r := by
  rw [size_add, size_smul, size_scale, mul_one]

theorem decode_shift (u) (r : ℝ) :
    decode (u + r • scale) = Real.exp (2 * r) • decode u := by
  rw [decode, body_shift, size_shift, add_comm, mul_add, Real.exp_add, mul_smul]
  rfl

theorem decode_sym (u) : (decode u).IsSymm := (isSymm_mat _).smul _

theorem decode_entry (u) : decode u 1 1 = Real.exp (2 * size u) := by
  change _ * size (body u) = _
  rw [size_body, mul_one]

theorem decode_pos (u) : 0 < decode u 1 1 :=
  decode_entry u ▸ Real.exp_pos _

theorem size_encode (m : M) : size (encode m) = Real.log (m 1 1) / 2 := by
  rw [encode, size_add, size_smul, size_dBody, mul_zero, zero_add,
    size_smul, size_scale, mul_one]

theorem body_encode {m : M} (h : m 1 1 ≠ 0) :
    body (encode m) = (m 1 1)⁻¹ • ten m := by
  have e : size (ten m) = m 1 1 := by
    rw [size_apply, ten_ix]; ring
  rw [encode, body_shift, body, map_smul, dBody_dBody, dBody_eq, smul_sub, smul_smul,
    e, inv_mul_cancel₀ h, one_smul, sub_add_cancel]

theorem encode_decode (u) : encode (decode u) = u := by
  rw [encode, decode_entry, Real.log_exp, mul_div_cancel_left₀ _ two_ne_zero, decode,
    map_smul, ten_mat, map_smul, inv_smul_smul₀ (Real.exp_ne_zero _),
    dBody_body, recover]

theorem decode_encode {m : M} (hs : m.IsSymm) (h : 0 < m 1 1) :
    decode (encode m) = m := by
  rw [decode, body_encode h.ne', map_smul, mat_ten_of_isSymm hs, size_encode,
    mul_div_cancel₀ _ two_ne_zero, Real.exp_log h, smul_inv_smul₀ h.ne']

theorem decode_injective : Function.Injective decode :=
  Function.LeftInverse.injective encode_decode

theorem encode_smul (m : M) (r : ℝ) (h : m 1 1 ≠ 0) :
    encode (Real.exp (2 * r) • m) = encode m + r • scale := by
  rw [encode, encode, Matrix.smul_apply, smul_eq_mul, _root_.mul_inv_rev, mul_smul,
    map_smul, map_smul]
  rw [Real.log_mul (Real.exp_ne_zero _) h, Real.log_exp]
  rw [inv_smul_smul₀ (Real.exp_ne_zero _)]
  module

theorem lift_mulVec (u k) :
    lift u *ᵥ k = dBody k + (2 * size k) • body u := by
  apply samples_mulVec
  · intro a b
    rw [map_add, size_add, mul_add, add_smul, add_add_add_comm]
  · intro r a
    rw [map_smul, size_smul, mul_left_comm, mul_smul, smul_add]

theorem lift_congr {u v} (h : body u = body v) : lift u = lift v := by
  rw [lift, h]; rfl

theorem lift_shift (u) (r : ℝ) : lift (u + r • scale) = lift u :=
  lift_congr (body_shift ..)

theorem lift_scale (u) : lift u *ᵥ scale = (2 : ℝ) • body u := by
  rw [lift_mulVec, dBody_scale, zero_add, size_scale, mul_one]

theorem size_lift (u k) : size (lift u *ᵥ k) = 2 * size k := by
  rw [lift_mulVec, size_add, size_dBody, zero_add, size_smul, size_body, mul_one]

theorem lift_det (u) : (lift u).det ≠ 0 := by
  refine det_ne fun k hk => ?_
  have hsize : size k = 0 := by
    apply (mul_eq_zero.mp _).resolve_left two_ne_zero
    rw [← size_lift u, hk]
    rfl
  rw [lift_mulVec, dBody_eq, hsize, mul_zero, zero_smul, zero_smul, add_zero, sub_zero] at hk
  exact hk

theorem size_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => size (u y)) x :=
  sizeL.contDiff.contDiffAt.fun_comp x hu

theorem body_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => body (u y)) x :=
  (dBody.contDiff.contDiffAt.fun_comp x hu).add contDiffAt_const

theorem decode_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => decode (u y)) x := by
  unfold decode
  smooth_at [size_cd, body_cd]

theorem encode_cd {m : E → M} (hm : ContDiffAt ℝ n m x) (h : m x 1 1 ≠ 0) :
    ContDiffAt ℝ n (fun y => encode (m y)) x := by
  unfold encode
  smooth_at
  exact h

theorem lift_cd {u : E → G} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => lift (u y)) x := by
  unfold lift
  smooth_at [samples_cd, body_cd]

theorem sliced_entry {m : M} (hm : Sliced m) : 0 < m 1 1 := by
  rw [← bil_single m 1 1]
  refine hm.bil_pos ?_ ?_
  · rw [Pi.single_eq_of_ne (by decide)]
  · intro he
    simpa using congrFun he 1

theorem sliced_decode (u) : Sliced (decode u) ↔ Good u :=
  sliced_smul_iff (Real.exp_pos _)

theorem decode_encode_sliced {m : M} (hm : Sliced m) :
    decode (encode m) = m :=
  decode_encode hm.isSymm (sliced_entry hm)

theorem good_encode {m : M} (hm : Sliced m) : Good (encode m) := by
  rwa [← sliced_decode, decode_encode_sliced hm]

theorem good_shift (u) (r : ℝ) : Good (u + r • scale) ↔ Good u := by
  rw [Good, body_shift]; rfl

theorem Good.sliced {u} (h : Good u) : Sliced (mat (body u)) := h

theorem Good.det_ne {u} (h : Good u) : (mat (body u)).det ≠ 0 := h.sliced.det_ne

theorem isOpen_good : IsOpen {u | Good u} := by
  refine isOpen_iff_mem_nhds.mpr fun u hu => ?_
  have h : ContinuousAt (fun v => mat (body v)) u :=
    mat.continuous.continuousAt.comp (body_cd (n := 0) contDiffAt_id).continuousAt
  exact h.tendsto.eventually_sliced hu (Filter.Eventually.of_forall fun _ => isSymm_mat _)

theorem body_deriv (u) : HasFDerivAt body dBody u :=
  dBody.hasFDerivAt.add_const _

theorem fderiv_decode (u k) :
    fderiv ℝ decode u k = Real.exp (2 * size u) • mat (lift u *ᵥ k) := by
  have hs : HasFDerivAt size sizeL u := sizeL.hasFDerivAt
  have h := (hs.const_mul 2).exp.smul (mat.hasFDerivAt.comp u (body_deriv u))
  calc
    _ = Real.exp (2 * size u) • mat (dBody k) +
        (Real.exp (2 * size u) * (2 * size k)) • mat (body u) :=
      DFunLike.congr_fun h.fderiv k
    _ = _ := by rw [lift_mulVec, map_add, map_smul, smul_add, mul_smul]

end Chart

/-! ## The principal matrix and normalizers -/

section Principal

def invG (u : G) : M := (mat (body u))⁻¹

def den (u : G) : ℝ := -invG u 0 0

/-- Principal matrix. -/
def psym (u : G) : M := (den u)⁻¹ • invG u

/-- Multiply the residual of the reduced metric equation to get a contravariant stress. -/
def normE (u : G) : N := den u • (dewitt (body u) * lift u)

/-- Multiply a covector-wave residual to get a vector-density. -/
def normC (u : G) : M := (den u * dvol (body u) / 2) • invG u

/-- Multiply a vector-wave residual to get a covector. -/
def normX (u : G) : M := (-den u) • mat (body u)

section
variable {u v : G}

theorem invG_congr (h : body u = body v) : invG u = invG v := by
  rw [invG, h]; rfl

theorem den_congr (h : body u = body v) : den u = den v := by
  rw [den, invG_congr h]; rfl

theorem psym_congr (h : body u = body v) : psym u = psym v := by
  rw [psym, den_congr h, invG_congr h]; rfl

theorem normE_congr (h : body u = body v) : normE u = normE v := by
  rw [normE, den_congr h, h, lift_congr h]; rfl

theorem normC_congr (h : body u = body v) : normC u = normC v := by
  rw [normC, den_congr h, h, invG_congr h]; rfl

theorem normX_congr (h : body u = body v) : normX u = normX v := by
  rw [normX, den_congr h, h]; rfl

theorem Good.den_pos (h : Good u) : 0 < den u := neg_pos.mpr h.sliced.inv_neg

theorem Good.goodA (h : Good u) : GoodA (psym u) := by
  refine ⟨h.sliced.toLorentz.inv.smul (inv_pos.mpr h.den_pos), ?_⟩
  change (den u)⁻¹ * invG u 0 0 = -1
  rw [← neg_neg (invG u 0 0), mul_neg, ← den, inv_mul_cancel₀ h.den_pos.ne']

theorem Good.normE_det (h : Good u) : (normE u).det ≠ 0 := by
  rw [normE, det_smul, det_mul]
  exact mul_ne_zero (pow_ne_zero _ h.den_pos.ne')
    (mul_ne_zero (dewitt_det h.det_ne) (lift_det _))

theorem Good.normC_det (h : Good u) : (normC u).det ≠ 0 := by
  rw [normC, det_smul]
  exact mul_ne_zero
    (pow_ne_zero _ (half_pos (mul_pos h.den_pos (dvol_pos h.det_ne))).ne')
    h.sliced.toLorentz.inv.det_ne

theorem Good.normX_det (h : Good u) : (normX u).det ≠ 0 := by
  rw [normX, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr h.den_pos.ne')) h.det_ne

theorem psym_decode (u : G) :
    psym u = (-(decode u)⁻¹ 0 0)⁻¹ • (decode u)⁻¹ := by
  rw [decode, mat_inv_real_smul, Matrix.smul_apply, smul_eq_mul, ← mul_neg,
    _root_.mul_inv_rev, mul_smul, inv_smul_smul₀ (inv_ne_zero (Real.exp_ne_zero _))]
  rfl

end

variable {u : E → G}

theorem invG_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => invG (u y)) x := by
  unfold invG
  smooth_at [body_cd]
  exact h.det_ne

theorem den_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => den (u y)) x := by
  unfold den
  smooth_at [invG_cd]
  exact h

theorem psym_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => psym (u y)) x :=
  ((den_cd hu h).inv h.den_pos.ne').smul (invG_cd hu h)

theorem normE_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => normE (u y)) x := by
  unfold normE
  smooth_at [den_cd, body_cd, lift_cd, dewitt_cd]
  · exact h
  · exact h.det_ne

theorem normC_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => normC (u y)) x :=
  (((den_cd hu h).mul (dvol_cd (body_cd hu) h.det_ne)).div_const _).smul (invG_cd hu h)

theorem normX_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => normX (u y)) x :=
  (den_cd hu h).neg.smul (mat.contDiff.contDiffAt.fun_comp x (body_cd hu))

end Principal

/-! ## Reduced system

`σ` is a prescribed log-scale for the chart (twice ℓ in Ha); e.g., ±2 times
the time coordinate. We take dependence on the settings seriously, including prescribed
gauge-target offsets (already incorporated). To allow stress feedback etc., another slot
is an external source to be subtracted from the Einstein tensor as represented by `ein`.
This means our actuators for stresses can be taken fixed in **dual density** variables, a
minor variant of the scheme. This respects constant scaling invariance in 4D.
-/

/-- Parameter space: jet of settings, jet of gradient of σ, stress (dual coordinates),
and cosmological potential factor (Λ exp σ). -/
abbrev Param := Jet1 Settings × Jet1 X × G × ℝ

def params (s : X → Settings) (σ : X → ℝ) (t : X → G) (Λ : ℝ) (x : X) : Param :=
  (j1 s x, j1 (grad σ) x, t x, Λ * Real.exp (σ x))

def theta (σ : ℝ) (u : G) : ℝ := σ + 2 * size u

def phys (σ : ℝ) (u : G) : G := Real.exp (theta σ u) • body u

theorem mat_phys (σ : ℝ) (u : G) :
    mat (phys σ u) = Real.exp σ • decode u := by
  rw [phys, map_smul, theta, Real.exp_add, mul_smul, decode]

local notation "Z" => (Param × Jet1 G)

/-- Gradient of θ. -/
def rho (z : Z) : X := fun i => z.1.2.1.1 i + 2 * size (z.2.2 i)

/-- Physical jet divided by exp θ (a common scalar in all slots). -/
def state (z : Z) : Jet1 G :=
  (body z.2.1, fun i => dBody (z.2.2 i) + rho z i • body z.2.1)

def m0 (z : Z) : M := mat (state z).1

def m1 (z : Z) : Ix → M := fun i => mat ((state z).2 i)

/-- Physical Hessian divided by exp θ, less lifted Hessian of u. -/
def corr (z : Z) : Hess G :=
  fun i j => rho z i • (state z).2 j + rho z j • dBody (z.2.2 i) +
    z.1.2.1.2 i j • body z.2.1

/-- Λ exp θ. -/
def pot (z : Z) : ℝ := z.1.2.2.2 * Real.exp (2 * size z.2.1)

/-- Source before the stress input and left normalization.
Uses the scale-invariance of `P`. -/
def src (z : Z) : G :=
  dewitt (body z.2.1) *ᵥ
    (ten (PDE.Ein.P z.1.1.1 z.1.1.2 (m0 z) (m1 z))
      - boxJet (invG z.2.1) (corr z)
      - (2 * pot z) • body z.2.1)

def form : Form Param SymIx where
  a z := psym z.2
  rhs z := (normE z.2.1)⁻¹ *ᵥ (src z - z.1.2.2.1)

/-- Constraint. -/
def C (z : Z) : X := PDE.Ein.gauge z.1.1.1 (m0 z) (m1 z)

open PDE.Ein (feed symGrad)

def Bfun (s : Settings) (g : G) (c : Jet1 X) : G :=
  (-2 : ℝ) • (dewitt g *ᵥ ten (symGrad c.2 - feed s (mat g) c.1))

theorem Bfun_linear (s : Settings) (g : G) : IsLinearMap ℝ (Bfun s g) := by
  have hf := PDE.Ein.feed_linear s (mat g)
  have hd := PDE.Ein.symGrad_linear
  constructor
  · intro c w
    simp only [Bfun, Prod.fst_add, Prod.snd_add]
    rw [hf.map_add, hd.map_add, add_sub_add_comm, map_add, mulVec_add, smul_add]
  · intro r c
    simp only [Bfun, Prod.smul_fst, Prod.smul_snd]
    rw [hf.map_smul, hd.map_smul, ← smul_sub, map_smul, mulVec_smul, smul_comm]

/-- Constraint to stress. -/
def B (z : Param × G) : Jet1 X →L[ℝ] G :=
  (IsLinearMap.mk' _ (Bfun_linear z.1.1.1 (body z.2))).toContinuousLinearMap

/-- Stress divergence. -/
def D (z : Z) : Jet1 G →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    { toFun := dvg (state z)
      map_add' := dvg_add _
      map_smul' := fun _ _ => dvg_smul .. }

/-- Infinitesimal action of a diffeomorphism, operated on the physical metric and
then returned to chart variables. -/
def J (z : Z) : Jet1 X →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (lift z.2.1)⁻¹ *ᵥ lie (state z) v
      map_add' := fun _ _ => by rw [lie_add, mulVec_add]
      map_smul' := fun _ _ => by rw [lie_smul, mulVec_smul, RingHom.id_apply] }

/-! ## Auxiliary wave operators -/

def cLower (z : Z) (c : Jet1 X) : X :=
  (-(den z.2.1)⁻¹) • PDE.Ein.Q z.1.1.1 z.1.1.2 (m0 z) (m1 z) (c, 0)

open PDE.Ein (gaugeBase)

/-- Algebraic metric variation of the gauge prescription (lower-order part). -/
def gBase (s : Settings) (g : G) : G →L[ℝ] X :=
  fderiv ℝ (fun h => gaugeBase s (mat h)) g

/-- Contracted physical Christoffels with index lowered. -/
def H (z : Z) : X := PDE.Ein.gaugePrincipal (m0 z) (m1 z)

/-- Lower part of C'J, with directional derivative of C removed.

Here `of v.2` has derivative index as row (transpose Jacobian).
-/
def xLower (z : Z) (v : Jet1 X) : X :=
  psym z.2.1 *ᵥ ((of v.2 *ᵥ H z)
    + gBase z.1.1.1 (body z.2.1) (lie (body z.2.1, 0) v)
    - ∑ i, v.1 i • gaugeBase (z.1.1.2 i) (m0 z))

def mkLC (a : M) (f : Jet1 X → X) : LC Ix ℝ :=
  (a, fun i => samples (fun v => f (0, Pi.single i v)),
    samples (fun v => f (v, 0)))

/-- Constraint wave operator on covectors. -/
def cw (z : Z) : LC Ix ℝ := mkLC (psym z.2.1) (cLower z)

/-- Gauge wave operator on vectors. -/
def xw (z : Z) : LC Ix ℝ := mkLC (psym z.2.1) (xLower z)

theorem form_a (z : Param × G) : form.a z = psym z.2 := rfl

theorem form_rhs (z : Z) :
    form.rhs z = (normE z.2.1)⁻¹ *ᵥ (src z - z.1.2.2.1) := rfl

theorem B_apply (z : Param × G) (c) :
    B z c = Bfun z.1.1.1 (body z.2) c := rfl

theorem D_apply (z : Z) (t) : D z t = dvg (state z) t := rfl

theorem J_apply (z : Z) (v) :
    J z v = (lift z.2.1)⁻¹ *ᵥ lie (state z) v := rfl

theorem C_eq (z : Z) : C z = H z + gaugeBase z.1.1.1 (m0 z) := rfl

theorem cw_a (z : Z) : (cw z).a = psym z.2.1 := rfl

theorem xw_a (z : Z) : (xw z).a = psym z.2.1 := rfl

theorem form_good {z : Param × G} (h : Good z.2) : form.good z := h.goodA

theorem cw_good {z : Z} (h : Good z.2.1) : (cw z).good := h.goodA

theorem xw_good {z : Z} (h : Good z.2.1) : (xw z).good := h.goodA

theorem mkLC_lower (a : M) {f : Jet1 X → X} (hf : IsLinearMap ℝ f) (v) :
    (mkLC a f).lower v = f v := by
  have hb (i) : (mkLC a f).b i *ᵥ v.2 i = f (0, Pi.single i (v.2 i)) := by
    refine samples_mulVec (fun x => f (0, Pi.single i x)) ?_ ?_ _
    · intro x y
      rw [Pi.single_add, ← hf.map_add]
      simp only [Prod.mk_add_mk, zero_add]
    · intro r x
      rw [Pi.single_smul, ← hf.map_smul]
      simp only [Prod.smul_mk, smul_zero]
  have hc : (mkLC a f).c *ᵥ v.1 = f (v.1, 0) := by
    refine samples_mulVec (fun x => f (x, 0)) ?_ ?_ _
    · intro x y
      rw [← hf.map_add]
      simp only [Prod.mk_add_mk, zero_add]
    · intro r x
      rw [← hf.map_smul]
      simp only [Prod.smul_mk, smul_zero]
  simp only [LC.lower, hb, hc]
  let l := IsLinearMap.mk' f hf
  change (∑ i, l (0, Pi.single i (v.2 i))) + l (v.1, 0) = l v
  rw [← map_sum, ← map_add]
  apply congrArg l
  apply Prod.ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Finset.univ_sum_single]

theorem cLower_linear (z : Z) : IsLinearMap ℝ (cLower z) := by
  constructor
  · intro v w
    simp only [cLower]
    rw [← smul_add, ← map_add]
    simp only [Prod.mk_add_mk, zero_add]
  · intro r v
    simp only [cLower]
    rw [smul_comm r, ← map_smul _ r]
    simp only [Prod.smul_mk, smul_zero]

theorem xLower_linear (z : Z) : IsLinearMap ℝ (xLower z) := by
  constructor
  · intro v w
    have e : of (v+w).2 = of v.2 + of w.2 := rfl
    simp only [xLower, e, Prod.fst_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [lie_add, map_add, add_mulVec, add_add_add_comm, add_sub_add_comm, mulVec_add]
  · intro r v
    have e : of (r • v).2 = r • of v.2 := rfl
    simp only [xLower, e, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum]
    rw [lie_smul, map_smul, smul_mulVec, ← smul_add, ← smul_sub, mulVec_smul]

theorem cw_lower (z : Z) (c) : (cw z).lower c = cLower z c :=
  mkLC_lower _ (cLower_linear _) _

theorem xw_lower (z : Z) (v) : (xw z).lower v = xLower z v :=
  mkLC_lower _ (xLower_linear _) _

/-! ## Regularity -/

section Regularity

theorem params_cd {s : X → Settings} {σ : X → ℝ} {t : X → G} {p : X}
    (hs : ContDiffAt ℝ (n + 1) s p) (hσ : ContDiffAt ℝ (n + 1 + 1) σ p)
    (ht : ContDiffAt ℝ n t p) (Λ : ℝ) :
    ContDiffAt ℝ n (params s σ t Λ) p :=
  (j1_cd hs le_rfl).prodMk ((j1_cd (j1_cd hσ le_rfl).snd le_rfl).prodMk
    (ht.prodMk (contDiffAt_const.mul
      ((hσ.of_le (le_trans le_self_add le_self_add)).exp))))

theorem theta_cd {σ : E → ℝ} {u : E → G}
    (hσ : ContDiffAt ℝ n σ x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => theta (σ y) (u y)) x :=
  hσ.add (contDiffAt_const.mul (size_cd hu))

theorem phys_cd {σ : E → ℝ} {u : E → G}
    (hσ : ContDiffAt ℝ n σ x) (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y => phys (σ y) (u y)) x :=
  (theta_cd hσ hu).exp.smul (body_cd hu)

variable {z : E → Z}

theorem rho_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => rho (z y)) x := by
  unfold rho
  smooth_at [size_cd]

theorem state_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => state (z y)) x := by
  unfold state
  smooth_at [body_cd, rho_cd]

theorem m0_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => m0 (z y)) x := by
  unfold m0
  smooth_at [state_cd]

theorem m1_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => m1 (z y)) x := by
  unfold m1
  smooth_at [state_cd]

theorem corr_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => corr (z y)) x := by
  unfold corr
  smooth_at [rho_cd, state_cd, body_cd]

theorem pot_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => pot (z y)) x := by
  unfold pot
  smooth_at [size_cd]

theorem boxJet_cd {a : E → M} {b : E → Hess G}
    (ha : ContDiffAt ℝ n a x) (hb : ContDiffAt ℝ n b x) :
    ContDiffAt ℝ n (fun y => boxJet (a y) (b y)) x :=
  ((boxJetL G).contDiff.contDiffAt.fun_comp x ha).clm_apply hb

theorem src_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => src (z y)) x := by
  unfold src
  smooth_at [dewitt_cd, body_cd, PDE.Ein.P_cd, m0_cd, m1_cd, boxJet_cd, invG_cd, corr_cd, pot_cd]
  · exact h.det_ne
  · exact h.det_ne
  · exact h

theorem form_a_cd {w : E → Param × G} (hw : ContDiffAt ℝ n w x) (h : Good (w x).2) :
    ContDiffAt ℝ n (fun y => form.a (w y)) x :=
  psym_cd hw.snd h

theorem form_rhs_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => form.rhs (z y)) x := by
  simp only [form_rhs]
  smooth_at [normE_cd, src_cd]
  · exact h
  · exact h.normE_det

theorem form_smoothAt {w : Param × G} (h : Good w.2) : form.smoothAt w :=
  ⟨form_a_cd contDiffAt_id h, fun _ => form_rhs_cd contDiffAt_id h⟩

theorem form_resid_cd {w : E → Param × Jet2 G} (hw : ContDiffAt ℝ n w x)
    (h : Good (w x).2.1.1) :
    ContDiffAt ℝ n (fun y => form.resid (w y)) x := by
  unfold Form.resid
  smooth_at [boxJet_cd, form_a_cd, form_rhs_cd]
  all_goals exact h

theorem H_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => H (z y)) x :=
  PDE.Ein.gaugePrincipal_cd (m0_cd hz) (m1_cd hz) h.det_ne

theorem C_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => C (z y)) x :=
  PDE.Ein.gauge_cd hz.fst.fst.fst (m0_cd hz) (m1_cd hz) h.det_ne

theorem Bfun_cd {s : E → Settings} {g : E → G} {c : E → Jet1 X}
    (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x) (hc : ContDiffAt ℝ n c x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => Bfun (s y) (g y) (c y)) x := by
  unfold Bfun
  smooth_at [dewitt_cd, PDE.Ein.symGrad_cd, PDE.Ein.feed_cd]
  exact h

theorem B_cd {w : E → Param × G} (hw : ContDiffAt ℝ n w x) (h : Good (w x).2) :
    ContDiffAt ℝ n (fun y => B (w y)) x :=
  PDE.Ein.cd_of_eval fun _ =>
    Bfun_cd hw.fst.fst.fst (body_cd hw.snd) contDiffAt_const h.det_ne

theorem D_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => D (z y)) x :=
  PDE.Ein.cd_of_eval fun _ => dvg_cd (state_cd hz) contDiffAt_const h.det_ne

theorem J_cd (hz : ContDiffAt ℝ n z x) :
    ContDiffAt ℝ n (fun y => J (z y)) x := by
  refine PDE.Ein.cd_of_eval fun v => ?_
  simp only [J_apply]
  smooth_at [lift_cd, lie_cd, state_cd]
  exact lift_det _

theorem gBase_cd {s : E → Settings} {g : E → G}
    (hs : ContDiffAt ℝ n s x) (hg : ContDiffAt ℝ n g x)
    (h : (mat (g x)).det ≠ 0) :
    ContDiffAt ℝ n (fun y => gBase (s y) (g y)) x :=
  PDE.Ein.cd_of_eval fun _ =>
    PDE.Ein.cd_dir₂ (fun r g => gaugeBase r (mat g)) hs hg contDiffAt_const
      (PDE.Ein.gaugeBase_cd contDiffAt_fst
        (mat.contDiff.contDiffAt.fun_comp _ contDiffAt_snd) h)

theorem cLower_cd {c : E → Jet1 X} (hz : ContDiffAt ℝ n z x)
    (hc : ContDiffAt ℝ n c x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => cLower (z y) (c y)) x := by
  have hq := PDE.Ein.Q_cd hz.fst.fst.fst hz.fst.fst.snd (m0_cd hz) (m1_cd hz) h.det_ne
  have hd := ((den_cd hz.snd.fst h).inv h.den_pos.ne').neg
  exact hd.smul (hq.clm_apply (hc.prodMk contDiffAt_const))

theorem xLower_cd {v : E → Jet1 X} (hz : ContDiffAt ℝ n z x)
    (hv : ContDiffAt ℝ n v x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => xLower (z y) (v y)) x := by
  unfold xLower
  smooth_at [psym_cd, H_cd, gBase_cd, body_cd, lie_cd, PDE.Ein.gaugeBase_cd, m0_cd]
  all_goals first | exact h | exact h.det_ne

theorem mkLC_cd {a : E → M} {f : E → Jet1 X → X}
    (ha : ContDiffAt ℝ n a x) (hf : ∀ v, ContDiffAt ℝ n (fun y => f y v) x) :
    ContDiffAt ℝ n (fun y => mkLC (a y) (f y)) x :=
  ha.prodMk ((contDiffAt_pi.mpr fun _ => samples_cd fun _ => hf _).prodMk
    (samples_cd fun _ => hf _))

theorem cw_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => cw (z y)) x :=
  mkLC_cd (psym_cd hz.snd.fst h) fun _ => cLower_cd hz contDiffAt_const h

theorem xw_cd (hz : ContDiffAt ℝ n z x) (h : Good (z x).2.1) :
    ContDiffAt ℝ n (fun y => xw (z y)) x :=
  mkLC_cd (psym_cd hz.snd.fst h) fun _ => xLower_cd hz contDiffAt_const h

end Regularity

/-! ## Dependencies

The dependence on the scale splitting goes away when all jets are transformed
consistently. We provide the basic congruence properties. For example `C` only needs
the settings values and `state` (normalized physical one-jet).
-/

section

theorem state_congr {z z' : Z}
    (h : body z.2.1 = body z'.2.1)
    (hd : ∀ i, dBody (z.2.2 i) = dBody (z'.2.2 i))
    (hr : rho z = rho z') :
    state z = state z' := by
  simp only [state, h, hd, hr]

theorem state_body {z z' : Z} (h : state z = state z') :
    body z.2.1 = body z'.2.1 :=
  congrArg Prod.fst h

theorem state_basic {z z' : Z}
    (hu : z.2 = z'.2) (hs : z.1.2.1.1 = z'.1.2.1.1) :
    state z = state z' := by
  simp only [state, rho, hu, hs]

theorem m1_congr {z z' : Z} (h : state z = state z') : m1 z = m1 z' := by
  unfold m1
  rw [h]

theorem C_congr {z z' : Z} (hs : z.1.1.1 = z'.1.1.1) (h : state z = state z') :
    C z = C z' := by
  simp only [C, m0, m1_congr h, hs, h]

theorem B_congr {z z' : Param × G} (hs : z.1.1.1.2 = z'.1.1.1.2)
    (h : body z.2 = body z'.2) :
    B z = B z' := by
  apply ContinuousLinearMap.ext
  intro c
  simp only [B_apply, Bfun, feed, PDE.Ein.feedCol, PDE.Ein.background, PDE.Ein.damping,
    hs, h]

theorem D_congr {z z' : Z} (h : state z = state z') : D z = D z' :=
  ContinuousLinearMap.ext fun t => congrArg (fun g => dvg g t) h

theorem J_congr {z z' : Z} (h : state z = state z') : J z = J z' := by
  apply ContinuousLinearMap.ext
  intro v
  rw [J_apply, J_apply, lift_congr (state_body h), h]

theorem cw_congr {z z' : Z} (hs : z.1.1 = z'.1.1) (h : state z = state z') :
    cw z = cw z' := by
  rw [cw, cw, psym_congr (state_body h)]
  apply congrArg
  funext c
  simp only [cLower, hs, m0, m1_congr h, den_congr (state_body h), h]

theorem xw_congr {z z' : Z} (hs : z.1.1 = z'.1.1) (h : state z = state z') :
    xw z = xw z' := by
  rw [xw, xw, psym_congr (state_body h)]
  apply congrArg
  funext v
  simp only [xLower, H, hs, m0, m1_congr h, psym_congr (state_body h), state_body h, h]

theorem src_congr {z z' : Z} (hs : z.1.1 = z'.1.1) (h : state z = state z')
    (hc : corr z = corr z') (hp : pot z = pot z') :
    src z = src z' := by
  simp only [src, hs, m0, m1_congr h, invG_congr (state_body h), state_body h, h, hc, hp]

theorem form_rhs_congr {z z' : Z} (hs : z.1.1 = z'.1.1)
    (ht : z.1.2.2.1 = z'.1.2.2.1) (h : state z = state z')
    (hc : corr z = corr z') (hp : pot z = pot z') :
    form.rhs z = form.rhs z' := by
  rw [form_rhs, form_rhs, src_congr hs h hc hp, ht, normE_congr (state_body h)]

/-- Normalized physical second derivatives. -/
def m2 (z : Z) (d : Hess G) : Hess G :=
  fun i j => lift z.2.1 *ᵥ d i j + corr z i j

theorem box_m2 (z : Z) (a : M) (d : Hess G) :
    boxJet a (m2 z d) =
      lift z.2.1 *ᵥ boxJet a d + boxJet a (corr z) := by
  simp only [boxJet, m2, mulVec_sum, mulVec_smul, smul_add, Finset.sum_add_distrib]

theorem den_box {u : G} (h : Good u) (d : Hess G) :
    den u • boxJet (psym u) d = boxJet (invG u) d := by
  simp only [boxJet, psym, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum,
    mul_smul, smul_inv_smul₀ h.den_pos.ne']

def physF (z : Z) (d : Hess G) : G :=
  boxJet (invG z.2.1) (m2 z d)
    - ten (PDE.Ein.P z.1.1.1 z.1.1.2 (m0 z) (m1 z))
    + (2 * pot z) • body z.2.1

theorem resid_eq (z : Z) (d : Hess G) :
    form.resid (z.1, z.2, d) = form.rhs z - boxJet (psym z.2.1) d :=
  neg_sub ..

theorem norm_resid {z : Z} (h : Good z.2.1) (d : Hess G) :
    normE z.2.1 *ᵥ form.resid (z.1, z.2, d) =
      -(dewitt (body z.2.1) *ᵥ physF z d) - z.1.2.2.1 := by
  rw [resid_eq, mulVec_sub, form_rhs, mv_inv h.normE_det,
    normE, smul_mulVec, ← mulVec_smul, den_box h, ← mulVec_mulVec,
    src, physF, box_m2]
  simp only [mulVec_add, mulVec_sub]
  abel

theorem resid_congr {z z' : Z} {d d' : Hess G}
    (hgood : Good z.2.1) (hs : z.1.1 = z'.1.1)
    (ht : z.1.2.2.1 = z'.1.2.2.1) (h : state z = state z')
    (h₂ : m2 z d = m2 z' d') (hp : pot z = pot z') :
    form.resid (z.1, z.2, d) = form.resid (z'.1, z'.2, d') := by
  have b := state_body h
  have hgood' : Good z'.2.1 := by rwa [Good, ← b]
  apply mv_inj hgood.normE_det
  rw [norm_resid hgood, normE_congr b, norm_resid hgood']
  simp only [physF, hs, m0, m1_congr h, invG_congr b, b, h, h₂, hp, ht]

end

/-! ## Flag at a characteristic

Symbols and splitting as in Ha2.2. We use ordinary orthogonal projections in these
chart variables, so no choice of frames or local trivializations. In particular the
projectors are homogeneous analytic functions even off the cone (though the three-way
decomposition is only for null momenta).
-/

section Flag

/-- Symbol of the constraint, in chart variables. -/
def sC (u : G) (ζ : X) : Mat 4 10 :=
  lorenz (body u) ζ * lift u

/-- Symbol of the diffeomorphism operator, on vectors. -/
def sJ (u : G) (ζ : X) : Mat 10 4 :=
  (lift u)⁻¹ * (symGauge ζ * mat (body u))

/-- TT pairing on constraints-kernel modulo pure gauge. Extended to all amplitudes,
where of course it's not positive. -/
def tt (u : G) : N :=
  (dvol (body u))⁻¹ • ((lift u)ᵀ * dewitt (body u) * lift u)

def leftInv (A : Mat 10 4) : Mat 4 10 :=
  (Aᵀ * A)⁻¹ * Aᵀ

def backJ (u : G) (ζ : X) : Mat 4 10 :=
  leftInv (sJ u ζ)

def backC (u : G) (ζ : X) : Mat 10 4 :=
  (leftInv (sC u ζ)ᵀ)ᵀ

/-- Project onto the pure gauge space. -/
def proj0 (u : G) (ζ : X) : N := sJ u ζ * backJ u ζ

/-- Project onto constraint-violating amplitudes. -/
def proj2 (u : G) (ζ : X) : N := backC u ζ * sC u ζ

/-- Project onto transverse traceless amplitudes. -/
def proj1 (u : G) (ζ : X) : N := 1 - proj0 u ζ - proj2 u ζ

theorem leftInv_mul {A : Mat 10 4} (h : Function.Injective A.mulVec) :
    leftInv A * A = 1 := by
  rw [leftInv, Matrix.mul_assoc, inv_mul_mat (gram_det h)]

theorem mul_leftInv_sym (A : Mat 10 4) : (A * leftInv A).IsSymm := by
  have e : (Aᵀ * A).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  rw [leftInv, Matrix.IsSymm, transpose_mul, transpose_mul,
    transpose_transpose, e.inv.eq, Matrix.mul_assoc]

theorem leftInv_cd {A : E → Mat 10 4}
    (hA : ContDiffAt ℝ n A x) (h : Function.Injective (A x).mulVec) :
    ContDiffAt ℝ n (fun y => leftInv (A y)) x := by
  unfold leftInv
  smooth_at
  exact gram_det h

theorem leftInv_smul (r : ℝ) (A : Mat 10 4) :
    leftInv (r • A) = r⁻¹ • leftInv A := by
  rw [leftInv, leftInv, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, mat_inv_real_smul, mat_inv_real_smul,
    Matrix.smul_mul, Matrix.smul_mul]
  by_cases hr : r = 0
  · rw [hr, _root_.inv_zero, zero_smul, zero_smul]
  · rw [smul_inv_smul₀ hr]

theorem lift_sJ (u ζ) :
    lift u * sJ u ζ = symGauge ζ * mat (body u) := by
  rw [sJ, ← Matrix.mul_assoc, mul_inv_mat (lift_det u), Matrix.one_mul]

variable {u : G} {ζ : X}

theorem sC_sJ (h : Good u) (ζ) :
    sC u ζ * sJ u ζ = quadChar (body u) ζ • mat (body u) := by
  rw [sC, Matrix.mul_assoc, lift_sJ, ← Matrix.mul_assoc,
    lorenz_symGauge h.det_ne, Matrix.smul_mul, Matrix.one_mul]

theorem sC_sJ_zero (h : Good u) (hp : quadChar (body u) ζ = 0) :
    sC u ζ * sJ u ζ = 0 := by
  rw [sC_sJ h, hp, zero_smul]

theorem bil_psym_zero (h : Good u) :
    bil (psym u) ζ ζ = 0 ↔ quadChar (body u) ζ = 0 := by
  rw [bil, psym, smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_eq_zero, or_iff_right (inv_ne_zero h.den_pos.ne')]
  rfl

theorem tt_sym (h : Good u) : (tt u).IsSymm := by
  rw [tt, Matrix.IsSymm, transpose_smul, transpose_mul,
    transpose_mul, transpose_transpose, (dewitt_sym h.det_ne).eq, Matrix.mul_assoc]

theorem sJ_tt (h : Good u) (ζ) :
    (sJ u ζ)ᵀ * tt u = sC u ζ := by
  rw [tt, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    lift_sJ, transpose_mul, (isSymm_mat _).eq,
    Matrix.mul_assoc (mat (body u)), transpose_symGauge_dewitt,
    Matrix.mul_smul, ← Matrix.mul_assoc, mul_inv_mat h.det_ne, Matrix.one_mul,
    Matrix.smul_mul, inv_smul_smul₀ (dvol_pos h.det_ne).ne']
  rfl

theorem sJ_inj (h : Good u) (hζ : ζ ≠ 0) : Function.Injective (sJ u ζ).mulVec := by
  intro v w e
  apply mv_inj h.det_ne
  apply symGauge_inj hζ
  rw [mulVec_mulVec, mulVec_mulVec, ← lift_sJ,
    ← mulVec_mulVec, ← mulVec_mulVec, e]

theorem sC_transpose_inj (h : Good u) (hζ : ζ ≠ 0) :
    Function.Injective (sC u ζ)ᵀ.mulVec := by
  have hd : (lift u)ᵀ.det ≠ 0 := by rw [det_transpose]; exact lift_det _
  intro v w e
  rw [sC, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec] at e
  exact lorenz_transpose_inj h.det_ne hζ (mv_inj hd e)

theorem backJ_sJ (h : Good u) (hζ : ζ ≠ 0) : backJ u ζ * sJ u ζ = 1 :=
  leftInv_mul (sJ_inj h hζ)

theorem sC_backC (h : Good u) (hζ : ζ ≠ 0) : sC u ζ * backC u ζ = 1 := by
  have e := congrArg transpose (leftInv_mul (sC_transpose_inj h hζ))
  rwa [transpose_mul, transpose_transpose, transpose_one] at e

theorem proj0_sym (u ζ) : (proj0 u ζ).IsSymm :=
  mul_leftInv_sym _

theorem proj2_sym (u ζ) : (proj2 u ζ).IsSymm := by
  have h := (mul_leftInv_sym (sC u ζ)ᵀ).eq
  rw [transpose_mul, transpose_transpose] at h
  rw [proj2, backC, Matrix.IsSymm, transpose_mul, transpose_transpose, h]

theorem proj1_sym (u ζ) : (proj1 u ζ).IsSymm :=
  (Matrix.isSymm_one.sub (proj0_sym ..)).sub (proj2_sym ..)

theorem proj_sum (u ζ) :
    proj0 u ζ + proj1 u ζ + proj2 u ζ = 1 := by
  rw [proj1]
  abel

theorem proj0_sJ (h : Good u) (hζ : ζ ≠ 0) :
    proj0 u ζ * sJ u ζ = sJ u ζ := by
  rw [proj0, Matrix.mul_assoc, backJ_sJ h hζ, Matrix.mul_one]

theorem sC_proj2 (h : Good u) (hζ : ζ ≠ 0) :
    sC u ζ * proj2 u ζ = sC u ζ := by
  rw [proj2, ← Matrix.mul_assoc, sC_backC h hζ, Matrix.one_mul]

theorem proj0_idem (h : Good u) (hζ : ζ ≠ 0) :
    proj0 u ζ * proj0 u ζ = proj0 u ζ :=
  calc
    _ = (proj0 u ζ * sJ u ζ) * backJ u ζ := (Matrix.mul_assoc ..).symm
    _ = _ := by rw [proj0_sJ h hζ]; rfl

theorem proj2_idem (h : Good u) (hζ : ζ ≠ 0) :
    proj2 u ζ * proj2 u ζ = proj2 u ζ :=
  calc
    _ = backC u ζ * (sC u ζ * proj2 u ζ) := Matrix.mul_assoc ..
    _ = _ := by rw [sC_proj2 h hζ]; rfl

theorem proj2_zero_iff (h : Good u) (hζ : ζ ≠ 0) (k) :
    proj2 u ζ *ᵥ k = 0 ↔ sC u ζ *ᵥ k = 0 := by
  constructor
  · intro e
    rw [← sC_proj2 h hζ, ← mulVec_mulVec, e, mulVec_zero]
  · intro e
    rw [proj2, ← mulVec_mulVec, e, mulVec_zero]

theorem sC_proj0 (h : Good u) (hp : quadChar (body u) ζ = 0) :
    sC u ζ * proj0 u ζ = 0 := by
  rw [proj0, ← Matrix.mul_assoc, sC_sJ_zero h hp, Matrix.zero_mul]

theorem proj2_sJ (h : Good u) (hp : quadChar (body u) ζ = 0) :
    proj2 u ζ * sJ u ζ = 0 := by
  rw [proj2, Matrix.mul_assoc, sC_sJ_zero h hp, Matrix.mul_zero]

theorem proj20 (h : Good u) (hp : quadChar (body u) ζ = 0) :
    proj2 u ζ * proj0 u ζ = 0 := by
  rw [proj2, Matrix.mul_assoc, sC_proj0 h hp, Matrix.mul_zero]

theorem proj02 (h : Good u) (hp : quadChar (body u) ζ = 0) :
    proj0 u ζ * proj2 u ζ = 0 := by
  rw [← (proj0_sym ..).eq, ← (proj2_sym ..).eq, ← transpose_mul, proj20 h hp, transpose_zero]

section

variable (h : Good u) (hζ : ζ ≠ 0) (hp : quadChar (body u) ζ = 0)
include h hζ hp

theorem sC_proj1 : sC u ζ * proj1 u ζ = 0 := by
  rw [proj1, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, sC_proj0 h hp,
    sub_zero, sC_proj2 h hζ, sub_self]

theorem proj1_sJ : proj1 u ζ * sJ u ζ = 0 := by
  rw [proj1, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, proj2_sJ h hp,
    sub_zero, proj0_sJ h hζ, sub_self]

theorem proj21 : proj2 u ζ * proj1 u ζ = 0 := by
  rw [proj2, Matrix.mul_assoc, sC_proj1 h hζ hp, Matrix.mul_zero]

theorem proj10 : proj1 u ζ * proj0 u ζ = 0 := by
  rw [proj0, ← Matrix.mul_assoc, proj1_sJ h hζ hp, Matrix.zero_mul]

theorem proj12 : proj1 u ζ * proj2 u ζ = 0 := by
  rw [← (proj1_sym ..).eq, ← (proj2_sym ..).eq, ← transpose_mul,
    proj21 h hζ hp, transpose_zero]

theorem proj01 : proj0 u ζ * proj1 u ζ = 0 := by
  rw [← (proj0_sym ..).eq, ← (proj1_sym ..).eq, ← transpose_mul,
    proj10 h hζ hp, transpose_zero]

theorem proj1_idem : proj1 u ζ * proj1 u ζ = proj1 u ζ := by
  change proj1 u ζ * (1 - proj0 u ζ - proj2 u ζ) = _
  rw [Matrix.mul_sub, Matrix.mul_sub, proj12 h hζ hp, proj10 h hζ hp,
    sub_zero, sub_zero, Matrix.mul_one]

end

theorem trace_proj0 (h : Good u) (hζ : ζ ≠ 0) : trace (proj0 u ζ) = 4 := by
  rw [proj0, trace_mul_comm, backJ_sJ h hζ, trace_one, Fintype.card_fin]
  norm_num

theorem trace_proj2 (h : Good u) (hζ : ζ ≠ 0) : trace (proj2 u ζ) = 4 := by
  rw [proj2, trace_mul_comm, sC_backC h hζ, trace_one, Fintype.card_fin]
  norm_num

theorem trace_proj1 (h : Good u) (hζ : ζ ≠ 0) : trace (proj1 u ζ) = 2 := by
  rw [proj1, trace_sub, trace_sub, trace_one, Fintype.card_fin,
    trace_proj0 h hζ, trace_proj2 h hζ]
  norm_num

theorem sC_smul (u) (r : ℝ) (ζ) : sC u (r • ζ) = r • sC u ζ := by
  rw [sC, lorenz_smul, Matrix.smul_mul]
  rfl

theorem sJ_smul (u) (r : ℝ) (ζ) : sJ u (r • ζ) = r • sJ u ζ := by
  rw [sJ, symGauge_smul, Matrix.smul_mul, Matrix.mul_smul]
  rfl

theorem backJ_smul (u) (r : ℝ) (ζ) : backJ u (r • ζ) = r⁻¹ • backJ u ζ := by
  rw [backJ, sJ_smul, leftInv_smul]
  rfl

theorem backC_smul (u) (r : ℝ) (ζ) : backC u (r • ζ) = r⁻¹ • backC u ζ := by
  rw [backC, sC_smul, transpose_smul, leftInv_smul, transpose_smul]
  rfl

theorem proj0_smul (u) {r : ℝ} (hr : r ≠ 0) (ζ) : proj0 u (r • ζ) = proj0 u ζ := by
  rw [proj0, sJ_smul, backJ_smul, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hr]
  rfl

theorem proj2_smul (u) {r : ℝ} (hr : r ≠ 0) (ζ) : proj2 u (r • ζ) = proj2 u ζ := by
  rw [proj2, sC_smul, backC_smul, Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ hr]
  rfl

theorem proj1_smul (u) {r : ℝ} (hr : r ≠ 0) (ζ) : proj1 u (r • ζ) = proj1 u ζ := by
  rw [proj1, proj0_smul u hr, proj2_smul u hr]
  rfl

variable {u : E → G} {ζ : E → X}

theorem sC_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => sC (u y) (ζ y)) x := by
  unfold sC
  smooth_at [lorenz_cd, body_cd, lift_cd]
  exact h.det_ne

theorem sJ_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x) :
    ContDiffAt ℝ n (fun y => sJ (u y) (ζ y)) x := by
  unfold sJ
  smooth_at [lift_cd, symGauge_cd, body_cd]
  exact lift_det _

theorem tt_cd (hu : ContDiffAt ℝ n u x) (h : Good (u x)) :
    ContDiffAt ℝ n (fun y => tt (u y)) x := by
  unfold tt
  smooth_at [dvol_cd, body_cd, lift_cd, dewitt_cd]
  · exact h.det_ne
  · exact (dvol_pos h.det_ne).ne'

theorem backJ_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (u x)) (hne : ζ x ≠ 0) :
    ContDiffAt ℝ n (fun y => backJ (u y) (ζ y)) x :=
  leftInv_cd (sJ_cd hu hζ) (sJ_inj h hne)

theorem backC_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (u x)) (hne : ζ x ≠ 0) :
    ContDiffAt ℝ n (fun y => backC (u y) (ζ y)) x :=
  (leftInv_cd (sC_cd hu hζ h).matrix_transpose (sC_transpose_inj h hne)).matrix_transpose

theorem proj0_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (u x)) (hne : ζ x ≠ 0) :
    ContDiffAt ℝ n (fun y => proj0 (u y) (ζ y)) x :=
  (sJ_cd hu hζ).matrix_mul (backJ_cd hu hζ h hne)

theorem proj2_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (u x)) (hne : ζ x ≠ 0) :
    ContDiffAt ℝ n (fun y => proj2 (u y) (ζ y)) x :=
  (backC_cd hu hζ h hne).matrix_mul (sC_cd hu hζ h)

theorem proj1_cd (hu : ContDiffAt ℝ n u x) (hζ : ContDiffAt ℝ n ζ x)
    (h : Good (u x)) (hne : ζ x ≠ 0) :
    ContDiffAt ℝ n (fun y => proj1 (u y) (ζ y)) x :=
  (contDiffAt_const.sub (proj0_cd hu hζ h hne)).sub (proj2_cd hu hζ h hne)

end Flag

/-! ## Symbol identifications -/

section
open scoped TensorRing.Gen

theorem lorenz_self {g : G} (hg : (mat g).det ≠ 0) (ζ) :
    lorenz g ζ *ᵥ g = -ζ := by
  rw [lorenz_formula hg, mv_inv hg, tr_self hg]
  module

theorem gaugePrincipal_eq_sum {g : G} (hg : (mat g).det ≠ 0) (d : Ix → G) :
    PDE.Ein.gaugePrincipal (mat g) (fun i => mat (d i)) =
      ∑ i, lorenz g (Pi.single i 1) *ᵥ d i := by
  simp only [lorenz_formula hg, mulVec_single_one, Finset.sum_sub_distrib,
    ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single (f := fun i => tr g (d i) / 2)]
  funext j
  simp only [PDE.Ein.gaugePrincipal, Pi.sub_apply, Finset.sum_apply, tr_eq,
    mulVec, dotProduct, col_apply]
  simp only [mat_apply]
  tensor_ring! [(isSymm_mat g).inv.apply, show ∀ i a b, d i (ix a b) = d i (ix b a)
    from fun i => apply_ix_swap (d i)]

theorem state_snd (z : Z) (i) :
    (state z).2 i = (lift z.2.1 *ᵥ z.2.2 i) + z.1.2.1.1 i • body z.2.1 := by
  simp only [lift_mulVec, state, rho, add_smul]
  abel

theorem H_sum {z : Z} (h : Good z.2.1) :
    H z = (∑ i, sC z.2.1 (Pi.single i 1) *ᵥ z.2.2 i) - z.1.2.1.1 := by
  unfold H m0 m1
  change PDE.Ein.gaugePrincipal (mat (body z.2.1)) _ = _
  rw [gaugePrincipal_eq_sum h.det_ne (state z).2]
  simp only [state_snd, mulVec_add, Finset.sum_add_distrib, mulVec_smul,
    lorenz_self h.det_ne, smul_neg, Finset.sum_neg_distrib, ← Pi.single_smul,
    smul_eq_mul, mul_one, Finset.univ_sum_single, mulVec_mulVec]
  rfl

theorem C_sum {z : Z} (h : Good z.2.1) :
    C z = (∑ i, sC z.2.1 (Pi.single i 1) *ᵥ z.2.2 i) +
      (gaugeBase z.1.1.1 (mat (body z.2.1)) - z.1.2.1.1) := by
  rw [C_eq, H_sum h, sub_add_eq_add_sub, add_sub_assoc]
  rfl

theorem fderiv_C {z : Z} (h : Good z.2.1) (d) :
    fderiv ℝ C z (0, 0, d) = ∑ i, sC z.2.1 (Pi.single i 1) *ᵥ d i := by
  have hc : DifferentiableAt ℝ C z :=
    (C_cd (n := 1) contDiffAt_id h).differentiableAt one_ne_zero
  refine fderiv_affine hc fun t => ?_
  have e : z + t • ((0, 0, d) : Z) = (z.1, z.2.1, z.2.2 + t • d) :=
    Prod.ext (by simp) (Prod.ext (by simp) rfl)
  rw [e, C_sum h, C_sum (z := (z.1, z.2.1, z.2.2 + t • d)) h]
  simp only [Pi.add_apply, Pi.smul_apply, mulVec_add, mulVec_smul,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [add_right_comm]

theorem C_symbol {z : Z} (h : Good z.2.1) (ζ : X) (k : G) :
    fderiv ℝ C z (0, 0, fun i => ζ i • k) = sC z.2.1 ζ *ᵥ k := by
  rw [fderiv_C h]
  simp only [sC, ← mulVec_mulVec, mulVec_smul,
    ← smul_mulVec, ← sum_mulVec, sum_lorenz]

theorem J_symbol (z : Z) (ζ v : X) :
    J z (0, fun i => ζ i • v) = sJ z.2.1 ζ *ᵥ v := by
  simp only [J_apply, lie, Pi.zero_apply, zero_smul, zero_add, mulVec_smul]
  simp only [← smul_mulVec, ← sum_mulVec, sum_symGauge, sJ, ← mulVec_mulVec]
  rfl

end

/-! ## Damping certificate

Here we define the pointwise certificate we will use. The transport identification,
as well as existence by amplification, will be proved separately.

These are rates in coordinate time for the auxiliary wave operators on covectors
and vectors, acting on amplitudes using the half-order transport **with a scalar
weight** (multiply amplitudes by
`exp(θ / 2) * sqrt(dvol(body u) * den u)`). `g` is `body u` or a conformal multiple.
All dependence on derivatives is through `b`, the contracted physical Christoffel
with index lowered (`H`, or equivalently constraint minus gauge base). The certificate
uses escaping energies independent of frequency.
-/

def rayVec (g : G) (ζ : X) : X := (mat g)⁻¹ *ᵥ ζ

def rayVel (g : G) (ζ : X) : X :=
  (rayVec g ζ 0)⁻¹ • rayVec g ζ

def rateC (s : Settings) (g : G) (b ζ c : X) : X :=
  (2 * rayVec g ζ 0)⁻¹ • ((b ⬝ᵥ rayVec g c) • ζ +
    (2 : ℝ) • (lorenz g ζ *ᵥ ten (feed s (mat g) c)))

def rateX (s : Settings) (g : G) (b ζ v : X) : X :=
  (2 * rayVec g ζ 0)⁻¹ •
    (-((b ⬝ᵥ rayVec g ζ) • v) -
      (mat g)⁻¹ *ᵥ ((b ⬝ᵥ v) • ζ + gBase s g (symGauge ζ *ᵥ mat g *ᵥ v)))

def decayTest (e de : M) (v dv : X) : ℝ :=
  80 * bil e v v + bil de v v + bil e v dv + bil e dv v

abbrev Energies := M × M

def energyDrift (e : Jet1 Energies) (v : X) : Energies :=
  ∑ i, v i • e.2 i

/-- Pointwise damping certificate, taking `c` for the value of the constraint.
`e` is a jet of two energies (only their symmetric parts matter). -/
structure Damped (s : Settings) (g : G) (c : X) (e : Jet1 Energies) : Prop where
  sliced : Sliced (mat g)
  posC : ∀ v, v ≠ 0 → 0 < bil e.1.1 v v
  posX : ∀ v, v ≠ 0 → 0 < bil e.1.2 v v
  decayC : ∀ ζ, ζ ≠ 0 → quadChar g ζ = 0 → ∀ v, v ≠ 0 →
    decayTest e.1.1 (energyDrift e (rayVel g ζ)).1 v
      (rateC s g (c - gaugeBase s (mat g)) ζ v) < 0
  decayX : ∀ ζ, ζ ≠ 0 → quadChar g ζ = 0 → ∀ v, v ≠ 0 →
    decayTest e.1.2 (energyDrift e (rayVel g ζ)).2 v
      (rateX s g (c - gaugeBase s (mat g)) ζ v) < 0

/-- Positive definite energies obtained by flipping signature at a timelike vector. -/
def flipped (g : G) (v : X) : Energies :=
  let t := mat g *ᵥ v
  let r := 2 / (v ⬝ᵥ t)
  ((mat g)⁻¹ - r • vecMulVec v v, mat g - r • vecMulVec t t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced
