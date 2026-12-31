module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The far strip: double null coordinates

Global coordinates `x = (Y, ζ)`, with `ζ = exp(-t) • θ ≠ 0`. See CLK W1–3
for the corresponding Wide far problem (`Y` corresponds to their `Y`,
`u - 1` to their `u`). The conformal metric `h` is in a double null gauge, with
optical functions `t` and `y = exp(t) * Y`. Future direction is increasing
`t` and decreasing `y`; `y=0` is Scri. We also use stereographic local patches,
with coordinates `z=(Y,t,a)` and `θ` the stereo parameterization at `a`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open _root_.Set _root_.Filter Topology
open scoped Matrix Matrix.Norms.Elementwise _root_.ContDiff

/-- Optical label, logarithmic time. -/
def t (x : V 4) : ℝ := -Real.log (rad (sp x))

/-- Optical label, Bondi-scale. -/
def u (x : V 4) : ℝ := 1 - rad (sp x)

/-- Defining function for Scri, optical. -/
def y (x : V 4) : ℝ := Real.exp (t x) * x 0

def dt (x : V 4) : V 4 := fun i => pd i t x
def dy (x : V 4) : V 4 := fun i => pd i y x

/-- Pointwise algebraic DN gauge. `∂Y` is null with `dt(∂Y)=0`, hence
aligned with `grad t`. -/
structure DN (m : Mat 4 4) (x : V 4) : Prop extends Lorentz m where
  sp_ne : sp x ≠ 0
  null_t : bil m⁻¹ (dt x) (dt x) = 0
  null_y : bil m⁻¹ (dy x) (dy x) = 0
  pos : 0 < bil m⁻¹ (dt x) (dy x)
  null_Y : m 0 0 = 0

/-- Future direction. -/
def cone (m : Mat 4 4) (x : V 4) : Cone 4 := Cone.ofTemporal m (dt x - dy x)

/-- Physical metric associated with a conformal metric. -/
def phys (h : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 := (y x)⁻¹ ^ 2 • h x

/-- Stereographic parameterization (local to global). -/
def stereo (b : Bool) (z : V 4) : V 4 :=
  tx (z 0) (Real.exp (-z 1) • sph.param b (sp (sp z)))

def toStereo (b : Bool) (x : V 4) : V 4 :=
  tx (x 0) (tx (t x) (sph.proj b (dir (sp x))))

def stereoDom (b : Bool) : Set (V 4) :=
  {x | sp x ≠ 0 ∧ sph.denom b (dir (sp x)) ≠ 0}

/-- Metric in local coordinates. -/
def localMetric (b : Bool) (h : V 4 → Mat 4 4) : V 4 → Mat 4 4 :=
  Coord.pullback (stereo b) h

/-- Screen part of the local metric. -/
def σ (m : Mat 4 4) : Mat 2 2 :=
  m.submatrix (fun i => i.succ.succ) (fun j => j.succ.succ)

/-- Lapse. -/
def f (m : Mat 4 4) : ℝ := m 0 1

/-- Shift. -/
def bsh (m : Mat 4 4) : V 2 := -((σ m)⁻¹ *ᵥ sp (sp (m 1)))

/-- DN shape in local coordinates. -/
def form (Y F : ℝ) (s : Mat 2 2) (b : V 2) (v w : V 4) : ℝ :=
  F * (v 1 * (w 0 + Y * w 1) + (v 0 + Y * v 1) * w 1) +
    bil s (sp (sp v) - v 1 • b) (sp (sp w) - w 1 • b)

structure Shape (m : Mat 4 4) (Y : ℝ) : Prop where
  f_pos : 0 < f m
  posDef : (σ m).PosDef
  bil_eq (v w : V 4) : bil m v w = form Y (f m) (σ m) (bsh m) v w

/-- Convert logarithmic time to spatial scale. -/
theorem exp_neg_t {x : V 4} (hx : sp x ≠ 0) :
    Real.exp (-t x) = rad (sp x) := by
  rw [t, neg_neg, Real.exp_log (rad_pos_iff.mpr hx)]

theorem u_eq {x : V 4} (hx : sp x ≠ 0) :
    u x = 1 - Real.exp (-t x) := by rw [u, exp_neg_t hx]

theorem y_pos {x : V 4} : 0 < y x ↔ 0 < x 0 :=
  mul_pos_iff_of_pos_left (Real.exp_pos _)

theorem y_nonneg {x : V 4} : 0 ≤ y x ↔ 0 ≤ x 0 :=
  mul_nonneg_iff_of_pos_left (Real.exp_pos _)

theorem y_eq_zero {x : V 4} : y x = 0 ↔ x 0 = 0 := by
  simp [y, Real.exp_ne_zero]

theorem isOpen_domain : IsOpen {x : V 4 | sp x ≠ 0} :=
  isOpen_ne_fun continuous_sp continuous_const

variable {k : ℕ∞ω} {x : V 4}

theorem contDiffAt_t (hx : sp x ≠ 0) : ContDiffAt ℝ k t x :=
  (((contDiffAt_rad hx).comp x contDiff_sp.contDiffAt).log
    (rad_pos_iff.mpr hx).ne').neg

theorem contDiffAt_u (hx : sp x ≠ 0) : ContDiffAt ℝ k u x :=
  contDiffAt_const.sub ((contDiffAt_rad hx).comp x contDiff_sp.contDiffAt)

theorem contDiffAt_y (hx : sp x ≠ 0) : ContDiffAt ℝ k y x :=
  (contDiffAt_t hx).exp.mul (contDiff_apply ..).contDiffAt

section
variable (b : Bool) (z : V 4)

@[simp]
theorem stereo_zero : stereo b z 0 = z 0 := rfl

theorem sp_stereo :
    sp (stereo b z) = Real.exp (-z 1) • sph.param b (sp (sp z)) :=
  sp_tx ..

@[simp]
theorem rad_stereo : rad (sp (stereo b z)) = Real.exp (-z 1) := by
  rw [sp_stereo, rad_smul, abs_of_pos (Real.exp_pos _),
    rad_eq_one.mpr (sph.param_unit ..), mul_one]

theorem sp_stereo_ne_zero : sp (stereo b z) ≠ 0 :=
  rad_pos_iff.mp (by rw [rad_stereo]; exact Real.exp_pos _)

@[simp]
theorem dir_stereo : dir (sp (stereo b z)) = sph.param b (sp (sp z)) := by
  rw [sp_stereo, dir_smul (Real.exp_pos _), dir_eq (rad_eq_one.mpr (sph.param_unit ..))]

@[simp]
theorem t_stereo : t (stereo b z) = z 1 := by rw [t, rad_stereo, Real.log_exp, neg_neg]

theorem u_stereo : u (stereo b z) = 1 - Real.exp (-z 1) := by rw [u, rad_stereo]

theorem y_stereo : y (stereo b z) = Real.exp (z 1) * z 0 := by rw [y, t_stereo, stereo_zero]

theorem stereo_mem : stereo b z ∈ stereoDom b :=
  ⟨sp_stereo_ne_zero b z,
    by rw [dir_stereo, sph.denom_param]; exact (sph.factor_pos _).ne'⟩

@[simp]
theorem toStereo_stereo : toStereo b (stereo b z) = z := by
  rw [toStereo, stereo_zero, t_stereo, dir_stereo, sph.proj_param]
  change tx (z 0) (tx (sp z 0) (sp (sp z))) = z
  rw [tx_sp, tx_sp]

@[simp]
theorem toStereo_zero (x : V 4) : toStereo b x 0 = x 0 := rfl

@[simp]
theorem toStereo_one (x : V 4) : toStereo b x 1 = t x := rfl

theorem ang_toStereo (x : V 4) :
    sp (sp (toStereo b x)) = sph.proj b (dir (sp x)) := by
  rw [toStereo, sp_tx, sp_tx]

theorem contDiff_stereo : ContDiff ℝ k (stereo b) :=
  (contDiff_apply ..).tx ((contDiff_apply ..).neg.exp.smul
    ((sph.contDiff_param ..).comp contDiff_sp.sp))

end

theorem stereo_toStereo {b : Bool} (hx : x ∈ stereoDom b) : stereo b (toStereo b x) = x := by
  rw [stereo, toStereo_zero, toStereo_one, ang_toStereo, exp_neg_t hx.1,
    sph.param_proj b (rad_eq_one.mp (rad_dir hx.1)) hx.2, rad_smul_dir, tx_sp]

theorem contDiffAt_toStereo {b : Bool} (hx : x ∈ stereoDom b) :
    ContDiffAt ℝ k (toStereo b) x :=
  (contDiff_apply ..).contDiffAt.tx ((contDiffAt_t hx.1).tx
    ((sph.contDiffAt_proj _ k hx.2).comp x ((contDiffAt_dir hx.1).comp x contDiff_sp.contDiffAt)))

theorem isOpen_stereoDom (b : Bool) : IsOpen (stereoDom b) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have h : ContinuousAt (fun x : V 4 => sph.denom b (dir (sp x))) x :=
    ((sph.contDiff_denom b 0).contDiffAt.comp x
      ((contDiffAt_dir hx.1).comp x contDiff_sp.contDiffAt)).continuousAt
  exact inter_mem (isOpen_domain.mem_nhds hx.1) (h.eventually_ne hx.2)

def stereoHomeo (b : Bool) : OpenPartialHomeomorph (V 4) (V 4) where
  toFun := stereo b
  invFun := toStereo b
  source := univ
  target := stereoDom b
  map_source' z _ := stereo_mem b z
  map_target' _ _ := mem_univ _
  left_inv' z _ := toStereo_stereo b z
  right_inv' _ := stereo_toStereo
  open_source := isOpen_univ
  open_target := isOpen_stereoDom b
  continuousOn_toFun := (contDiff_stereo (k := 0) b).continuous.continuousOn
  continuousOn_invFun _ hx := (contDiffAt_toStereo (k := 0) hx).continuousAt.continuousWithinAt

theorem stereo_cover (hx : sp x ≠ 0) :
    ∃ b z, stereo b z = x ∧ ‖sp (sp z)‖ ≤ 1 := by
  let p : sph.Points 2 := ⟨dir (sp x), rad_eq_one.mp (rad_dir hx)⟩
  let b := sph.side p
  have hd : 1 ≤ sph.denom b p.val := sph.denom_side p
  have he : sph.denom b p.val ≠ 0 := (zero_lt_one.trans_le hd).ne'
  refine ⟨b, toStereo b x, stereo_toStereo ⟨hx, he⟩, ?_⟩
  rw [ang_toStereo]
  let a := sph.proj b p.val
  apply (norm_le_rad a).trans
  have : 1 ≤ sph.factor a := (sph.factor_proj b p.property he).symm ▸ hd
  rw [sph.factor, le_div_iff₀ (sph.one_add_dot_pos _)] at this
  nlinarith [rad_sq a, rad_nonneg a]

/-- Lapse computed globally. -/
def lapse (m : Mat 4 4) (x : V 4) : ℝ :=
  Real.exp (t x) / bil m⁻¹ (dt x) (dy x)

/-- Normalized null generator: `dt(N)=1`. -/
def N (m : Mat 4 4) (x : V 4) : V 4 :=
  (bil m⁻¹ (dt x) (dy x))⁻¹ • (m⁻¹ *ᵥ dy x)

theorem differentiableAt_t (hx : sp x ≠ 0) : DifferentiableAt ℝ t x :=
  (contDiffAt_t hx).differentiableAt one_ne_zero

theorem differentiableAt_u (hx : sp x ≠ 0) : DifferentiableAt ℝ u x :=
  (contDiffAt_u hx).differentiableAt one_ne_zero

theorem differentiableAt_y (hx : sp x ≠ 0) : DifferentiableAt ℝ y x :=
  (contDiffAt_y hx).differentiableAt one_ne_zero

theorem fderiv_t (x v : V 4) : fderiv ℝ t x v = dt x ⬝ᵥ v := by
  rw [dotProduct_comm]
  exact fderiv_apply_eq_sum_pd ..

theorem fderiv_y (x v : V 4) : fderiv ℝ y x v = dy x ⬝ᵥ v := by
  rw [dotProduct_comm]
  exact fderiv_apply_eq_sum_pd ..

theorem dy_dot (hx : sp x ≠ 0) (v : V 4) :
    dy x ⬝ᵥ v = Real.exp (t x) * (v 0 + x 0 * (dt x ⬝ᵥ v)) := by
  rw [← fderiv_y]
  have h := ((differentiableAt_t hx).hasFDerivAt.exp.mul (hasFDerivAt_apply (𝕜 := ℝ) 0 x)).fderiv
  change fderiv ℝ y x = _ at h
  simp [h, fderiv_t]
  ring

theorem dt_dot (hx : sp x ≠ 0) (v : V 4) :
    dt x ⬝ᵥ v = -(sp x ⬝ᵥ sp v) / rad (sp x) ^ 2 := by
  rw [← fderiv_t]
  have h := ((((differentiableAt_rad hx).hasFDerivAt.comp x (spCLM 3).hasFDerivAt).log
    (rad_pos_iff.mpr hx).ne').neg).fderiv
  change fderiv ℝ t x = _ at h
  simp [h, Function.comp_apply, spCLM_apply, fderiv_rad hx, dir, smul_dotProduct]
  ring

theorem dt_zero (hx : sp x ≠ 0) : dt x 0 = 0 := by
  simpa [sp_single_zero] using dt_dot hx (Pi.single 0 1)

theorem dy_zero (hx : sp x ≠ 0) : dy x 0 = Real.exp (t x) := by
  simpa [dt_zero hx] using dy_dot hx (Pi.single 0 1)

theorem contDiffAt_dt (hx : sp x ≠ 0) : ContDiffAt ℝ k dt x :=
  contDiffAt_pi.mpr fun _ =>
    ((contDiffAt_t hx).fderiv_right (le_refl (k+1))).clm_apply contDiffAt_const

theorem contDiffAt_dy (hx : sp x ≠ 0) : ContDiffAt ℝ k dy x :=
  contDiffAt_pi.mpr fun _ =>
    ((contDiffAt_y hx).fderiv_right (le_refl (k+1))).clm_apply contDiffAt_const

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
