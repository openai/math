module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Cartesian annulus coordinates for boosted charts

Device to use Cartesian charts even in the two boosts of ADh and ADi.
A bounded time/radial rectangle times a sphere of very large radius.
A point is tagged by three quantities:

* U (retarded time)
* D (depth — X in ADh, Z in ADi)
* θ (direction on the sphere).

The tag space is represented in V4 by the array (U, (1+D)•θ).
Here D > -1; for estimates we use bounded tags with D bounded
away from -1. The PDE coordinates are Cartesian, the spatial
radius having become very large. With a choice of frame
(`Rig`, fixing affine coordinates T,L on the U,D plane) and small
scale α, they are

    q = (T, (α⁻¹ + L)•θ)

Here and below, PEC coordinates will mean the latter coordinates,
for evolution in T and in particular for the solve through reflection.
So one global chart in each boost, even if some steps of the PDE
proof use stereographic patches. (PEC: an analogy with a perfectly
conducting boundary.)

For estimates expressed in PEC components, the derivative bounds
are generally taken still on tag space (conormal type — angle
derivatives not rescaled). PEC derivatives are then under control
too, even gaining a factor α for angular derivatives taken in unit
slots. The key is that the tag differential, evaluated as a function
of the tag and α, extends smoothly to α = 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

@[expose] public section
noncomputable section

open Set Filter
open Ultra
open scoped Topology ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-- Depth (X or Z) on tag space. -/
def depth (p : V 4) : ℝ := radius p - 1

/-- A tag. -/
def label (u d : ℝ) (θ : V 3) : V 4 := tx u ((1 + d) • θ)

/-- A frame; choice of origin b, normalization C (positive) and parameter t.
The two choices in use will be

* C large standard, t = 1/(2C), to have -dT²+dL² = 2 dU dX
* C = t = 1, so T = U-b-Z and L = -Z.
-/
structure Rig where
  C : ℝ
  t : ℝ
  b : ℝ

namespace Rig

variable (A : Rig)

/-- Time in PEC coordinates, from tag. -/
def T (p : V 4) : ℝ := A.t * (p 0 - A.b) - A.C * depth p

/-- Radius minus nominal radius, from tag. -/
def L (p : V 4) : ℝ := A.T p - A.C⁻¹ * (p 0 - A.b)

/-- Spatial radius in PEC coordinates, from tag. -/
def R (α : ℝ) (p : V 4) : ℝ := α⁻¹ + A.L p

/-- PEC coordinates, from tag. -/
def cast (α : ℝ) (p : V 4) : V 4 := tx (A.T p) (A.R α p • angle p)

/-- L in PEC coordinates. -/
def readL (α : ℝ) (q : V 4) := radius q - α⁻¹

/-- Retarded time in PEC coordinates. -/
def U (α : ℝ) (q : V 4) := A.b + A.C * (q 0 - readL α q)

/-- Depth in PEC coordinates. -/
def D (α : ℝ) (q : V 4) := A.t * (q 0 - readL α q) - A.C⁻¹ * q 0

/-- Tag of a PEC point. -/
def tag (α : ℝ) (q : V 4) : V 4 := label (A.U α q) (A.D α q) (angle q)

end Rig

/-! ## Basic polar API -/

variable {p q : V 4} {θ : V 3} {u d α : ℝ} {k : ℕ∞ω}

lemma radius_pos : 0 < radius p ↔ sp p ≠ 0 := rad_pos_iff

lemma rad_angle (hp : 0 < radius p) : rad (angle p) = 1 := rad_dir (radius_pos.mp hp)

@[simp] lemma radius_smul_angle (p : V 4) : radius p • angle p = sp p := rad_smul_dir _

@[simp] lemma radius_tx (u : ℝ) (x : V 3) : radius (tx u x) = rad x := by
  rw [radius, sp_tx]

@[simp] lemma angle_tx (u : ℝ) (x : V 3) : angle (tx u x) = dir x := by
  rw [angle, sp_tx]

@[simp] lemma label_zero (u d : ℝ) (θ : V 3) : label u d θ 0 = u := tx_zero ..

lemma angle_label (hd : 0 < 1 + d) (hθ : rad θ = 1) : angle (label u d θ) = θ := by
  rw [label, angle_tx, dir_smul hd, dir_eq hθ]

lemma radius_label (hd : 0 < 1 + d) (hθ : rad θ = 1) :
    radius (label u d θ) = 1 + d := by
  rw [label, radius_tx, rad_smul, abs_of_pos hd, hθ, mul_one]

lemma depth_label (hd : 0 < 1 + d) (hθ : rad θ = 1) :
    depth (label u d θ) = d := by
  rw [depth, radius_label hd hθ, add_sub_cancel_left]

@[simp] lemma one_add_depth (p : V 4) : 1 + depth p = radius p :=
  add_sub_cancel ..

@[simp] lemma label_depth (p : V 4) : label (p 0) (depth p) (angle p) = p := by
  simp [label]

lemma continuous_radius : Continuous radius := continuous_rad.comp continuous_sp

lemma continuous_depth : Continuous depth := continuous_radius.sub continuous_const

lemma near_radius (hp : 0 < radius p) : ∀ᶠ p in 𝓝 p, 0 < radius p :=
  continuous_radius.continuousAt.eventually (lt_mem_nhds hp)

lemma cd_zero : ContDiff ℝ k (fun p : V 4 => p 0) :=
  (ContinuousLinearMap.proj 0 : V 4 →L[ℝ] ℝ).contDiff

lemma cd_radius (hp : 0 < radius p) : ContDiffAt ℝ k radius p :=
  (contDiffAt_rad (radius_pos.mp hp)).comp p contDiff_sp.contDiffAt

lemma cd_angle (hp : 0 < radius p) : ContDiffAt ℝ k angle p :=
  (contDiffAt_dir (radius_pos.mp hp)).comp p contDiff_sp.contDiffAt

lemma cd_depth (hp : 0 < radius p) : ContDiffAt ℝ k depth p :=
  (cd_radius hp).sub contDiffAt_const

lemma fderiv_zero_slot (p v : V 4) : fderiv ℝ (fun p : V 4 => p 0) p v = v 0 := by
  change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) 0) p v = _
  rw [ContinuousLinearMap.fderiv]
  rfl

lemma fderiv_radius (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ radius p v = angle p ⬝ᵥ sp v := by
  change fderiv ℝ (rad ∘ (spCLM 3)) p v = _
  rw [fderiv_comp (f := spCLM 3) _ (differentiableAt_rad (radius_pos.mp hp))
      ((spCLM 3).differentiableAt), (spCLM 3).fderiv, ContinuousLinearMap.comp_apply]
  exact fderiv_rad (radius_pos.mp hp) _

/-- Projection of spatial part onto the screen. -/
def screen (θ : V 3) (v : V 4) : V 3 := sp v - (θ ⬝ᵥ sp v) • θ

lemma fderiv_angle (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ angle p v = (radius p)⁻¹ • screen (angle p) v := by
  change fderiv ℝ (dir ∘ (spCLM 3)) p v = _
  rw [fderiv_comp (f := spCLM 3) _ (differentiableAt_dir (radius_pos.mp hp))
      ((spCLM 3).differentiableAt), (spCLM 3).fderiv, ContinuousLinearMap.comp_apply]
  exact fderiv_dir (radius_pos.mp hp) _

lemma fderiv_depth (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ depth p v = angle p ⬝ᵥ sp v := by
  unfold depth
  rw [fderiv_sub_const, fderiv_radius hp]

lemma fderiv_tx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : ℕ} {g : E → V n} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun x => tx (f x) (g x)) x v =
      tx (fderiv ℝ f x v) (fderiv ℝ g x v) := by
  change fderiv ℝ (txCLE n ∘ (fun x => (f x, g x))) x v = _
  rw [((txCLE n).hasFDerivAt.comp x (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).fderiv]
  rfl

namespace Rig
open SmoothBranching.Extensions

/-! ## Domain and inverse -/

variable {A : Rig}

structure Source (A : Rig) (α : ℝ) (p : V 4) : Prop where
  C : A.C ≠ 0
  pos : 0 < radius p
  R : 0 < A.R α p

structure Target (A : Rig) (α : ℝ) (q : V 4) : Prop where
  C : A.C ≠ 0
  pos : 0 < radius q
  D : 0 < 1 + A.D α q

@[simp] lemma cast_zero (A : Rig) (α : ℝ) (p : V 4) : A.cast α p 0 = A.T p := tx_zero ..

@[simp] lemma tag_zero (A : Rig) (α : ℝ) (q : V 4) : A.tag α q 0 = A.U α q := label_zero ..

namespace Source
variable (h : A.Source α p)
include h

lemma radius_cast : radius (A.cast α p) = A.R α p := by
  rw [cast, radius_tx, rad_smul, abs_of_pos h.R, rad_angle h.pos, mul_one]

lemma angle_cast : angle (A.cast α p) = angle p := by
  rw [cast, angle_tx, dir_smul h.R, dir_eq (rad_angle h.pos)]

lemma readL_cast : readL α (A.cast α p) = A.L p := by
  rw [readL, h.radius_cast, Rig.R, add_sub_cancel_left]

lemma U_cast : A.U α (A.cast α p) = p 0 := by
  rw [U, cast_zero, h.readL_cast, L, sub_sub_cancel, mul_inv_cancel_left₀ h.C, add_sub_cancel]

lemma D_cast : A.D α (A.cast α p) = depth p := by
  rw [D, cast_zero, h.readL_cast, L, sub_sub_cancel, T,
    mul_sub _ _ (A.C * depth p), inv_mul_cancel_left₀ h.C, mul_left_comm A.t, sub_sub_cancel]

lemma tag_cast : A.tag α (A.cast α p) = p := by
  rw [tag, h.U_cast, h.D_cast, h.angle_cast, label_depth]

lemma target : A.Target α (A.cast α p) where
  C := h.C
  pos := h.radius_cast.symm ▸ h.R
  D := by rw [h.D_cast, one_add_depth]; exact h.pos

end Source

namespace Target
variable (h : A.Target α q)
include h

lemma angle_tag : angle (A.tag α q) = angle q :=
  angle_label h.D (rad_angle h.pos)

lemma radius_tag : radius (A.tag α q) = 1 + A.D α q :=
  radius_label h.D (rad_angle h.pos)

lemma depth_tag : depth (A.tag α q) = A.D α q :=
  depth_label h.D (rad_angle h.pos)

lemma T_tag : A.T (A.tag α q) = q 0 := by
  rw [T, tag_zero, h.depth_tag, Rig.D, U, add_sub_cancel_left,
    mul_sub _ _ (A.C⁻¹ * _), mul_inv_cancel_left₀ h.C, mul_left_comm A.t, sub_sub_cancel]

lemma L_tag : A.L (A.tag α q) = readL α q := by
  rw [L, h.T_tag, tag_zero, U, add_sub_cancel_left, inv_mul_cancel_left₀ h.C, sub_sub_cancel]

lemma R_tag : A.R α (A.tag α q) = radius q := by
  rw [R, h.L_tag, readL, add_sub_cancel]

lemma cast_tag : A.cast α (A.tag α q) = q := by
  simp only [cast, h.T_tag, h.R_tag, h.angle_tag, radius_smul_angle, tx_sp]

lemma source : A.Source α (A.tag α q) :=
  ⟨h.C, by rw [h.radius_tag]; exact h.D, by rw [h.R_tag]; exact h.pos⟩

end Target

/-! ## Smoothness -/

section
variable (A : Rig)

lemma cd_T (hp : 0 < radius p) : ContDiffAt ℝ k A.T p :=
  (contDiffAt_const.mul (cd_zero.contDiffAt.sub contDiffAt_const)).sub
    (contDiffAt_const.mul (cd_depth hp))

lemma cd_L (hp : 0 < radius p) : ContDiffAt ℝ k A.L p :=
  (A.cd_T hp).sub (contDiffAt_const.mul (cd_zero.contDiffAt.sub contDiffAt_const))

lemma cd_R (hp : 0 < radius p) : ContDiffAt ℝ k (A.R α) p :=
  contDiffAt_const.add (A.cd_L hp)

lemma cd_cast (hp : 0 < radius p) : ContDiffAt ℝ k (A.cast α) p :=
  (A.cd_T hp).tx ((A.cd_R hp).smul (cd_angle hp))

lemma cd_readL (hq : 0 < radius q) : ContDiffAt ℝ k (readL α) q :=
  (cd_radius hq).sub contDiffAt_const

lemma cd_U (hq : 0 < radius q) : ContDiffAt ℝ k (A.U α) q :=
  contDiffAt_const.add (contDiffAt_const.mul (cd_zero.contDiffAt.sub (cd_readL hq)))

lemma cd_D (hq : 0 < radius q) : ContDiffAt ℝ k (A.D α) q :=
  (contDiffAt_const.mul (cd_zero.contDiffAt.sub (cd_readL hq))).sub
    (contDiffAt_const.mul cd_zero.contDiffAt)

lemma cd_tag (hq : 0 < radius q) : ContDiffAt ℝ k (A.tag α) q :=
  (A.cd_U hq).tx ((contDiffAt_const.add (A.cd_D hq)).smul (cd_angle hq))

end

lemma Source.eventually (h : A.Source α p) : ∀ᶠ y in 𝓝 p, A.Source α y := by
  filter_upwards [near_radius h.pos, (A.cd_R (k := 0) h.pos).continuousAt.eventually
    (lt_mem_nhds h.R)] with y hy hy'
  exact ⟨h.C, hy, hy'⟩

lemma Target.eventually (h : A.Target α q) : ∀ᶠ y in 𝓝 q, A.Target α y := by
  filter_upwards [near_radius h.pos,
    (continuousAt_const.add (A.cd_D (k := 0) h.pos).continuousAt).eventually
    (lt_mem_nhds h.D)] with y hy hy'
  exact ⟨h.C, hy, hy'⟩

/-- The coordinate change as a partial homeomorphism. -/
def chart (A : Rig) (α : ℝ) : OpenPartialHomeomorph (V 4) (V 4) where
  toFun := A.cast α
  invFun := A.tag α
  source := {p | A.Source α p}
  target := {q | A.Target α q}
  map_source' _ h := h.target
  map_target' _ h := h.source
  left_inv' _ h := h.tag_cast
  right_inv' _ h := h.cast_tag
  open_source := isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
  open_target := isOpen_iff_mem_nhds.mpr fun _ h => h.eventually
  continuousOn_toFun _ h := (A.cd_cast (k := 0) h.pos).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (A.cd_tag (k := 0) h.pos).continuousAt.continuousWithinAt

lemma Source.map_nhds (h : A.Source α p) :
    map (A.cast α) (𝓝 p) = 𝓝 (A.cast α p) :=
  (A.chart α).map_nhds_eq h

lemma Target.map_nhds (h : A.Target α q) :
    map (A.tag α) (𝓝 q) = 𝓝 (A.tag α q) :=
  (A.chart α).symm.map_nhds_eq h

/-! ## Coordinate vectors -/

section
variable (A : Rig)

/-- dU. -/
def dU (θ : V 3) : V 4 := tx A.C ((-A.C) • θ)

/-- Depth differential. -/
def dD (θ : V 3) : V 4 := tx (A.t - A.C⁻¹) ((-A.t) • θ)

/-- Vector in PEC coordinates: increase U at fixed depth and angle. -/
def vU (θ : V 3) : V 4 := tx A.t ((A.t - A.C⁻¹) • θ)

/-- Increase depth at fixed U and angle. -/
def vD (θ : V 3) : V 4 := tx (-A.C) ((-A.C) • θ)

lemma tx_dot (u : ℝ) (x : V 3) (v : V 4) :
    tx u x ⬝ᵥ v = u * v 0 + x ⬝ᵥ sp v := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  rfl

lemma dU_dot (θ : V 3) (v : V 4) : A.dU θ ⬝ᵥ v = A.C * (v 0 - θ ⬝ᵥ sp v) := by
  rw [dU, tx_dot, smul_dotProduct, smul_eq_mul, mul_sub, neg_mul, sub_eq_add_neg]

lemma dD_dot (θ : V 3) (v : V 4) :
    A.dD θ ⬝ᵥ v = A.t * (v 0 - θ ⬝ᵥ sp v) - A.C⁻¹ * v 0 := by
  rw [dD, tx_dot, smul_dotProduct, smul_eq_mul, sub_mul, neg_mul, mul_sub]
  abel

end

lemma dU_vU (hC : A.C ≠ 0) (hθ : rad θ = 1) : A.dU θ ⬝ᵥ A.vU θ = 1 := by
  rw [dU_dot, vU, tx_zero, sp_tx, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ, mul_one,
    sub_sub_cancel, mul_inv_cancel₀ hC]

lemma dU_vD (hθ : rad θ = 1) : A.dU θ ⬝ᵥ A.vD θ = 0 := by
  rw [dU_dot, vD, tx_zero, sp_tx, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ, mul_one,
    sub_self, mul_zero]

lemma dD_vU (hθ : rad θ = 1) : A.dD θ ⬝ᵥ A.vU θ = 0 := by
  rw [dD_dot, vU, tx_zero, sp_tx, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ, mul_one,
    sub_sub_cancel, mul_comm, sub_self]

lemma dD_vD (hC : A.C ≠ 0) (hθ : rad θ = 1) : A.dD θ ⬝ᵥ A.vD θ = 1 := by
  rw [dD_dot, vD, tx_zero, sp_tx, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ, mul_one,
    sub_self, mul_zero, mul_neg, inv_mul_cancel₀ hC, sub_neg_eq_add, zero_add]

lemma screen_vU (hθ : rad θ = 1) : screen θ (A.vU θ) = 0 := by
  rw [screen, vU, sp_tx, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ, mul_one, sub_self]

lemma screen_vD (hθ : rad θ = 1) : screen θ (A.vD θ) = 0 := by
  rw [screen, vD, sp_tx, dotProduct_smul, smul_eq_mul, rad_eq_one.mp hθ, mul_one, sub_self]

lemma radial (hC : A.C ≠ 0) (θ : V 3) (v : V 4) :
    (A.dU θ ⬝ᵥ v) • A.vU θ + (A.dD θ ⬝ᵥ v) • A.vD θ =
    tx (v 0) ((θ ⬝ᵥ sp v) • θ) := by
  rw [vU, vD, ← tx_smul, ← tx_smul, ← tx_add, smul_smul, smul_smul, ← add_smul, dU_dot, dD_dot]
  have ht : A.C * (v 0 - θ ⬝ᵥ sp v) * A.t +
      (A.t * (v 0 - θ ⬝ᵥ sp v) - A.C⁻¹ * v 0) * -A.C = v 0 := by
    rw [mul_neg, mul_comm _ A.C, mul_sub A.C (A.t * _) _, mul_inv_cancel_left₀ hC,
      mul_assoc, mul_comm _ A.t]
    abel
  rw [ht, mul_sub _ A.t, sub_add_eq_add_sub, ht, mul_comm _ A.C⁻¹,
    inv_mul_cancel_left₀ hC, sub_sub_cancel]

lemma split (hC : A.C ≠ 0) (θ : V 3) (v : V 4) :
    (A.dU θ ⬝ᵥ v) • A.vU θ + (A.dD θ ⬝ᵥ v) • A.vD θ + tx 0 (screen θ v) = v := by
  rw [radial hC, ← tx_add, add_zero, screen, add_sub_cancel, tx_sp]

/-! ## Differentials -/

private lemma deriv_zero (q : V 4) : DifferentiableAt ℝ (fun x : V 4 => x 0) q :=
  cd_zero.contDiffAt.differentiableAt one_ne_zero

private lemma deriv_readL (hq : 0 < radius q) :
    DifferentiableAt ℝ (fun x : V 4 => x 0 - readL α x) q :=
  (deriv_zero q).sub ((cd_readL hq).differentiableAt one_ne_zero)

lemma fderiv_readL (hq : 0 < radius q) (v : V 4) :
    fderiv ℝ (readL α) q v = angle q ⬝ᵥ sp v := by
  unfold readL
  rw [fderiv_sub_const, fderiv_radius hq]

section
variable (A : Rig)

lemma fderiv_U (hq : 0 < radius q) (v : V 4) :
    fderiv ℝ (A.U α) q v = A.dU (angle q) ⬝ᵥ v := by
  unfold U
  rw [fderiv_const_add, fderiv_const_mul (deriv_readL hq),
    fderiv_fun_sub (deriv_zero q) ((cd_readL hq).differentiableAt one_ne_zero),
    smul_apply, sub_apply, smul_eq_mul, fderiv_zero_slot, fderiv_readL hq, dU_dot]

lemma fderiv_D (hq : 0 < radius q) (v : V 4) :
    fderiv ℝ (A.D α) q v = A.dD (angle q) ⬝ᵥ v := by
  unfold D
  rw [fderiv_fun_sub ((deriv_readL hq).const_mul _) ((deriv_zero q).const_mul _),
    fderiv_const_mul (deriv_readL hq), fderiv_const_mul (deriv_zero q)]

  rw [fderiv_fun_sub (deriv_zero q) ((cd_readL hq).differentiableAt one_ne_zero),
    sub_apply, smul_apply, sub_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_zero_slot, fderiv_readL hq, dD_dot]

lemma fderiv_tag (hq : 0 < radius q) (v : V 4) :
    fderiv ℝ (A.tag α) q v = tx (A.dU (angle q) ⬝ᵥ v)
      ((A.dD (angle q) ⬝ᵥ v) • angle q +
        (1 + A.D α q) • (radius q)⁻¹ • screen (angle q) v) := by
  have hθ := (cd_angle hq).differentiableAt one_ne_zero
  have hD : DifferentiableAt ℝ (fun x => 1 + A.D α x) q :=
    ((A.cd_D hq).differentiableAt one_ne_zero).const_add _
  unfold tag label
  rw [fderiv_tx ((A.cd_U hq).differentiableAt one_ne_zero) (hD.fun_smul hθ),
    fderiv_fun_smul hD hθ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_const_add, fderiv_angle hq, A.fderiv_U hq, A.fderiv_D hq,
    add_comm ((A.dD _ ⬝ᵥ v) • _)]

lemma fderiv_T (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ A.T p v = A.t * v 0 - A.C * (angle p ⬝ᵥ sp v) := by
  have hb : DifferentiableAt ℝ (fun x : V 4 => x 0 - A.b) p := (deriv_zero p).sub_const _
  have hd := (cd_depth hp).differentiableAt one_ne_zero
  unfold T
  rw [fderiv_fun_sub (hb.const_mul _) (hd.const_mul _), fderiv_const_mul hb, fderiv_const_mul hd,
    fderiv_sub_const, sub_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    fderiv_zero_slot, fderiv_depth hp]

lemma fderiv_L (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ A.L p v = (A.t - A.C⁻¹) * v 0 - A.C * (angle p ⬝ᵥ sp v) := by
  have hb : DifferentiableAt ℝ (fun x : V 4 => x 0 - A.b) p := (deriv_zero p).sub_const _
  unfold L
  rw [fderiv_fun_sub ((A.cd_T hp).differentiableAt one_ne_zero) (hb.const_mul _),
    fderiv_const_mul hb, fderiv_sub_const, sub_apply, smul_apply, smul_eq_mul,
    fderiv_zero_slot, A.fderiv_T hp, sub_mul, sub_right_comm]

lemma fderiv_R (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ (A.R α) p v = (A.t - A.C⁻¹) * v 0 - A.C * (angle p ⬝ᵥ sp v) := by
  unfold R
  rw [fderiv_const_add, A.fderiv_L hp]

lemma fderiv_cast (hp : 0 < radius p) (v : V 4) :
    fderiv ℝ (A.cast α) p v =
      v 0 • A.vU (angle p) + (angle p ⬝ᵥ sp v) • A.vD (angle p) +
        tx 0 (A.R α p • (radius p)⁻¹ • screen (angle p) v) := by
  have hθ := (cd_angle hp).differentiableAt one_ne_zero
  have hR := (A.cd_R (α := α) hp).differentiableAt one_ne_zero
  unfold cast
  rw [fderiv_tx ((A.cd_T hp).differentiableAt one_ne_zero) (hR.fun_smul hθ),
    fderiv_fun_smul hR hθ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    fderiv_angle hp, A.fderiv_T hp, A.fderiv_R hp,
    vU, vD, ← tx_smul, ← tx_smul, ← tx_add, ← tx_add, add_zero,
    smul_smul (v 0), smul_smul (angle p ⬝ᵥ sp v), ← add_smul,
    mul_neg, mul_comm _ A.C, mul_comm (v 0), mul_comm (v 0),
    ← sub_eq_add_neg, ← sub_eq_add_neg, add_comm ((A.R _ _) • _)]

end

/-! ## Differential in the blowup -/

def push (A : Rig) (α : ℝ) (p v : V 4) : V 4 :=
  tx (A.dU (angle p) ⬝ᵥ v)
    ((A.dD (angle p) ⬝ᵥ v) • angle p +
      radius p • (α / (1 + α * A.L p)) • screen (angle p) v)

lemma Source.fderiv_tag_cast (h : A.Source α p) (hα : α ≠ 0) (v : V 4) :
    fderiv ℝ (A.tag α) (A.cast α p) v = A.push α p v := by
  have hR : (A.R α p)⁻¹ = α / (1 + α * A.L p) := by
    have : A.R α p = (1 + α * A.L p) / α := by
      rw [Rig.R, add_div, one_div, mul_comm, mul_div_cancel_right₀ _ hα]
    rw [this, inv_div]
  rw [fderiv_tag _ h.target.pos, h.angle_cast, h.D_cast, h.radius_cast, one_add_depth, hR, push]

lemma push_zero (A : Rig) (p v : V 4) :
    A.push 0 p v = tx (A.dU (angle p) ⬝ᵥ v) ((A.dD (angle p) ⬝ᵥ v) • angle p) := by
  rw [push, zero_div, zero_smul, smul_zero, add_zero]

section
variable (A : Rig)

lemma cd_dU : ContDiff ℝ k A.dU := contDiff_const.tx (contDiff_const.fun_smul contDiff_id)

lemma cd_dD : ContDiff ℝ k A.dD := contDiff_const.tx (contDiff_const.fun_smul contDiff_id)

lemma cd_vU : ContDiff ℝ k A.vU := contDiff_const.tx (contDiff_const.fun_smul contDiff_id)

lemma cd_vD : ContDiff ℝ k A.vD := contDiff_const.tx (contDiff_const.fun_smul contDiff_id)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

lemma cd_dot {n : ℕ} {f g : E → V n}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => f y ⬝ᵥ g y) x :=
  ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg i))

lemma cd_screen {f : E → V 3} {v : E → V 4}
    (hf : ContDiffAt ℝ k f x) (hv : ContDiffAt ℝ k v x) :
    ContDiffAt ℝ k (fun y => screen (f y) (v y)) x :=
  hv.sp.sub ((cd_dot hf hv.sp).smul hf)

lemma cd_push {a : E → ℝ} {f v : E → V 4}
    (ha : ContDiffAt ℝ k a x) (hf : ContDiffAt ℝ k f x) (hv : ContDiffAt ℝ k v x)
    (ha₀ : a x = 0) (hp : 0 < radius (f x)) :
    ContDiffAt ℝ k (fun y => A.push (a y) (f y) (v y)) x := by
  have hθ := (cd_angle hp).comp x hf
  have hscale : ContDiffAt ℝ k (fun y => a y / (1 + a y * A.L (f y))) x :=
    ha.div (contDiffAt_const.add (ha.mul ((A.cd_L hp).comp x hf))) (by simp [ha₀])
  exact (cd_dot (A.cd_dU.comp_contDiffAt _ hθ) hv).tx
    (((cd_dot (A.cd_dD.comp_contDiffAt _ hθ) hv).smul hθ).add
      (((cd_radius hp).comp x hf).smul (hscale.smul (cd_screen hθ hv))))

end

lemma Source.fderiv_of_cast (h : A.Source α p) (hα : α ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : DifferentiableAt ℝ (f ∘ A.cast α) p) (v : V 4) :
    fderiv ℝ f (A.cast α p) v =
      fderiv ℝ (f ∘ A.cast α) p (A.push α p v) := by
  have hg : f =ᶠ[𝓝 (A.cast α p)] (f ∘ A.cast α) ∘ A.tag α :=
    h.target.eventually.mono (fun _ hq => congrArg f hq.cast_tag.symm)
  rw [hg.fderiv_eq, fderiv_comp _ (by rw [h.tag_cast]; exact hf)
    ((A.cd_tag h.target.pos).differentiableAt one_ne_zero), h.tag_cast,
    ContinuousLinearMap.comp_apply, h.fderiv_tag_cast hα]

lemma norm_R (hα : α ≠ 0) : α * A.R α p = 1 + α * A.L p := by
  rw [R, mul_add, mul_inv_cancel₀ hα]

lemma norm_R_limit {a : Hy ℝ} {x : Hy (V 4)}
    (ha : Near (𝓝 0) a) (ha' : Ev (a ≠ 0))
    (hx : Near (𝓝 p) x) (hp : 0 < radius p) :
    Near (𝓝 1) (a * A.R a x) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.add
    (ha.tendsto.mul (hx.map ((A.cd_L (k := 0) hp).continuousAt)).tendsto)
  rw [zero_mul, add_zero] at h
  exact h.congr' (ha'.mono (fun ha => (norm_R ha).symm))

lemma source_near {a : Hy ℝ} {x : Hy (V 4)}
    (hC : A.C ≠ 0) (ha : Near (𝓝 0) a) (ha' : Ev (0 < a))
    (hx : Near (𝓝 p) x) (hp : 0 < radius p) :
    Ev (A.Source a x) := by
  have hz := (norm_R_limit (A := A) ha (ha'.mono (fun ha => ha.ne')) hx hp).ev
    (lt_mem_nhds zero_lt_one)
  filter_upwards [hx.ev (near_radius hp), ha', hz] with i hpos ha hr
  exact ⟨hC, hpos, pos_of_mul_pos_right hr ha.le⟩

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer
