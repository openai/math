module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal.Symbol

/-!
# Density and geodesic transport under graph deformation

Write `h` for the final height of the graph, `p₀` for the phase,
`n = ∂h` and deform to height `u h`.
In the symbolic construction, we must transport not just the principal
symbol but also the covariance (here a real scalar times an identity).
At leading order this is simply a density transformation:
`ξ₀ → ξ₀ + u p₀ n`. We verify here the required transport equation.
It involves the order-zero term of the deformed generator. Thus we
also have to calculate the real scalar correction to the generator.

See Ri5. In place of transforming symbols by a spacetime PDO change
of coordinates we use the infinitesimal version, a deformation in
the parameter `u`. Our key vector fields here are:

* `flow` = `L`: differentiation as we move graphs but keep physical
  observations fixed;
* `ray` = `M`: differentiation as we follow bicharacteristics in
  the new coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Micro Stat Set Filter
open scoped FastInstances FastInstances.Normed Topology

local notation "X" => V 3

/-! ## Some calculus with vector fields -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem joint_add (v w : Z) (f : Z → E) (z : Z) :
    joint (v + w) f z = joint v f z + joint w f z := map_add _ _ _

theorem joint_sub (v w : Z) (f : Z → E) (z : Z) :
    joint (v - w) f z = joint v f z - joint w f z := map_sub _ _ _

theorem joint_smul (r : ℝ) (v : Z) (f : Z → E) (z : Z) :
    joint (r • v) f z = r • joint v f z := map_smul _ _ _

theorem split_self (v : Z) :
    v = v.u • eu + v.s • es + (∑ i, v.x i • ex i) + (∑ i, v.ξ i • ek i) := by
  simp only [eu, es, ex, ek, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one,
    Prod.mk_add_mk]
  ext <;> simp [Z.u, Z.s, Z.x, Z.ξ, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem joint_split (v : Z) {z : Z} {f : Z → E} (hf : DifferentiableAt ℝ f z) :
    joint v f z = v.u • du f z + v.s • ds f z +
      (∑ i, v.x i • dx i f z) + ∑ i, v.ξ i • dk i f z := by
  simp only [dx_eq hf, dk_eq hf, du, ds, joint]
  conv_lhs => rw [split_self v]
  simp only [map_add, map_sum, map_smul]

/-- Differentiate in a vector field. -/
def along (v : Z → Z) (f : Z → E) (z : Z) : E :=
  joint (v z) f z

theorem along_diff {v : Z → Z} {f : Z → E} {z : Z}
    (hv : DifferentiableAt ℝ v z) (hf : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (along v f) z :=
  ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).clm_apply hv

theorem along_joint {v : Z → Z} {f : Z → E} {z : Z}
    (hv : DifferentiableAt ℝ v z) (hf : ContDiffAt ℝ 2 f z) (w : Z) :
    along v (joint w f) z =
      joint w (along v f) z - joint (joint w v z) f z := by
  rw [along, joint_flip hf, joint_second hf]
  unfold along
  unfold joint
  rw [fderiv_clm_apply ((hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)) hv]
  exact (add_sub_cancel_left _ _).symm

theorem joint_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {f : Z → E} {z : Z} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (f z)) (v : Z) :
    joint v (fun y => g (f y)) z = fderiv ℝ g (f z) (joint v f z) := by
  unfold joint
  rw [fderiv_fun_comp _ hg hf]; rfl

theorem joint_plus {f g : Z → E} {z : Z} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Z) :
    joint v (fun y => f y + g y) z = joint v f z + joint v g z := by
  unfold joint
  rw [fderiv_fun_add hf hg]; rfl

theorem joint_minus {f g : Z → E} {z : Z} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Z) :
    joint v (fun y => f y - g y) z = joint v f z - joint v g z := by
  unfold joint
  rw [fderiv_fun_sub hf hg]; rfl

theorem joint_scale {f : Z → ℝ} {g : Z → E} {z : Z} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Z) :
    joint v (fun y => f y • g y) z = joint v f z • g z + f z • joint v g z := by
  unfold joint
  rw [fderiv_fun_smul hf hg]
  exact add_comm ..

theorem joint_mul {f g : Z → ℝ} {z : Z} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Z) :
    joint v (fun y => f y * g y) z = joint v f z * g z + f z * joint v g z :=
  joint_scale hf hg v

theorem joint_u (v z : Z) : joint v Z.u z = v.u := by
  unfold joint Z.u
  rw [fderiv_fst]
  rfl

theorem joint_neg (f : Z → E) (z v : Z) :
    joint v (fun y => -f y) z = -joint v f z := by
  unfold joint
  rw [fderiv_fun_neg]
  rfl

theorem joint_sum {I : Type} [Fintype I] {f : I → Z → E} {z : Z}
    (hf : ∀ i, DifferentiableAt ℝ (f i) z) (v : Z) :
    joint v (fun y => ∑ i, f i y) z = ∑ i, joint v (f i) z := by
  unfold joint
  rw [fderiv_fun_sum (fun i _ => hf i), sum_apply]

/-! ### Height derivatives -/

def n (h : X → ℝ) (z : Z) : X := fun i => dx i (space h) z

theorem joint_space_null {h : X → E} {z : Z} (hh : DifferentiableAt ℝ (space h) z)
    (v : Z) (hv : v.x = 0) :
    joint v (space h) z = 0 := by
  -- Differentiate constancy on the line `v`.
  have hd : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hd' : HasFDerivAt (space h) (fderiv ℝ (space h) z) (z + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hh.hasFDerivAt
  have e := hd'.comp_hasDerivAt (0 : ℝ) hd
  have c : space h ∘ (fun t : ℝ => z + t • v) = fun _ => space h z := by
    funext t
    change h (z.x + t • v.x) = h z.x
    rw [hv, smul_zero, add_zero]
  rw [c] at e
  exact e.unique (hasDerivAt_const ..)

def nv (h : X → ℝ) (z : Z) : Z := (0, 0, 0, n h z)

/-- Derivative in pure frequency. -/
def vert (v : X) : Z := (0, 0, 0, v)

theorem joint_vert (v : X) {f : Z → E} {z : Z} (hf : DifferentiableAt ℝ f z) :
    joint (vert v) f z = ∑ i, v i • dk i f z := by
  rw [joint_split _ hf]
  simp only [vert, Z.u, Z.s, Z.x, Z.ξ, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]

theorem joint_nv (h : X → ℝ) {f : Z → E} {z : Z} (hf : DifferentiableAt ℝ f z) :
    joint (nv h z) f z = normal h f z :=
  joint_vert (n h z) hf

section
open scoped TangentTactic
variable {h : X → ℝ} {z : Z}

theorem nv_cd {k : ℕ} (hh : ContDiffAt ℝ (k + 1) (space h) z) :
    ContDiffAt ℝ k (nv h) z :=
  .prodMk contDiffAt_const (.prodMk contDiffAt_const (.prodMk contDiffAt_const
    (contDiffAt_pi.mpr fun _ => horiz_cd hh _)))

theorem n_eq (h : X → ℝ) {z y : Z} (he : z.x = y.x) : n h z = n h y := by
  let g : PS 3 → ℝ := fun w => h w.1
  have E : (fun w => g (w + (y.2.2 - z.2.2))) = g := by
    funext w
    change h (w.1 + (y.x - z.x)) = _
    rw [he, sub_self, add_zero]
  have D : fderiv ℝ g y.2.2 = fderiv ℝ g z.2.2 := by
    conv_lhs => rw [← add_sub_cancel z.2.2 y.2.2]
    rw [← fderiv_comp_add_right, E]
  funext i
  exact congr($D _).symm

theorem nv_eq (h : X → ℝ) {z y : Z} (he : z.x = y.x) : nv h z = nv h y := by
  unfold nv
  rw [n_eq h he]

theorem nv_null (hh : ContDiffAt ℝ 2 (space h) z) (v : Z) (hv : v.x = 0) :
    joint v (nv h) z = 0 := by
  have e : nv h = space (fun x => nv h (0, 0, x, 0)) := funext fun _ => nv_eq _ rfl
  have hd := (nv_cd (k := 1) hh).differentiableAt (by simp)
  rw [e] at hd ⊢
  exact joint_space_null hd v hv

theorem nv_joint (hh : ContDiffAt ℝ 2 (space h) z) (v : Z) :
    joint v (nv h) z =
      vert (fun i => joint v (dx i (space h)) z) := by
  unfold joint nv n vert
  tangent_deriv
  · rfl
  · exact fun _ => (horiz_cd (k := 1) hh _).differentiableAt (by simp)

theorem nv_ex (hh : ContDiffAt ℝ 2 (space h) z) (i : Fin 3) :
    joint (ex i) (nv h) z =
      vert (fun j => dx i (dx j (space h)) z) := by
  rw [nv_joint hh]
  exact congrArg vert (funext fun _ =>
    (dx_eq ((horiz_cd (k := 1) hh _).differentiableAt (by simp)) i).symm)

end

/-! ## The vector fields -/

/-- Vector field `L` for transport along the shear. Along its
characteristics the (physical) time `s + u*h` is constant. -/
def flow (h : X → ℝ) (p : Z → ℝ) (z : Z) : Z :=
  eu - space h z • es + p z • nv h z

/-- Hamilton vector field with `s` as parameter. -/
def ray (p : Z → ℝ) (z : Z) : Z :=
  (0, 1, fun i => -dk i p z, fun i => dx i p z)

def div (p : Z → ℝ) (z : Z) : ℝ :=
  ∑ i, dx i (dk i p) z

def back (h : X → ℝ) (p : Z → ℝ) (z : Z) : Z :=
  z - z.u • flow h p z

section
variable {h : X → ℝ} {p : Z → ℝ} {z : Z}

theorem flow_eq :
    flow h p z = (1, -space h z, 0, p z • n h z) := by
  simp only [flow, eu, es, nv, Prod.smul_mk, smul_eq_mul, mul_zero, smul_zero, mul_one,
    Prod.mk_sub_mk, Prod.mk_add_mk]
  simp only [sub_zero, zero_sub, zero_add, add_zero]

theorem back_eq :
    back h p z = (0, z.s + z.u * space h z, z.x, z.ξ - (z.u * p z) • n h z) := by
  rcases z with ⟨u, s, x, ξ⟩
  rw [back, flow_eq]
  simp only [Z.u, Z.s, Z.x, Z.ξ, Prod.smul_mk, Prod.mk_sub_mk, smul_zero, smul_eq_mul,
    mul_one, sub_self, mul_neg, sub_neg_eq_add, sub_zero, mul_smul]

theorem back_x : (back h p z).x = z.x := by rw [back_eq]

theorem along_flow (h : X → ℝ) (p : Z → ℝ) {f : Z → E} (hf : DifferentiableAt ℝ f z) :
    along (flow h p) f z =
      du f z - space h z • ds f z + p z • normal h f z := by
  rw [along, flow, joint_add, joint_sub, joint_smul, joint_smul, joint_nv h hf]

theorem along_ray (p : Z → ℝ) {f : Z → E} (hf : DifferentiableAt ℝ f z) :
    along (ray p) f z =
      ds f z - (∑ i, dk i p z • dx i f z) + ∑ i, dx i p z • dk i f z := by
  rw [along, joint_split _ hf]
  simp only [ray, Z.u, Z.s, Z.x, Z.ξ, zero_smul, one_smul, zero_add, neg_smul,
    Finset.sum_neg_distrib, sub_eq_add_neg]

theorem ray_self (hp : DifferentiableAt ℝ p z) : along (ray p) p z = ds p z := by
  rw [along_ray p hp, sub_add]
  simp only [smul_eq_mul, mul_comm (dk _ p z), sub_self, sub_zero]

theorem ray_space (p : Z → ℝ) (hh : DifferentiableAt ℝ (space h) z) :
    along (ray p) (space h) z = -normal h p z := by
  rw [along_ray p hh, ds, joint_space_null hh es rfl, normal]
  have hd (i : Fin 3) : dk i (space h) z = 0 := by
    rw [dk_eq hh, joint_space_null hh _ rfl]
  simp only [hd, mul_zero, Finset.sum_const_zero, add_zero, zero_sub, smul_eq_mul]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => mul_comm ..)

theorem ray_nv (p : Z → ℝ) (hh : ContDiffAt ℝ 2 (space h) z) :
    along (ray p) (nv h) z =
      vert (fun i => -(∑ j, dk j p z * dx i (dx j (space h)) z)) := by
  rw [along_ray p ((nv_cd (k := 1) hh).differentiableAt (by simp)), ds, nv_null hh es rfl]
  have hv := (nv_cd (k := 1) hh).differentiableAt (by simp)
  have hd (i : Fin 3) : dk i (nv h) z = 0 := by
    rw [dk_eq hv, nv_null hh _ rfl]
  simp only [hd, smul_zero, Finset.sum_const_zero, add_zero, zero_sub, dx_eq hv, nv_ex hh]
  ext i <;> simp [vert, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (horiz_flip hh _ _)

theorem flow_cd {k : ℕ} (hh : ContDiffAt ℝ (k + 1) (space h) z)
    (hp : ContDiffAt ℝ k p z) : ContDiffAt ℝ k (flow h p) z :=
  .add (.sub contDiffAt_const (.smul (hh.of_le (by simp)) contDiffAt_const)) (hp.smul (nv_cd hh))

theorem flow_diff (hh : ContDiffAt ℝ 2 (space h) z) (hp : DifferentiableAt ℝ p z) :
    DifferentiableAt ℝ (flow h p) z :=
  .add (.sub (differentiableAt_const _)
    (.smul (hh.differentiableAt (by simp)) (differentiableAt_const _)))
    (hp.smul ((nv_cd (k := 1) hh).differentiableAt (by simp)))

theorem joint_flow (hh : ContDiffAt ℝ 2 (space h) z) (hp : DifferentiableAt ℝ p z) (v : Z) :
    joint v (flow h p) z =
      -(joint v (space h) z • es) +
      (joint v p z • nv h z + p z • joint v (nv h) z) := by
  have dh := hh.differentiableAt (by simp)
  have dn := (nv_cd (k := 1) hh).differentiableAt (by simp)
  unfold flow
  rw [joint_plus ((differentiableAt_const _).fun_sub (dh.smul_const es)) (hp.fun_smul dn),
    joint_minus (differentiableAt_const _) (dh.smul_const es), joint_out dh, joint_scale hp dn]
  simp [joint]

theorem back_cd {k : ℕ} (hh : ContDiffAt ℝ (k + 1) (space h) z)
    (hp : ContDiffAt ℝ k p z) : ContDiffAt ℝ k (back h p) z :=
  .sub contDiffAt_id (.smul contDiffAt_fst (flow_cd hh hp))

theorem joint_back (hh : ContDiffAt ℝ 2 (space h) z) (hp : DifferentiableAt ℝ p z)
    (v : Z) :
    joint v (back h p) z =
      v - (v.u • flow h p z + z.u • joint v (flow h p) z) := by
  have du : DifferentiableAt ℝ Z.u z := differentiableAt_fst
  unfold back
  rw [joint_minus (show DifferentiableAt ℝ (fun y => y) z from differentiableAt_id)
      (du.fun_smul (flow_diff hh hp)),
      joint_scale du (flow_diff hh hp), joint_u]
  simp [joint]

end

/-! ## Implicit phase -/

/-- Inverse Jacobian multiplier of the frequency shift. -/
def jac (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) : ℝ :=
  (1 + z.u * normal h p₀ (back h p z))⁻¹

/-- Local solution of the phase equation: the deformed frequency
`ξ` is the old frequency plus `u p n`, and the value of the phase
itself is unchanged. -/
structure BendAt (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) : Prop where
  height : ContDiffAt ℝ 5 (space h) z
  phase : ContDiffAt ℝ 5 p z
  initial : ContDiffAt ℝ 5 p₀ (back h p z)
  initHeight : ContDiffAt ℝ 5 (space h) (back h p z)
  nz : 1 + z.u * normal h p₀ (back h p z) ≠ 0
  fixed : p =ᶠ[𝓝 z] fun y => p₀ (back h p y)

namespace BendAt

variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z}
variable (b : BendAt h p₀ p z)
include b

theorem h2 : ContDiffAt ℝ 2 (space h) z := b.height.of_le (by decide)
theorem hd : DifferentiableAt ℝ (space h) z := b.h2.differentiableAt (by decide)
theorem pd : DifferentiableAt ℝ p z := b.phase.differentiableAt (by decide)
theorem p₀d : DifferentiableAt ℝ p₀ (back h p z) := b.initial.differentiableAt (by decide)

theorem bd : DifferentiableAt ℝ (back h p) z :=
  (back_cd (k := 1) b.h2 (b.phase.of_le (by decide))).differentiableAt (by decide)

theorem k₀d : DifferentiableAt ℝ (normal h p₀) (back h p z) :=
  (normal_cd (k := 1) (b.initHeight.of_le (by decide))
    (b.initial.of_le (by decide))).differentiableAt (by decide)

theorem eventually : ∀ᶠ y in 𝓝 z, BendAt h p₀ p y := by
  have ct := b.bd.continuousAt
  have j : ContinuousAt (fun z => 1 + z.u * normal h p₀ (back h p z)) z :=
    continuousAt_const.add (continuousAt_fst.mul (b.k₀d.continuousAt.comp ct))
  filter_upwards [b.height.eventually (by decide), b.phase.eventually (by decide),
    ct (b.initial.eventually (by decide)), ct (b.initHeight.eventually (by decide)),
    j.eventually_ne b.nz, b.fixed.eventuallyEq_nhds] with y a b c d e f
  exact ⟨a, b, c, d, e, f⟩

theorem jac_ne : jac h p₀ p z ≠ 0 := inv_ne_zero b.nz

theorem joint_p (v : Z) :
    joint v p z =
      jac h p₀ p z *
      (joint v p₀ (back h p z) - (v.u * joint (flow h p z) p₀ (back h p z) +
        z.u * (-(joint v (space h) z * ds p₀ (back h p z))
          + p z * joint (joint v (nv h) z) p₀ (back h p z)))) := by
  have e : joint v p z = joint (joint v (back h p) z) p₀ (back h p z) := by
    calc
      _ = _ := (joint_congr b.fixed v).eq_of_nhds
      _ = _ := joint_comp b.bd b.p₀d _
  have hk : joint (nv h z) p₀ (back h p z) = normal h p₀ (back h p z) := by
    rw [← nv_eq h (back_x (p := p)), joint_nv h b.p₀d]
  have vn (v : Z) : joint (-v) p₀ (back h p z) = -joint v p₀ (back h p z) :=
    map_neg _ _
  rw [joint_back b.h2 b.pd, joint_flow b.h2 b.pd] at e
  simp only [joint_add, joint_sub, joint_smul, vn, hk, smul_eq_mul] at e
  rw [jac, eq_inv_mul_iff_mul_eq₀ b.nz, ds]
  linear_combination e

theorem joint_vertical (v : Z) (hu : v.u = 0) (hx : v.x = 0) :
    joint v p z = jac h p₀ p z * joint v p₀ (back h p z) := by
  rw [b.joint_p, hu, joint_space_null b.hd v hx, nv_null b.h2 v hx]
  simp [joint]

theorem normal_phase :
    normal h p z = jac h p₀ p z * normal h p₀ (back h p z) := by
  rw [← joint_nv h b.pd, b.joint_vertical _ rfl rfl, ← joint_nv h b.p₀d, nv_eq h back_x]

theorem phase_stationary : along (flow h p) p z = 0 := by
  have hu : (flow h p z).u = 1 := by rw [flow_eq]
  have hx : (flow h p z).x = 0 := by rw [flow_eq]
  rw [along, b.joint_p, hu, joint_space_null b.hd _ hx, nv_null b.h2 _ hx]
  simp [joint]

theorem jac_eq : jac h p₀ p z = 1 - z.u * normal h p z := by
  rw [b.normal_phase]
  have e : (1 + z.u * normal h p₀ (back h p z)) * jac h p₀ p z = 1 :=
    mul_inv_cancel₀ b.nz
  linear_combination e

theorem flow_back : along (flow h p) (back h p) z = 0 := by
  have hu : (flow h p z).u = 1 := by rw [flow_eq]
  have hx : (flow h p z).x = 0 := by rw [flow_eq]
  have hp : joint (flow h p z) p z = 0 := b.phase_stationary
  rw [along, joint_back b.h2 b.pd, joint_flow b.h2 b.pd, hu,
    joint_space_null b.hd _ hx, nv_null b.h2 _ hx, hp]
  simp

theorem dk_eqn (i : Fin 3) :
    dk i p z = jac h p₀ p z * dk i p₀ (back h p z) := by
  rw [dk_eq b.pd, dk_eq b.p₀d, b.joint_vertical _ rfl rfl]

theorem dx_eqn (i : Fin 3) :
    dx i p z = jac h p₀ p z * dx i p₀ (back h p z) +
      z.u * (dx i (space h) z * ds p z -
        p z * (∑ j, dk j p z * dx i (dx j (space h)) z)) := by
  rw [dx_eq b.pd, dx_eq b.p₀d, dx_eq b.hd, b.joint_p, nv_ex b.h2, joint_vert _ b.p₀d]
  have s : ds p z = jac h p₀ p z * ds p₀ (back h p z) :=
    b.joint_vertical _ rfl rfl
  rw [s, show (ex i).u = 0 from rfl]
  simp only [b.dk_eqn, smul_eq_mul, mul_comm (dx i (dx _ _) z),
    mul_assoc (jac ..), ← Finset.mul_sum]
  ring

/-- The ray vector is sent to the ray vector, scaled by `jac`. -/
theorem ray_back : along (ray p) (back h p) z =
    jac h p₀ p z • ray p₀ (back h p z) := by
  have me := ray_self b.pd
  have sn := ray_space p b.hd
  have j := ray_nv p b.h2
  unfold along at *
  rw [joint_back b.h2 b.pd, joint_flow b.h2 b.pd, me, sn, j,
      show (ray p z).u = 0 from rfl, zero_smul, zero_add]
  unfold ray es nv vert
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul]
  ext i <;> simp
  · exact b.jac_eq.symm
  · rw [b.dk_eqn]
  · rw [b.dx_eqn]
    unfold n
    ring

theorem flow_carry {f : Z → E} (hf : DifferentiableAt ℝ f (back h p z)) :
    along (flow h p) (fun y => f (back h p y)) z = 0 := by
  have t := b.flow_back
  unfold along at *
  rw [joint_comp b.bd hf, t, map_zero]

theorem ray_carry {f : Z → E} (hf : DifferentiableAt ℝ f (back h p z)) :
    along (ray p) (fun y => f (back h p y)) z =
      jac h p₀ p z • along (ray p₀) f (back h p z) := by
  have t := b.ray_back
  unfold along at *
  rw [joint_comp b.bd hf, t, map_smul]
  rfl

theorem jdiff : DifferentiableAt ℝ (jac h p₀ p) z :=
  (differentiableAt_const (1 : ℝ) |>.fun_add (differentiableAt_fst.fun_mul
    (b.k₀d.comp z b.bd))).inv b.nz

theorem joint_jac (v : Z) :
    joint v (jac h p₀ p) z =
      -(jac h p₀ p z ^ 2 * (v.u * normal h p₀ (back h p z) +
       z.u * joint v (fun y => normal h p₀ (back h p y)) z)) := by
  let f y := normal h p₀ (back h p y)
  let g (y : Z) := 1 + y.u * f y
  have hf : DifferentiableAt ℝ f z := b.k₀d.comp z b.bd
  have hg : DifferentiableAt ℝ g z :=
    (differentiableAt_const _).fun_add (differentiableAt_fst.fun_mul hf)
  have e : (fun y => jac h p₀ p y * g y) =ᶠ[𝓝 z] (fun _ => 1) := by
    filter_upwards [b.eventually] with y hy
    exact inv_mul_cancel₀ hy.nz
  have ku : DifferentiableAt ℝ Z.u z := differentiableAt_fst
  have t := (joint_congr e v).eq_of_nhds
  rw [joint_mul b.jdiff hg] at t
  have dg : joint v g z = v.u * normal h p₀ (back h p z) + z.u * joint v f z := by
    rw [show joint v g z = _ from joint_plus (differentiableAt_const _) (ku.fun_mul hf) v,
      joint_mul ku hf, joint_u]
    simp [joint, f]
  have e' : jac h p₀ p z * g z = 1 := e.eq_of_nhds
  rw [show joint v (fun _ => (1 : ℝ)) z = 0 by simp [joint]] at t
  change _ = -(_ * (_ + _ * joint v f z))
  rw [← dg]
  linear_combination jac h p₀ p z * t - joint v (jac h p₀ p) z * e'

theorem flow_jac :
    along (flow h p) (jac h p₀ p) z =
      -(normal h p z * jac h p₀ p z) := by
  have t := b.flow_carry b.k₀d
  unfold along at *
  rw [b.joint_jac, t, show (flow h p z).u = 1 by rw [flow_eq], b.normal_phase]
  ring

end BendAt

/-- Logarithmic change in the Jacobian along rays: `M log(jac)`. -/
def twist (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) : ℝ :=
  0 - z.u * (jac h p₀ p z * jac h p₀ p z) *
    along (ray p₀) (normal h p₀) (back h p z)

namespace BendAt

variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z}
variable (b : BendAt h p₀ p z)
include b

theorem ray_jac :
    along (ray p) (jac h p₀ p) z = twist h p₀ p z * jac h p₀ p z := by
  have t := b.ray_carry b.k₀d
  unfold twist
  unfold along at *
  rw [b.joint_jac, t, show (ray p z).u = 0 from rfl, smul_eq_mul]
  ring

theorem ray_normal :
    along (ray p) (normal h p) z = twist h p₀ p z * normal h p z +
      jac h p₀ p z ^ 2 * along (ray p₀) (normal h p₀) (back h p z) := by
  have e : normal h p =ᶠ[𝓝 z] fun y => jac h p₀ p y * normal h p₀ (back h p y) :=
    b.eventually.mono fun _ hy => hy.normal_phase
  have hd : DifferentiableAt ℝ (fun y => normal h p₀ (back h p y)) z :=
    b.k₀d.comp z b.bd
  have t := b.ray_carry b.k₀d
  have j := b.ray_jac
  unfold along at *
  rw [(joint_congr e (ray p z)).eq_of_nhds, joint_mul b.jdiff hd, j, t, smul_eq_mul,
    b.normal_phase]
  ring

theorem curvature_diff :
    DifferentiableAt ℝ (along (ray p₀) (normal h p₀)) (back h p z) := by
  have hd := normal_cd (k := 2) (b.initHeight.of_le (by decide)) (b.initial.of_le (by decide))
  apply along_diff _ hd
  have dh (v : PS 3) := (horiz_cd (k := 1) (b.initial.of_le (by decide)) v).differentiableAt
    (by decide)
  exact (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
    ((differentiableAt_pi.mpr fun _ => (dh _).neg).prodMk
      (differentiableAt_pi.mpr fun _ => dh _)))

theorem twist_diff : DifferentiableAt ℝ (twist h p₀ p) z :=
  (differentiableAt_const _).fun_sub
    ((differentiableAt_fst.fun_mul (b.jdiff.fun_mul b.jdiff)).fun_mul
      (b.curvature_diff.comp z b.bd))

theorem flow_twist :
    along (flow h p) (twist h p₀ p) z + normal h p z * twist h p₀ p z =
      -along (ray p) (normal h p) z := by
  have du : DifferentiableAt ℝ Z.u z := differentiableAt_fst
  have dh : DifferentiableAt ℝ (fun y => along (ray p₀) (normal h p₀) (back h p y)) z :=
    b.curvature_diff.comp z b.bd
  have dj := b.jdiff.fun_mul b.jdiff
  rw [b.ray_normal, along]
  have t := b.flow_carry b.curvature_diff
  have j := b.flow_jac
  rw [along] at t j
  unfold twist
  rw [joint_minus (differentiableAt_const 0) ((du.fun_mul dj).fun_mul dh),
    joint_mul (du.fun_mul dj) dh, joint_mul du dj, joint_mul b.jdiff b.jdiff,
    t, j, joint_u, show (flow h p z).u = 1 by rw [flow_eq],
    show joint (flow h p z) (fun _ => (0 : ℝ)) z = 0 by simp [joint]]
  ring

/-! ## The real correction -/

theorem fdk (i : Fin 3) :
    along (flow h p) (dk i p) z = -(normal h p z * dk i p z) := by
  have e : dk i p =ᶠ[𝓝 z] fun y => jac h p₀ p y * dk i p₀ (back h p y) :=
    b.eventually.mono fun _ hy => hy.dk_eqn i
  have dh : DifferentiableAt ℝ (dk i p₀) (back h p z) :=
    (horiz_cd (k := 1) (b.initial.of_le (by decide)) _).differentiableAt (by decide)
  have dc : DifferentiableAt ℝ (fun y => dk i p₀ (back h p y)) z :=
    dh.comp z b.bd
  have t := b.flow_carry dh
  have j := b.flow_jac
  rw [along] at t j ⊢
  rw [(joint_congr e (flow h p z)).eq_of_nhds, joint_mul b.jdiff dc, j, t,
    b.dk_eqn i]
  ring

theorem ld (i : Fin 3) : ContDiffAt ℝ 2 (dk i p) z :=
  horiz_cd (k := 2) (b.phase.of_le (by decide)) _

theorem kh : DifferentiableAt ℝ (normal h p) z :=
  (normal_cd (k := 1) b.h2 (b.phase.of_le (by decide))).differentiableAt (by decide)

theorem joint_normal (v : Z) (hx : v.x = 0) :
    joint v (normal h p) z =
      ∑ i, dx i (space h) z * joint v (dk i p) z := by
  have dn (i : Fin 3) : DifferentiableAt ℝ (dx i (space h)) z :=
    (horiz_cd (k := 1) b.h2 _).differentiableAt (by decide)
  have dy (i) := (b.ld i).differentiableAt (by decide)
  unfold normal
  simp only [smul_eq_mul]
  rw [joint_sum (fun i => (dn i).fun_mul (dy i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := nv_null b.h2 v hx
  rw [nv_joint b.h2] at e
  have j : joint v (dx i (space h)) z = 0 :=
    congrArg (fun z : Z => z.ξ i) e
  rw [joint_mul (dn i) (dy i), j, zero_mul, zero_add]

theorem normal_dk (i : Fin 3) : normal h (dk i p) z = dk i (normal h p) z := by
  rw [dk_eq b.kh, b.joint_normal _ rfl, normal]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dk_eq ((b.ld j).differentiableAt (by decide))]
  exact congrArg (_ * ·) (horiz_flip (b.phase.of_le (by decide)) _ _)

/-- Divergence calculation, before summing. -/
theorem fdiag (i : Fin 3) :
    along (flow h p) (dx i (dk i p)) z =
      dx i (space h) z * ds (dk i p) z - dk i p z * dx i (normal h p) z -
        dk i (normal h p) z * dx i p z -
        p z * (∑ j, dk j (dk i p) z * dx j (dx i (space h)) z) -
        normal h p z * dx i (dk i p) z := by
  have e : dx i (dk i p) =ᶠ[𝓝 z] joint (ex i) (dk i p) :=
    horiz_agrees ((b.ld i).of_le (by decide)) _
  have j : along (flow h p) (dk i p) =ᶠ[𝓝 z] fun y => -(normal h p y * dk i p y) :=
    b.eventually.mono fun _ hy => hy.fdk i
  have dl := (b.ld i).differentiableAt (by decide)
  calc
    _ = along (flow h p) (joint (ex i) (dk i p)) z :=
      (joint_congr e _).eq_of_nhds
    _ = _ := by
      rw [along_joint (flow_diff b.h2 b.pd) (b.ld i),
        (joint_congr j (ex i)).eq_of_nhds,
        joint_neg, joint_mul b.kh dl, joint_flow b.h2 b.pd,
        joint_add, joint_add, nv_ex b.h2]
      have e' :
          (∑ j, dx i (dx j (space h)) z • dk j (dk i p) z) =
          ∑ j, dk j (dk i p) z * dx j (dx i (space h)) z := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_comm]
        exact congrArg (_ * ·) (horiz_flip b.h2 _ _)
      rw [← neg_smul, joint_smul, joint_smul, joint_smul,
        joint_nv h dl, joint_vert _ dl, e', b.normal_dk i,
        ← dx_eq b.kh, ← dx_eq dl, ← dx_eq b.pd, ← dx_eq b.hd]
      simp only [ds, smul_eq_mul]
      ring

theorem diag_diff (i : Fin 3) : DifferentiableAt ℝ (dx i (dk i p)) z :=
  (horiz_cd (k := 1) (b.ld i) _).differentiableAt (by decide)

theorem div_diff : DifferentiableAt ℝ (div p) z :=
  DifferentiableAt.fun_sum fun i _ => b.diag_diff i

theorem flow_div :
    along (flow h p) (div p) z + normal h p z * div p z =
      2 * correction h p z + along (ray p) (normal h p) z := by
  have e : along (flow h p) (div p) z =
      ∑ i, along (flow h p) (dx i (dk i p)) z :=
    joint_sum b.diag_diff _
  rw [e, along_ray _ b.kh]
  simp only [b.fdiag, Finset.sum_sub_distrib, ← Finset.mul_sum, correction,
    bend, div, smul_eq_mul, mul_comm (dx _ p z) (dk _ (normal h p) z)]
  rw [ds, b.joint_normal _ rfl]
  ring

theorem flow_correction :
    along (flow h p) (fun y => div p y + twist h p₀ p y) z +
      normal h p z * (div p z + twist h p₀ p z) = 2 * correction h p z := by
  rw [along, joint_plus b.div_diff b.twist_diff]
  have d := b.flow_div
  have t := b.flow_twist
  unfold along at d t
  linear_combination d + t

end BendAt

/-! ## Density transport -/

/-- Carry the spectral density along `back`, multiplying by
the Jacobian as required for density in the frequency variable. -/
def carry (h : X → ℝ) (p₀ p : Z → ℝ) (q₀ : Z → E) (z : Z) : E :=
  jac h p₀ p z • q₀ (back h p z)

namespace BendAt

variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z}
variable (b : BendAt h p₀ p z)
include b

theorem diff_carry {f : Z → E} (hf : DifferentiableAt ℝ f (back h p z)) :
    DifferentiableAt ℝ (carry h p₀ p f) z :=
  b.jdiff.fun_smul (hf.comp z b.bd)

/-- `carry` solves the homogeneous transport equation. -/
theorem carry_eq {f : Z → E} (hf : DifferentiableAt ℝ f (back h p z)) :
    along (flow h p) (carry h p₀ p f) z +
      normal h p z • carry h p₀ p f z = 0 := by
  have dh : DifferentiableAt ℝ (fun y => f (back h p y)) z := hf.comp z b.bd
  have t := b.flow_carry hf
  have j := b.flow_jac
  unfold carry
  unfold along at *
  rw [joint_scale b.jdiff dh, j, t, smul_zero, add_zero, neg_smul,
    mul_smul, neg_add_cancel]

end BendAt

def angled (h : X → ℝ) (p : Z → ℝ) (z : Z) : ℝ :=
  space h z * p z

def poisson (p q : Z → ℝ) (z : Z) : ℝ :=
  ∑ i, (dk i p z * dx i q z - dx i p z * dk i q z)

namespace BendAt

variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z}
variable (b : BendAt h p₀ p z)
include b

theorem dk_angled (i : Fin 3) : dk i (angled h p) z = space h z * dk i p z := by
  unfold angled
  rw [dk_eq (b.hd.fun_mul b.pd), joint_mul b.hd b.pd,
    joint_space_null b.hd _ rfl, dk_eq b.pd, zero_mul, zero_add]

theorem dx_angled (i : Fin 3) :
    dx i (angled h p) z = dx i (space h) z * p z + space h z * dx i p z := by
  unfold angled
  rw [dx_eq (b.hd.fun_mul b.pd), joint_mul b.hd b.pd, dx_eq b.hd, dx_eq b.pd]

theorem div_angled : div (angled h p) z = normal h p z + space h z * div p z := by
  unfold div normal
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : dk i (angled h p) =ᶠ[𝓝 z] fun y => space h y * dk i p y :=
    b.eventually.mono fun _ hy => hy.dk_angled i
  have de := (b.ld i).differentiableAt (by decide)
  rw [show dx i _ z = _ from (horiz_congr e _).eq_of_nhds]
  change dx i _ z = _
  rw [dx_eq (b.hd.fun_mul de), joint_mul b.hd de, dx_eq b.hd, dx_eq de]
  rfl

theorem poisson_angled (q : Z → ℝ) :
    poisson (angled h p) q z = space h z * poisson p q z - p z * normal h q z := by
  unfold poisson normal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.dk_angled, b.dx_angled, smul_eq_mul]
  ring

theorem ray_density {q₀ : Z → ℝ}
    (hq : DifferentiableAt ℝ q₀ (back h p z))
    (he : along (ray p₀) q₀ (back h p z) = 0) :
    along (ray p) (carry h p₀ p q₀) z =
      twist h p₀ p z * carry h p₀ p q₀ z := by
  have t := b.ray_carry hq
  rw [he, smul_zero] at t
  have dh : DifferentiableAt ℝ (fun y => q₀ (back h p y)) z := hq.comp z b.bd
  have j := b.ray_jac
  unfold carry
  rw [along] at t j ⊢
  rw [joint_scale b.jdiff dh, t, smul_zero, add_zero, j, mul_smul]
  rfl

/-- The density transport equation, as it appears in covariance
transport for the deformed generator. -/
theorem density {q₀ : Z → ℝ} (hq : DifferentiableAt ℝ q₀ (back h p z))
    (he : along (ray p₀) q₀ (back h p z) = 0) :
    let q := carry h p₀ p q₀
    du q z = poisson (angled h p) q z +
      (space h z * twist h p₀ p z - normal h p z) * q z := by
  dsimp only
  rw [b.poisson_angled]
  have e := b.ray_density hq he
  have c := b.carry_eq hq
  rw [along_ray p (b.diff_carry hq)] at e
  rw [along_flow h p (b.diff_carry hq)] at c
  simp only [smul_eq_mul] at e c
  rw [poisson, Finset.sum_sub_distrib]
  linear_combination c + space h z * e

end BendAt

/-! ## Real subprincipal adjustment -/

/-- Extra scalar subprincipal term required by the deformation. -/
def patch (h : X → ℝ) (p₀ p : Z → ℝ) (z : Z) : ℝ :=
  (1 / 2) * ((div p z + twist h p₀ p z) - carry h p₀ p (div p₀) z)

namespace BendAt

variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z}
variable (b : BendAt h p₀ p z)
include b

theorem int_diff : DifferentiableAt ℝ (div p₀) (back h p z) :=
  DifferentiableAt.fun_sum fun _ _ =>
    (horiz_cd (k := 1)
      (horiz_cd (k := 2) (b.initial.of_le (by decide)) _) _).differentiableAt (by decide)

theorem patch_diff : DifferentiableAt ℝ (patch h p₀ p) z :=
  (differentiableAt_const _).fun_mul
    ((b.div_diff.fun_add b.twist_diff).fun_sub (b.diff_carry b.int_diff))

theorem patch_eq :
    along (flow h p) (patch h p₀ p) z + normal h p z * patch h p₀ p z =
      correction h p z := by
  have c := b.carry_eq b.int_diff
  have t := b.flow_correction
  unfold patch
  rw [along] at c t ⊢
  have dh := b.div_diff.fun_add b.twist_diff
  have dc := b.diff_carry b.int_diff
  rw [joint_mul (differentiableAt_const _) (dh.fun_sub dc), joint_minus dh dc,
      show joint (flow h p z) (fun _ => (1 / 2 : ℝ)) z = 0 by simp [joint]]
  rw [smul_eq_mul] at c
  linear_combination (t - c) / 2

end BendAt

theorem back_start (h : X → ℝ) (p : Z → ℝ) {z : Z} (hz : z.u = 0) :
    back h p z = z := by rw [back, hz, zero_smul, sub_zero]

theorem carry_start (h : X → ℝ) (p₀ p : Z → ℝ) (f : Z → E) {z : Z} (hz : z.u = 0) :
    carry h p₀ p f z = f z := by
  rw [carry, jac, back_start _ _ hz, hz, zero_mul, add_zero, inv_one, one_smul]

theorem twist_start (h : X → ℝ) (p₀ p : Z → ℝ) {z : Z} (hz : z.u = 0) :
    twist h p₀ p z = 0 := by
  rw [twist, hz, zero_mul, zero_mul, sub_zero]

theorem patch_start (h : X → ℝ) {p₀ p : Z → ℝ} (h0 : ∀ z : Z, z.u = 0 → p z = p₀ z)
    (z : Z) (hz : z.u = 0) : patch h p₀ p z = 0 := by
  have e : slice p z.u z.s = slice p₀ z.u z.s := funext fun _ => h0 _ hz
  have d : div p z = div p₀ z := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change px i (pξ i (slice p _ _)) _ = px i (pξ i (slice p₀ _ _)) _
    rw [e]
  rw [patch, twist_start _ _ _ hz, carry_start _ _ _ _ hz,
      d, add_zero, sub_self, mul_zero]

/-! ## Characteristics -/

/-- Going forward along the straight characteristics of `flow`. -/
def front (h : X → ℝ) (p₀ : Z → ℝ) (z : Z) (u : ℝ) : Z :=
  z + u • flow h p₀ z

section
variable {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z} {u : ℝ}

theorem front_eq :
    front h p₀ z u = (z.u + u, z.s - u * space h z, z.x, z.ξ + (u * p₀ z) • n h z) := by
  rcases z with ⟨_, _, _, _⟩
  rw [front, flow_eq]
  simp only [Z.u, Z.s, Z.x, Z.ξ, Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul,
    mul_one, mul_neg, sub_eq_add_neg, add_zero, mul_smul]

theorem front_x : (front h p₀ z u).x = z.x := by rw [front_eq]

theorem front_u (hz : z.u = 0) : (front h p₀ z u).u = u := by rw [front_eq, hz, zero_add]

theorem front_time (hz : z.u = 0) (hu : |u| < 2) : Time (front h p₀ z u) := by
  rwa [Time, front_u hz]

theorem front_deriv : HasDerivAt (front h p₀ z) (flow h p₀ z) u := by
  unfold front
  simpa only [one_smul] using ((hasDerivAt_id' u).smul_const (flow h p₀ z)).const_add z

theorem back_u : (back h p z).u = 0 := by rw [back_eq]

theorem flow_equal {y : Z} (hx : z.x = y.x) (eq : p z = p₀ y) :
    flow h p z = flow h p₀ y := by
  rw [flow_eq, flow_eq, eq, n_eq h hx,
    show space h z = space h y from congrArg h hx]

theorem BendAt.flow_equal (b : BendAt h p₀ p z) :
    flow h p₀ (back h p z) = flow h p z :=
  Temporal.flow_equal back_x b.fixed.eq_of_nhds.symm

theorem BendAt.front_back (b : BendAt h p₀ p z) :
    front h p₀ (back h p z) z.u = z := by rw [front, b.flow_equal, back, sub_add_cancel]

end

structure Bend (h : X → ℝ) (p₀ p : Z → ℝ) : Prop where
  good {z : Z} : Time z → BendAt h p₀ p z
  ahead {z : Z} {u : ℝ} : z.u = 0 → |u| < 2 → p (front h p₀ z u) = p₀ z

namespace Bend
variable {h : X → ℝ} {p₀ p : Z → ℝ}
variable (b : Bend h p₀ p)
include b

theorem back_front {z : Z} {u : ℝ} (hz : z.u = 0) (hu : |u| < 2) :
    back h p (front h p₀ z u) = z := by
  rw [back, front_u hz, flow_equal front_x (b.ahead hz hu), front, add_sub_cancel_right]

theorem start (z : Z) (hz : z.u = 0) : p z = p₀ z := by
  simpa [front] using b.ahead hz (u := 0) (by simp)

end Bend

/-! ## Integration along characteristics -/

/-- Particular solution to `L g = f` with zero initial data. -/
def solve (h : X → ℝ) (p₀ p : Z → ℝ) (f : Z → E) (z : Z) : E :=
  ∫ t in 0..z.u, f (front h p₀ (back h p z) t)

theorem solve_unit (h : X → ℝ) (p₀ p : Z → ℝ) (f : Z → E) (z : Z) :
    solve h p₀ p f z = z.u • ∫ t in (0 : ℝ)..1, f (front h p₀ (back h p z) (z.u * t)) := by
  have e := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => f (front h p₀ (back h p z) t)) z.u
  rw [mul_zero, mul_one] at e
  exact e.symm

theorem solve_start (h : X → ℝ) (p₀ p : Z → ℝ) (f : Z → E) (z : Z) (hz : z.u = 0) :
    solve h p₀ p f z = 0 := by
  rw [solve_unit, hz, zero_smul]

theorem Bend.solve_eq [CompleteSpace E] {h : X → ℝ} {p₀ p : Z → ℝ} {f : Z → E}
    (b : Bend h p₀ p) {z : Z} (hz : Time z)
    (hf : ∀ z, Time z → ContinuousAt f z)
    (hd : DifferentiableAt ℝ (solve h p₀ p f) z) :
    along (flow h p) (solve h p₀ p f) z = f z := by
  let y := back h p z
  have hy : y.u = 0 := back_u
  have yz : front h p₀ y z.u = z := (b.good hz).front_back
  have hflo : flow h p₀ y = flow h p z := (b.good hz).flow_equal
  have h₁ : HasDerivAt (solve h p₀ p f ∘ front h p₀ y)
      (along (flow h p) (solve h p₀ p f) z) z.u := by
    have d : DifferentiableAt ℝ (solve h p₀ p f) (front h p₀ y z.u) := yz.symm ▸ hd
    have j := d.hasFDerivAt.comp_hasDerivAt _ front_deriv
    rw [hflo, yz] at j
    exact j
  let g := f ∘ front h p₀ y
  have hz' : z.u ∈ Ioo (-2) 2 := abs_lt.mp hz
  have cont : ContinuousOn g (Ioo (-2) 2) := by
    intro t ht
    exact ((hf _ (front_time hy (abs_lt.mpr ht))).comp
      front_deriv.continuousAt).continuousWithinAt
  have hsub : uIcc 0 z.u ⊆ Ioo (-2) 2 :=
    (ordConnected_Ioo).uIcc_subset (by constructor <;> norm_num) hz'
  have ftc := intervalIntegral.integral_hasDerivAt_right
    ((cont.mono hsub).intervalIntegrable)
    (cont.stronglyMeasurableAtFilter isOpen_Ioo _ hz')
    (cont.continuousAt (isOpen_Ioo.mem_nhds hz'))
  rw [show g z.u = f z from congrArg f yz] at ftc
  refine h₁.unique (ftc.congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hz'] with t ht
  rw [Function.comp_apply, solve, front_u hy, b.back_front hy (abs_lt.mpr ht)]
  rfl

/-- Integrating factor. -/
theorem BendAt.factor {h : X → ℝ} {p₀ p : Z → ℝ} {z : Z} (b : BendAt h p₀ p z)
    {f : Z → E} (hf : DifferentiableAt ℝ f z) :
    along (flow h p) (fun y => jac h p₀ p y • f y) z +
      normal h p z • (jac h p₀ p z • f z) =
      jac h p₀ p z • along (flow h p) f z := by
  have j := b.flow_jac
  unfold along at *
  rw [joint_scale b.jdiff hf, j, neg_smul, mul_smul]
  abel

/-! ## Periodicity -/

namespace Per
variable {h : X → ℝ} {p₀ p : Z → ℝ}

theorem u_time : Per Z.u := fun _ _ => add_zero _

theorem nper (hh : Per (space h)) : Per (n h) :=
  fun z k => funext fun _ => hh.horiz _ z k

theorem nvper (hh : Per (space h)) : Per (nv h) :=
  hh.nper.map vert

theorem flow_per (hp : Per p) (hh : Per (space h)) : Per (flow h p) :=
  ((const eu).sub (hh.smul (const es))).add (hp.smul hh.nvper)

theorem ray_per (hp : Per p) : Per (ray p) := by
  intro z k
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext
    (funext fun _ => congrArg Neg.neg (hp.horiz _ z k))
    (funext fun _ => hp.horiz _ z k)))

theorem div_per (hp : Per p) : Per (div p) :=
  .sum fun _ _ => (hp.horiz _).horiz _

theorem along_per {v : Z → Z} {f : Z → E} (hf : Per f) (hv : Per v) :
    Per (along v f) := by
  intro z k
  rw [along, hv z k, hf.joint (v z) z k]
  rfl

theorem normal_per {f : Z → E} (hf : Per f) (hh : Per (space h)) :
    Per (normal h f) :=
  .sum fun _ _ => (hh.horiz _).smul (hf.horiz _)

theorem back_step (hp : Per p) (hh : Per (space h)) (z : Z) (k : Λ 3) :
    back h p (z + step k) = back h p z + step k := by
  unfold back
  rw [hp.flow_per hh z k, u_time z k]
  abel

theorem front_step (hp : Per p) (hh : Per (space h)) (z : Z) (k : Λ 3) (u : ℝ) :
    front h p (z + step k) u = front h p z u + step k := by
  unfold front
  rw [hp.flow_per hh z k]
  abel

theorem behind {G : Type} {f : Z → G} (hf : Per f) (hp : Per p) (hh : Per (space h)) :
    Per (fun z => f (back h p z)) := by
  intro z k
  dsimp only
  rw [hp.back_step hh, hf _ k]

theorem jac_per (hp : Per p) (hp₀ : Per p₀) (hh : Per (space h)) :
    Per (jac h p₀ p) :=
  (u_time.mul ((hp₀.normal_per hh).behind hp hh)).map (fun v => (1 + v)⁻¹)

theorem carry_per {f : Z → E} (hf : Per f) (hp : Per p) (hp₀ : Per p₀) (hh : Per (space h)) :
    Per (carry h p₀ p f) :=
  (hp.jac_per hp₀ hh).smul (hf.behind hp hh)

theorem twist_per (hp : Per p) (hp₀ : Per p₀) (hh : Per (space h)) :
    Per (twist h p₀ p) := by
  have j := hp.jac_per hp₀ hh
  exact (const 0).sub ((u_time.mul (j.mul j)).mul
    (((hp₀.normal_per hh).along_per hp₀.ray_per).behind hp hh))

theorem patch_per (hp : Per p) (hp₀ : Per p₀) (hh : Per (space h)) :
    Per (patch h p₀ p) :=
  (const (1 / 2 : ℝ)).mul ((hp.div_per.add (hp.twist_per hp₀ hh)).sub
    (hp₀.div_per.carry_per hp hp₀ hh))

theorem solve_per {f : Z → E} (hf : Per f) (hp : Per p) (hp₀ : Per p₀) (hh : Per (space h)) :
    Per (solve h p₀ p f) := by
  intro z k
  unfold solve
  rw [u_time z k]
  exact intervalIntegral.integral_congr fun t _ => by
    rw [hp.back_step hh, hp₀.front_step hh, hf _ k]

end Per

/-! ## Constructing the deformed phase

Here the key is that at fixed `z`, `p → p₀(back p)` is a contraction.
We prove continuity under mild hypotheses. Smoothness comes together
with derivative estimates elsewhere in the proof.
-/

/-- Fixed point equation's right side. -/
def test (h : X → ℝ) (p₀ : Z → ℝ) (z : Z) (a : ℝ) : ℝ :=
  p₀ (back h (fun _ => a) z)

def halfFix (f : ℝ → ℝ) : ℝ :=
  open Classical in
  if h : ContractingWith (1 / 2) f then ContractingWith.fixedPoint f h else 0

def phase (h : X → ℝ) (p₀ : Z → ℝ) (z : Z) : ℝ :=
  halfFix (test h p₀ z)

theorem Per.phase_per {h : X → ℝ} {p₀ : Z → ℝ}
    (hp₀ : Per p₀) (hh : Per (space h)) : Per (phase h p₀) := by
  intro z k
  unfold phase
  exact congrArg halfFix (funext fun a => hp₀.behind (const a) hh z k)

/-- Flat shear and regularity of data on the initial slice. -/
structure Shallow (h : X → ℝ) (p₀ : Z → ℝ) : Prop where
  height (z : Z) : ContDiffAt ℝ 5 (space h) z
  initial {z : Z} : z.u = 0 → ContDiffAt ℝ 5 p₀ z
  slope {z : Z} : z.u = 0 → |normal h p₀ z| ≤ 1 / 4
  shift {z : Z} : z.u = 0 → |p₀ z| * ‖n h z‖ ≤ ‖z.ξ‖ / 4

namespace Shallow

variable {h : X → ℝ} {p₀ : Z → ℝ} {z : Z}
variable (b : Shallow h p₀)
include b

theorem slope_scaled (hz : Time z) {y : Z} (hy : y.u = 0) :
    |z.u * normal h p₀ y| ≤ 1 / 2 := by
  rw [abs_mul]
  exact (mul_le_mul hz.le (b.slope hy) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem test_deriv (z : Z) (a : ℝ) :
    HasDerivAt (test h p₀ z) (-(z.u * normal h p₀ (back h (fun _ => a) z))) a := by
  have d : HasDerivAt (fun t => back h (fun _ => t) z) (-(z.u • nv h z)) a := by
    unfold back flow
    simpa only [one_smul, Pi.smul_apply] using
      (((hasDerivAt_id' a).smul_const (nv h z) |>.const_add (eu - space h z • es)).const_smul
        z.u).const_sub z
  have e := (b.initial (back_u (h := h) (z := z) (p := fun _ => a))).differentiableAt (by decide)
  have j := e.hasFDerivAt.comp_hasDerivAt _ d
  have t : joint (nv h z) p₀ (back h (fun _ => a) z) = normal h p₀ (back h (fun _ => a) z) := by
    rw [← joint_nv _ e, nv_eq h back_x]
  unfold joint at t
  rw [map_neg, map_smul, t] at j
  exact j

theorem contract (hz : Time z) : ContractingWith (1 / 2) (test h p₀ z) := by
  refine ⟨by norm_num, lipschitzWith_of_nnnorm_deriv_le
    (fun a => (b.test_deriv z a).differentiableAt) fun a => ?_⟩
  rw [ (b.test_deriv z a).deriv, nnnorm_neg, ← NNReal.coe_le_coe]
  simpa using b.slope_scaled hz (back_u (h := h) (z := z) (p := fun _ => a))

theorem fixed (hz : Time z) :
    phase h p₀ z = p₀ (back h (phase h p₀) z) := by
  change phase h p₀ z = test h p₀ z (phase h p₀ z)
  rw [phase, halfFix, dite_eq_left (b.contract hz)]
  exact (b.contract hz).fixedPoint_isFixedPt.symm

theorem unique (hz : Time z) {a : ℝ} (ha : test h p₀ z a = a) :
    phase h p₀ z = a := by
  rw [phase, halfFix, dite_eq_left (b.contract hz)]
  exact ((b.contract hz).fixedPoint_unique ha).symm

theorem ahead (hz : z.u = 0) {u : ℝ} (hu : |u| < 2) :
    phase h p₀ (front h p₀ z u) = p₀ z := by
  apply b.unique (front_time hz hu)
  have e : flow h (fun _ => p₀ z) (front h p₀ z u) = flow h p₀ z :=
    flow_equal front_x rfl
  rw [test, back, front_u hz, e, front, add_sub_cancel_right]

theorem continuous (hz : Time z) : ContinuousAt (phase h p₀) z := by
  let a := phase h p₀ z
  have test_cont : ContinuousAt (fun y => test h p₀ y a) z :=
    (b.initial back_u).continuousAt.comp
      (back_cd (k := 0) ((b.height _).of_le (by decide)) contDiffAt_const).continuousAt
  have eqn {y : Z} (hy : Time y) : Function.IsFixedPt (test h p₀ y) (phase h p₀ y) :=
    (b.fixed hy).symm
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim := (tendsto_const_nhds (x := a) |>.dist test_cont).div_const
    (1 - ((1 / 2 : NNReal) : ℝ))
  dsimp only at hlim
  rw [show test h p₀ z a = a from eqn hz, dist_self, zero_div] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [hz.mem] with y hy
  rw [dist_comm]
  exact (b.contract hy).dist_le_of_fixedPoint a (eqn hy)

theorem bend (hc : ∀ z, Time z → ContDiffAt ℝ 5 (phase h p₀) z) :
    Bend h p₀ (phase h p₀) := by
  refine ⟨?_, fun hz hu => b.ahead hz hu⟩
  intro z hz
  refine ⟨b.height z, hc z hz, b.initial back_u, b.height _, ?_,
    hz.mem.mono fun _ hy => b.fixed hy⟩
  have hb := b.slope_scaled hz (back_u (z := z) (h := h) (p := phase h p₀))
  linarith only [(abs_le.mp hb).1]

/-- Under the shear, frequency norm is preserved within factor two. -/
theorem stretch_front (hz : z.u = 0) {u : ℝ} (hu : |u| < 2) :
    ‖(front h p₀ z u).ξ‖ ∈ Icc (‖z.ξ‖ / 2) (2 * ‖z.ξ‖) := by
  have e := abs_norm_sub_norm_le (front h p₀ z u).ξ z.ξ
  have bd := mul_le_mul hu.le (b.shift hz) (by positivity) (by norm_num)
  have eqn : ‖(front h p₀ z u).ξ - z.ξ‖ = |u| * (|p₀ z| * ‖n h z‖) := by
    rw [front_eq]
    simp [Z.ξ, norm_smul, mul_assoc]
  obtain ⟨l, r⟩ := abs_le.mp ((e.trans_eq eqn).trans bd)
  constructor <;> linarith only [l, r, norm_nonneg z.ξ]

end Shallow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Ri.Temporal
