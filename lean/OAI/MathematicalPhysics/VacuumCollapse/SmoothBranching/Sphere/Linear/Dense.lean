module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.VaryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear.Density
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Average
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Physical density from single mode solvability (V.C6; PRS I.C)

Part I (`Vary` below): compatibility of the normalized gravitational
and gas operators with the physical linearized equations, including
conservation and rotation properties for use by the radial solver. See
`makeVaryAPI`.

Part II (`Density` below): deduction of physical density as needed for
the retraction argument, assuming the radial solver of V.C6.

First: construction of a temporal-mode seed matching a given conserved source
near the axis. Instead of analytic approximation there, we use flatness:
cut off the physical source, project to conserved sources preserving
support, and solve using the retarded wave kernel. All steps preserve
the temporal mode. No angular restrictions.

We then approximate in two stages:

* `reach_mode` handles a temporal mode source. Subtract the response to
  the center seed to reduce to sources vanishing near the axis; cut off
  high angular frequencies and appeal to the radial solver.
* `reach_all` cuts off high temporal frequencies in a fixed twisted class.

Both cutoffs are approximate identities, acting by averaging symmetries
of the conservation law in the relevant region. See `makeDensityAPI`
for the final result. We give this reduction also in a version with a
homogeneous weight for PRS, allowing a full cylinder and multiple axes.

Cf. Xb2.2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions

/-! # Part I: compatibility -/

section
namespace Vary

open _root_.Set _root_.Filter MeasureTheory _root_.Matrix
open Cyl Render EAlg WJ
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {n : ℕ} {S : Stage} {x : V 4} {g T : Tensor}

/-! ## Chart divergence

Convert normalized divergence to physical-coordinate covariant divergence;
thence chart covariance is just the usual tensorial identity.
-/

/-- Actual physical density. -/
def physical (T : Tensor) (x : V 4) : Ten ℝ := (rad x ^ 2)⁻¹ • T x

lemma physical_cd (hx : x ≠ 0) {n : ℕ∞ω} (ht : ContDiffAt ℝ n T x) :
    ContDiffAt ℝ n (physical T) x :=
  (((contDiffAt_rad hx).pow 2).inv (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')).smul ht

lemma divert_eq_zero_iff (hx : x ≠ 0) (g : Tensor) (ht : ContDiffAt ℝ 1 T x) :
    divert g T x = 0 ↔ dvg (j1 g x) (j1 (physical T) x) = 0 := by
  have he : T =ᶠ[𝓝 x] (fun y => rad y ^ 2 • physical T y) :=
    (eventually_ne_nhds hx).mono fun _ hy =>
      (smul_inv_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hy).ne') _).symm
  rw [divert_congr .rfl he,
    divert_physical hx g ((physical_cd hx ht).differentiableAt (by decide)),
    smul_eq_zero_iff_right (pow_ne_zero _ (rad_pos_iff.mpr hx).ne')]

/-- Actual physical covariant tensor. -/
def lower (g T : Tensor) (x : V 4) : Ten ℝ :=
  (raise (g x))⁻¹ *ᵥ physical T x

lemma raise_lower (hd : (met g x).det ≠ 0) :
    raise (g x) *ᵥ lower g T x = physical T x := by
  rw [lower, mulVec_mulVec, mul_inv_mat (raise_det hd), one_mulVec]

lemma lower_cd (hx : x ≠ 0) {n : ℕ∞ω} (hg : ContDiffAt ℝ n g x)
    (hd : (met g x).det ≠ 0) (ht : ContDiffAt ℝ n T x) :
    ContDiffAt ℝ n (lower g T) x :=
  ((raise_cd hg hd).matrix_inv (raise_det hd)).matrix_mulVec (physical_cd hx ht)

lemma paint_lower (g T : Tensor) (x : V 4) :
    paint g x (T x) = mat (rev (g x) (lower g T x)) := by
  rw [paint_apply, lower, physical, mulVec_smul, rev_smul, map_smul]

lemma divert_lower [GeometryAPI] (hx : x ≠ 0) (hg : ContDiffAt ℝ 1 g x)
    (hd : (met g x).det ≠ 0) (ht : ContDiffAt ℝ 1 T x) :
    divert g T x = 0 ↔ Coord.div (met g) (met (lower g T)) x = 0 := by
  have he : physical T =ᶠ[𝓝 x] (fun y => raise (g y) *ᵥ lower g T y) :=
    (eventually_det_ne hg.continuousAt hd).mono fun _ h => (raise_lower h).symm
  rw [divert_eq_zero_iff hx g ht, j1_congr he, dvg_raise (hg.differentiableAt (by decide))
    ((lower_cd hx hg hd ht).differentiableAt (by decide)) hd,
    smul_eq_zero_iff_right (dvol_pos hd).ne']
  have hd' : ((mat (g x))⁻¹).det ≠ 0 := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hd
  rw [← mulVec_zero ((mat (g x))⁻¹), (mv_inj hd').eq_iff, mulVec_zero]
  rfl

lemma shotCd (h : BaseShot n S) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 S.g x :=
  (h.valid.g_cd hx).of_le (by
    exact_mod_cast (le_trans (by decide) h.valid.order : 1 ≤ n))

attribute [local instance] makeCurvatureAPI

lemma div_lower_pullback [GeometryAPI]
    {φ : V 4 → V 4} {z : V 4} (hφ : ContDiffAt ℝ 2 φ z)
    (hj : (jacmat φ z).det ≠ 0) (hx : φ z ≠ 0)
    (hg : ContDiffAt ℝ 1 g (φ z)) (hd : (met g (φ z)).det ≠ 0)
    (ht : ContDiffAt ℝ 1 T (φ z))
    (hc : divert g T (φ z) = 0) :
    Coord.div (Coord.pullback φ (met g)) (Coord.pullback φ (met (lower g T))) z = 0 := by
  have hm : Coord.IsMetricAt 1 (met g) (φ z) := mat_isMetricAt hg hd
  rw [hm.div_pullback hφ hj, (divert_lower hx hg hd ht).mp hc, mulVec_zero]
  exact mat.contDiff.contDiffAt.fun_comp (φ z) (lower_cd hx hg hd ht)

private lemma revoke (g v : Ten ℝ) (hd : (mat g).det ≠ 0) (J : M) (hj : J.det ≠ 0) :
    let G := pull (mat g) J
    let H := pull (mat (rev g v)) J
    H - ((G⁻¹ * H).trace / 2) • G = pull (mat v) J := by
  have eq := congrArg mat (rev_pullMat hj g (rev g v))
  rw [rev_rev hd] at eq
  nth_rw 1 [rev] at eq
  rw [tr_trace, map_sub, map_smul, mat_pullMat, mat_pullMat, mat_pullMat] at eq
  exact eq

public lemma divert_paint [GeometryAPI] (hx : x ≠ 0) (hg : ContDiffAt ℝ 1 g x)
    (hd : (met g x).det ≠ 0) (ht : ContDiffAt ℝ 1 T x) :
    let H := fun y => paint g y (T y)
    let G := met g
    divert g T x = 0 ↔ Coord.div G
      (fun y => H y - (((G y)⁻¹ * H y).trace / 2) • G y) x = 0 := by
  let H := fun y => paint g y (T y)
  let G := met g
  have he : (fun y => H y - (((G y)⁻¹ * H y).trace / 2) • G y) =ᶠ[𝓝 x] met (lower g T) := by
    filter_upwards [eventually_det_ne hg.continuousAt hd] with y hy
    simp only [H, paint_lower]
    simpa only [pull, transpose_one, one_mul, mul_one] using!
      revoke _ (lower g T y) hy 1 (by simp)
  change _ ↔ Coord.div G (fun y => H y - (((G y)⁻¹ * H y).trace / 2) • G y) x = 0
  rw [divert_lower hx hg hd ht, Coord.div_congr .rfl he]

lemma cons_pull [GeometryAPI] (h : BaseShot n S) (ht : IsCd 1 T)
    {φ : V 4 → V 4} {z : V 4} (hφ : ContDiffAt ℝ 2 φ z)
    (hj : (jacmat φ z).det ≠ 0) (hx : φ z ≠ 0)
    (hc : divert S.g T (φ z) = 0) :
    let g := Coord.pullback φ (met S.g)
    let H := Coord.pullback φ (painted S T)
    Coord.div g (fun y => H y - (((g y)⁻¹ * H y).trace / 2) • g y) z = 0 := by
  dsimp only
  refine (Coord.div_congr .rfl ?_).trans
    (div_lower_pullback hφ hj hx (shotCd h hx) (h.det hx) (ht.contDiffAt hx) hc)
  have hd : ContinuousAt (fun y => (jacmat φ y).det) z :=
    (hφ.jacmat (r := 1) (by decide)).matrix_det.continuousAt
  filter_upwards [hφ.continuousAt.eventually_ne hx, hd.eventually_ne hj] with y hy hj
  simp only [Coord.pullback, painted, paint_lower]
  exact revoke _ _ (h.det hy) _ hj

/-! ## Spherical symmetry on the region -/

/-- Region through the match (a bit larger than `lease`). -/
def zone : Set (V 4) := region (cut 0.210)

lemma lease_subset : lease ⊆ zone :=
  region_mono (cut_strictMonoOn (by norm_num) (by norm_num) (by norm_num)).le

lemma zone_open : IsOpen zone := isOpen_region

variable (R : SO)

lemma no_frost (h : BaseShot n S) (hx : x ∈ zone) : frost x = 1 := by
  have hlat : lat x ≤ cut 0.210 := hx.2.le
  have hi := mem_domI_of_lat hx.1 (hlat.trans_lt (cut_lt_one (by norm_num)))
  rw [← ofI_toI hi] at hlat ⊢
  have hr := (lat_ofI_le (radiusAt_half.le.trans (by norm_num))).mp hlat
  exact h.valid.no_frost (hr.trans (by norm_num))

@[expose] public def mov : V 4 →L[ℝ] V 4 := matCL 4 4 (SO.spin R)

lemma mov_apply (x : V 4) : mov R x = R.spin *ᵥ x := rfl

lemma mov_rad (x : V 4) : rad (mov R x) = rad x := R.rad_spin x

lemma mov_ne : mov R x ≠ 0 ↔ x ≠ 0 := by
  simp only [← rad_pos_iff, mov_rad]

lemma mov_lat (x : V 4) : lat (mov R x) = lat x := by
  rw [lat, mov_rad, mov_apply, R.spin_mulVec, lat]
  rfl

lemma mov_mem {a : ℝ} : mov R x ∈ region a ↔ x ∈ region a := by
  simp only [mem_region, mov_ne, mov_lat]

lemma mov_jac (x : V 4) : jacmat (mov R) x = SO.spin R := by
  apply (matCL 4 4).injective
  rw [matCL_jacmat, (mov R).fderiv]; rfl

lemma spin_det : (SO.spin R).det ≠ 0 := by rw [R.det_spin]; exact one_ne_zero

lemma pull_mov (h : BaseShot n S) (hx : x ∈ zone) :
    pull (met S.g (mov R x)) R.spin = met S.g x := by
  refine (h.valid.spin R x).trans ?_
  rw [← mov_apply, no_frost h hx, no_frost h ((mov_mem R).mpr hx), div_one, one_smul]

/-- Symmetries needed for density. Rotational symmetry can be regional. -/
public structure Round (g : Tensor) (α : ℝ) : Prop where
  cd {x : V 4} : x ≠ 0 → ContDiffAt ℝ 1 g x
  det {x : V 4} : x ≠ 0 → (met g x).det ≠ 0
  css : IsCSS g
  rot (R : SO) {x : V 4} : x ∈ region α → pull (met g (mov R x)) R.spin = met g x

variable {α : ℝ}

lemma shot_round (h : BaseShot n S) (ha : region α ⊆ zone) : Round S.g α :=
  ⟨shotCd h, h.det, h.valid.css_g, fun Q _ hx => pull_mov Q h (ha hx)⟩

lemma round_mov (h : Round g α) (hx : x ∈ region α) :
    pullMat R.spin *ᵥ g (mov R x) = g x := by
  apply mat_injective
  rw [mat_pullMat]
  exact h.rot R hx

/-! ## Action on any density -/

/-- Densitized action by a rotation, also valid on the cap. -/
def turn (T : Tensor) (x : V 4) : Ten ℝ := weigh R.spin *ᵥ T (mov R x)

lemma turn_one (T : Tensor) : turn 1 T = T := by
  funext x
  rw [turn, mov_apply, SO.spin_one, weigh_one, one_mulVec, one_mulVec]

lemma turn_mul (Q : SO) (T : Tensor) : turn (R*Q) T = turn Q (turn R T) := by
  funext x
  simp only [turn, mov_apply, SO.spin_mul, weigh_mul, mulVec_mulVec]

lemma lower_turn (h : Round g α) (hx : x ∈ region α) (T : Tensor) :
    lower g (turn R T) x = pullMat R.spin *ᵥ lower g T (mov R x) := by
  apply mv_inj (raise_det (h.det hx.1))
  rw [raise_lower (h.det hx.1), ← round_mov R h hx,
    raise_pullMat (spin_det R), raise_lower (h.det ((mov_ne R).mpr hx.1)),
    physical, physical, mov_rad, mulVec_smul]
  rfl

lemma paint_turn (h : Round g α) (hx : x ∈ region α) (T : Tensor) :
    paint g x (turn R T x) = orbit (fun y => paint g y (T y)) x R := by
  rw [paint_lower, lower_turn R h hx, ← round_mov R h hx, rev_pullMat (spin_det R),
    mat_pullMat, orbit, paint_lower]; rfl

lemma turn_cd {k : ℕ∞ω} (ht : ContDiffAt ℝ k T (mov R x)) :
    ContDiffAt ℝ k (turn R T) x :=
  contDiffAt_const.matrix_mulVec (ht.fun_comp x (mov R).contDiff.contDiffAt)

lemma turn_cons [GeometryAPI] (h : Round g α) (hx : x ∈ region α)
    (ht : ContDiffAt ℝ 1 T (mov R x))
    (hc : divert g T (mov R x) = 0) :
    divert g (turn R T) x = 0 := by
  have hn := (mov_ne R).mpr hx.1
  have he := isOpen_region.eventually_mem hx
  rw [divert_lower hx.1 (h.cd hx.1) (h.det hx.1) (turn_cd R ht)]
  refine (Coord.div_congr ?_ ?_).trans
    (div_lower_pullback (mov R).contDiff.contDiffAt
      (by rw [mov_jac]; exact spin_det _) hn (h.cd hn) (h.det hn) ht hc)
  · filter_upwards [he] with y hy
    rw [Coord.pullback, mov_jac, h.rot R hy]
  · filter_upwards [he] with y hy
    rw [Coord.pullback, mov_jac, met, lower_turn R h hy, mat_pullMat]; rfl

/-! ## Nonlinear gravitational term, and its variation -/

public lemma paint_grav [GeometryAPI] (hx : x ≠ 0) (hg : ContDiffAt ℝ 2 g x)
    (hd : (met g x).det ≠ 0) :
    paint g x (grav g x) = Coord.ricci (met g) x := by
  rw [paint_lower, lower, physical, grav_physical hx,
    inv_smul_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hx).ne'),
    ein_ricci hg hd, zero_smul, sub_zero, dewitt_mulVec,
    smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0), mulVec_mulVec,
    inv_mul_mat (raise_det hd), one_mulVec, rev_rev hd]
  exact mat_ten_of_isSymm (mat_isMetricAt hg hd).isSymm_ricci

variable {v : Tensor}

public lemma varies_grav (hx : x ≠ 0) (hg : IsCd 2 g) (hd : (met g x).det ≠ 0)
    (hv : IsCd 2 v) :
    Varies (fun t => grav (g + t • v) x) (grav g x) (gravLin g v x) := by
  refine ⟨by rw [zero_smul, add_zero], ?_⟩
  have h := grav_deriv (g := fun t => g + t • v) (h := v) (z := 0) hx
    (by rw [zero_smul, add_zero]; exact hd) (rj2_linear.deriv_line hg hv)
  simpa only [zero_smul, add_zero] using h

/-- Local metric derivative of `paint`. -/
public def dPaint (g : Tensor) (x : V 4) (u : Ten ℝ) : Ten ℝ →L[ℝ] M :=
  fderiv ℝ (fun z => paint (fun _ => z) x u) (g x)

lemma paint_const (g : Tensor) (x : V 4) :
    paint (fun _ => g x) x = paint g x :=
  ContinuousLinearMap.ext fun _ => by rw [paint_apply, paint_apply]

public lemma dPaint_zero (g : Tensor) (x : V 4) : dPaint g x 0 = 0 := by
  simp [dPaint]

public lemma varies_paint (hx : x ≠ 0) (hd : (met g x).det ≠ 0)
    (v : Tensor) {f : ℝ → Ten ℝ} {u w : Ten ℝ} (hf : Varies f u w) :
    Varies (fun t => paint (g + t • v) x (f t)) (paint g x u)
      (dPaint g x u (v x) + paint g x w) := by
  let p := fun z => paint (fun _ => z) x
  have hp : DifferentiableAt ℝ p (g x) :=
    (cd_paint (g := fun z _ => z) (f := fun _ => x) (k := 1)
      contDiffAt_id contDiffAt_const hx hd).differentiableAt (by decide)
  have hg := Varies.line (g x) (v x)
  have e : dPaint g x u (v x) = fderiv ℝ p (g x) (v x) u :=
    (hg.map (hp.clm_apply (differentiableAt_const u))).unique ((hg.map hp).apply_const u)
  rw [e, ← paint_const g x]
  exact ((hg.map hp).clm_apply hf).congr (.of_forall fun t =>
    DFunLike.congr_fun (paint_const (g + t • v) x) _)

lemma paint_gravLin [GeometryAPI] (hx : x ≠ 0) (hg : IsCd 2 g) (hd : (met g x).det ≠ 0)
    (hv : IsCd 2 v) :
    paint g x (gravLin g v x) =
      Coord.linRic (met g) (met v) x - dPaint g x (grav g x) (v x) := by
  rw [eq_sub_iff_add_eq', Coord.linRic]
  symm
  apply HasDerivAt.deriv
  refine ((varies_paint hx hd v (varies_grav hx hg hd hv)).congr ?_).deriv
  filter_upwards [eventually_det_ne (Varies.line (g x) (v x)).tendsto hd] with t ht
  rw [paint_grav (g := g + t • v) hx ((hg.contDiffAt hx).add ((hv.contDiffAt hx).const_smul t)) ht]
  have : met (g + t • v) = met g + t • met v := by
    funext y
    simp only [met, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rw [this]

/-! ## Physical stress -/

open Render.Gas

variable {U : Light} {e : Seed} {B : Launch} {k : ℕ}

lemma sound_cd (hg : Sound n g) : IsCd 2 g :=
  let ⟨_, h⟩ := hg.cd
  h.1.of_le (by decide)

lemma launch_sq (hb : (phaseGauge 1 k).mem B) : (phaseGauge 2 k).mem (B^2) := by
  obtain ⟨_, hb⟩ := hb
  rw [sq]
  exact ⟨_, PhaseBall.mul hb hb⟩

lemma launch_one (he : (srcG 1 8).mem e) : (phaseGauge 2 1).mem (e.2 ^ 2) :=
  phase_mem_lower (launch_sq (srcG_mem.mp he).2) (by decide)

public lemma paint_stress (hx : x ≠ 0) (hd : Sliced (met g x)) (hu : Profile 2 (U x)) :
    paint g x (stressTen (g x) (U x)) = tensor (met g x) (phys U x) := by
  change Sliced (mat (g x)) at hd
  have hn := neg_pos.mp (Real.sqrt_pos.mp (Gas.volume_pos hd))
  have hm := mat_ten_of_isSymm (isSymm_tensor (mat (g x)) (phys U x))
  have he : stressTen (g x) (U x) =
      rad x^2 • (raise (g x) *ᵥ ten (tensor (mat (g x)) (phys U x))) := by
    rw [stressTen_eq, Gas.stress_eq hd hx hu, pull, hd.isSymm.inv.eq,
      map_smul, map_smul, raise_mulVec, hm, dvol, abs_of_neg hn]
  rw [he, map_smul, paint_apply, smul_inv_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr hx).ne'),
    mulVec_mulVec, inv_mul_mat (raise_det hd.det_ne), one_mulVec,
    rev, tr_trace, hm, trace_tensor hd, zero_div, zero_smul, sub_zero, hm]
  rfl

lemma paint_field (hg : Sound n g) (hb : (phaseGauge 2 1).mem B) (hx : x ≠ 0) :
    paint g x (stressField g B x) = tensor (met g x) (phys (light g B) x) := by
  rw [stressField_apply g B hx]
  exact paint_stress hx (hg.base.good _ hx) ((hg.sol hb).phase.profile x)

section

variable [CoreAPI]

lemma paint_direct (h : BaseShot n S) (hn : 100 ≤ n)
    (hb : (phaseGauge 2 100).mem B) (x) (hx : x ∈ lease) :
    painted S (stressField S.g B) x = tensor (met S.g x) (phys (light S.g B) x) :=
  paint_field (h.sound (by omega)) (phase_mem_lower hb (by decide)) hx.1

variable [GeometryAPI]

lemma stress_eq (h : BaseShot n S) (hn : 8 ≤ n) (hx : x ∈ zone) :
    grav S.g x = stressSeed S.seed x := by
  have hs := h.sound hn
  have hb : (phaseGauge 2 1).mem (S.launch ^ 2) := launch_one (src_lower h.src hn)
  apply paint_injective hx.1 (h.det hx.1)
  rw [paint_grav hx.1 ((sound_cd hs).contDiffAt hx.1) (h.det hx.1),
    h.matched.ricci h.valid hx, ← paint_field hs hb hx.1]
  rfl

lemma grav_stress (h : BaseShot n S) (hn : 8 ≤ n) (hx : x ∈ zone) :
    grav S.g x = stressTen (S.g x) ((S.root x)^2) := by
  rw [stress_eq h hn hx, ← h.matched _ hx, ← stressField_apply _ _ hx.1]; rfl

/-- Nonlinear physical equation. At our background solution, differentiating
only the input of paint suffices since the unpainted residual is zero. -/
def paintedResidual (e : Seed) (x : V 4) : M :=
  paint e.1 x (stressOp e x)

lemma deriv_residual (h : BaseShot n S) (hn : 8 ≤ n)
    (he : (srcG 1 8).mem e) (hx : x ∈ zone) :
    HasDerivAt (fun t : ℝ => paintedResidual (S.seed + t • e) x)
      (painted S (stressLin S.seed e) x) 0 := by
  have hd := h.det hx.1
  have hs : Varies (fun t => stressSeed (S.seed + t • e) x)
      (stressSeed S.seed x) (dStressSeed S.seed e x) :=
    ⟨by simp, (h.law hn).deriv_snd he x⟩
  have hv := (varies_paint hx.1 hd e.1
    ((varies_grav hx.1 (sound_cd (h.sound hn)) hd ((src_cd he).of_le (by decide))).sub hs)).deriv
  rw [stress_eq h hn hx, sub_self, dPaint_zero, _root_.zero_apply, zero_add] at hv
  simp only [stressLin, paintedResidual, stressOp]
  exact hv

end

/-! ## Regularity of the local term -/

lemma kernel_shell {G : Ten ℝ} (hg : Sliced (mat G)) : InShell ∞ kernelTen G where
  out _ _ hp := not_ne_iff.mp fun he => hp (Ioo_subset_Icc_self (kernelTen_support he))
  smooth _ _ := cd_kernelTen contDiffAt_fst contDiffAt_snd hg le_rfl

lemma kernel_deriv_shell {G : Ten ℝ} (hg : Sliced (mat G)) :
    InShell ∞ dKernelTen G :=
  (kernel_shell hg).fderiv_left (by simp)

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E} {G : E → Ten ℝ} {u : E → V 3 → ℝ}

lemma matter_shell (hg : ContDiffAt ℝ n G a) (hs : Sliced (mat (G a)))
    (hu : ∀ p, ContDiffAt ℝ n (Function.uncurry u) (a, p)) :
    InShell n (fun y p => u y p • dKernelTen (G y) p) a where
  out y p hp := by rw [(kernel_deriv_shell hs).out _ _ hp, smul_zero]
  smooth p _ := by
    have hd := ((kernel_deriv_shell hs).cd p).of_le
      (show (n : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    have hz := hd.fun_comp (a, p) ((hg.fun_comp (a, p) contDiffAt_fst).prodMk contDiffAt_snd)
    exact (hu p).smul hz

lemma dPaint_cd {g : E → Tensor} {x : E → V 4} {v : E → Ten ℝ}
    (hx : ContDiffAt ℝ n x a) (hg : ContDiffAt ℝ k (fun y => g y (x y)) a)
    (hv : ContDiffAt ℝ n v a) (hk : (k : ℕ∞ω)+1 ≤ n) (hne : x a ≠ 0)
    (hd : (met (g a) (x a)).det ≠ 0) :
    ContDiffAt ℝ k (fun y => dPaint (g y) (x y) (v y)) a := by
  refine ContDiffAt.fderiv (f := fun y G => paint (fun _ => G) (x y) (v y)) ?_ hg hk
  exact (cd_paint (p := (a, g a (x a))) (g := fun z _ => z.2) contDiffAt_snd
    (hx.fun_comp _ contDiffAt_fst) hne hd).clm_apply (hv.fun_comp _ contDiffAt_fst)

end

/-- Kernel part of the local term, acting on a metric variation. -/
def puller (S : Stage) (x : V 4) : Ten ℝ →L[ℝ] Ten ℝ :=
  ∫ p, (S.root x^2) p • dKernelTen (S.g x) p

lemma localStress_eq (S : Stage) (x : V 4) :
    localStress S x =
      dPaint S.g x (stressTen (S.g x) (S.root x^2)) +
        (paint S.g x).comp (puller S x) := rfl

lemma localStress_cd (hk : 100+k ≤ n)
    {F : ℝ → Stage} {a : ℝ} (h : Stage.SmoothAt n F a)
    (hb : BaseShot n (F a)) (hx : x ≠ 0) :
    ContDiffAt ℝ k (fun z : ℝ × V 4 => localStress (F z.1) z.2) (a, x) := by
  let u := fun z : ℝ × V 4 => (F z.1).root z.2 ^ 2
  have hu (p) : ContDiffAt ℝ n (Function.uncurry u) ((a, x), p) :=
    ((h.root hx p).fun_comp ((a, x), p) (contDiffAt_fst.fst.prodMk
      (contDiffAt_fst.snd.prodMk contDiffAt_snd))).pow 2
  have le : (k : ℕ∞ω) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have lt : (k : ℕ∞ω)+1 ≤ n := by exact_mod_cast (by omega : k+1 ≤ n)
  have hs := hb.good _ hx
  have fin : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hv := cd_stressTen (h.g hx) hs (fun p _ => hu p) fin
  simp_rw [localStress_eq]
  refine (dPaint_cd (a := (a, x)) (x := Prod.snd) (g := fun z => (F z.1).g)
    contDiffAt_snd ((h.g hx).of_le le) hv lt hx hs.det_ne).add ?_
  refine ContDiffAt.of_le ?_ le
  exact (cd_paint (p := (a, x)) (f := Prod.snd) (g := fun z => (F z.1).g)
    (h.g hx) contDiffAt_snd hx hs.det_ne).clm_comp
    ((matter_shell (h.g hx) hs hu).cd_integral fin)

/-! ## The physical equation and conservation -/

lemma integrable_puller (h : BaseShot n S) (hx : x ≠ 0) :
    Integrable (fun p => (S.root x^2) p • dKernelTen (S.g x) p) :=
  (matter_shell (h.valid.g_cd hx) (h.good _ hx) (u := fun y => S.root y^2)
    (fun p => by exact (h.valid.root_cd hx p).pow 2)).integrable

section

variable [CoreAPI]

lemma dStress_split (h : BaseShot n S) (hn : 8 ≤ n)
    (he : (srcG 1 8).mem e) (hx : x ∈ zone) :
    dStressSeed S.seed e x =
      stressTen (S.g x) (deltaU S e x) + puller S x (e.1 x) := by
  have hi : Integrable (fun p => deltaU S e x p • kernelTen (S.g x) p) :=
    integrable_kernelTen (h.good _ hx.1) (fun p _ =>
      ((h.deltaU_sol hn he).phase.contDiffAt hx.1).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id))
  have hj := integrable_puller h hx.1
  rw [stressTen, puller, ContinuousLinearMap.integral_apply hj]
  have hj' := (ContinuousLinearMap.apply ℝ _ (e.1 x)).integrable_comp hj
  refine Eq.trans ?_ (integral_add hi hj')
  rw [dStressSeed, dStress_apply _ _ _ _ hx.1, ← h.matched _ hx]
  rfl

variable [GeometryAPI]

lemma stress_formula (h : BaseShot n S) (hn : 8 ≤ n)
    (he : (srcG 1 8).mem e) (hx : x ∈ zone) :
    painted S (stressLin S.seed e) x =
      Coord.linRic (met S.g) (met e.1) x - localStress S x (e.1 x) -
        tensor (met S.g x) (phys (deltaU S e) x) := by
  rw [stressLin]
  change paint S.g x (gravLin S.g e.1 x - dStressSeed S.seed e x) = _
  rw [map_sub, paint_gravLin hx.1 (sound_cd (h.sound hn)) (h.det hx.1)
      ((src_cd he).of_le (by decide)), grav_stress h hn hx, localStress_eq,
    _root_.add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    dStress_split h hn he hx, map_add,
    paint_stress hx.1 (h.good _ hx.1) ((h.deltaU_sol hn he).phase.profile x),
    ← sub_sub, sub_right_comm, sub_add_eq_sub_sub]

lemma stress_cons [Gravity.API] [Conservation] (h : BaseShot n S) (hn : 100 ≤ n)
    (he : (srcG 1 100).mem e) (hx : x ∈ zone) :
    divert S.g (stressLin S.seed e) x = 0 := by
  have hn' : 8 ≤ n := by omega
  have ds := src_lower h.src hn'
  have hg : IsCd 3 S.g := (src_cd ds).of_le (by decide)
  have hv : IsCd 3 e.1 := (src_cd he).of_le (by decide)
  have ha := congrFun (Gravity.API.bianchi_lin h.good hg hv) x
  have hb := congrFun ((h.sound hn').divert_dStressSeed (srcG_mem.mp ds).2
    (src_lower he (by decide))) x
  have hc : grav S.g =ᶠ[𝓝 x] stressSeed S.seed :=
    (zone_open.eventually_mem hx).mono fun _ hy => stress_eq h hn' hy
  rw [Pi.add_apply, divertLin_congr .rfl .rfl hc] at ha
  have hgv : IsCd 1 (gravLin S.g e.1) := gravLin_isCd h.good hg hv
  have hm := h.dStress_cd (k := 1) (by omega) (src_lower he (by decide))
  rw [stressLin, show S.seed.1 = S.g from rfl, (divert_linear _).sub hgv hm,
    Pi.sub_apply, sub_eq_zero]
  rw [Pi.add_apply, show S.seed.1 = S.g from rfl] at hb
  exact add_right_cancel (ha.trans hb.symm)

omit [GeometryAPI] in
lemma deltaU_zero [BoundsAPI] (h : BaseShot n S) (hn : 8 ≤ n)
    (he : (srcG 1 8).mem e) {p : V 3} (hx : x ∈ zone) (hp : S.root x p = 0) :
    deltaU S e x p = 0 := by
  have ha : Anchor n S.seed.1 :=
    Anchor.of_echo Nat.one_pos (h.valid.css_g.loops 1).echo h.gentle
  obtain ⟨_, hb⟩ := ha.eventually_add_smul hn (.inl rfl) (src_lower h.src hn) he
  have hz : (output 1 S.seed).1 x p = 0 := by
    refine (congrFun (h.matched x hx) p).trans ?_
    change S.root x p ^ 2 = 0
    simp [hp]
  refine IsLocalMin.hasDerivAt_eq_zero ?_ ((h.law hn).deriv_fst he x p)
  filter_upwards [hb] with t ht
  rw [zero_smul, add_zero, hz]
  exact ht.nonneg_light x p

end

/-! ## Nonlinear rotational symmetry -/

/-- Momentum rotation. -/
def mv : V 3 →L[ℝ] V 3 := matCL 3 3 R.1

lemma mv_rad (p : V 3) : rad (mv R p) = rad p := R.rad_mulVec p

lemma mv_ne {p : V 3} (hp : p ≠ 0) : mv R p ≠ 0 := by
  rwa [← rad_pos_iff, mv_rad, rad_pos_iff]

lemma mv_dir (p : V 3) : dir (mv R p) = mv R (dir p) := by
  rw [dir, dir, mv_rad, map_smul]

lemma profile_mv {l : ℕ} {F : V 3 → ℝ} (h : Profile l F) :
    Profile l (fun p => F (mv R p)) := by
  intro p
  dsimp only
  rw [h (mv R p), mv_rad, mv_dir]

def rotB : Launch →ₗ[ℝ] Launch where
  toFun B := fun x p => B (mv R x) (mv R p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rotU (U : Light) (x : V 4) (p : V 3) : ℝ :=
  U (mov R x) (mv R p)

lemma phase_rotU {l : ℕ} {k : ℕ∞ω} (hu : IsPhase l k U) : IsPhase l k (rotU R U) where
  at_zero := by funext p; rw [rotU, map_zero, hu.at_zero]; rfl
  profile _ := profile_mv R (hu.profile _)
  contDiffAt {x p} hx :=
    (hu.contDiffAt ((mov_ne R).mpr hx)).comp (f := (mov R).prodMap (mv R)) (x, p)
      ((mov R).prodMap (mv R)).contDiff.contDiffAt

lemma cross_spin (G p) : cross G R.spin 1 p = mv R p := by
  rw [cross, SO.inv_spin, SO.transpose_spin, inv_inv, one_smul, Bichar.wav,
    R.spin_mulVec_tx, sp_tx]; rfl

lemma phys_rot (U : Light) (x G p) :
    phys (rotU R U) x p = phys U (mov R x) (cross G R.spin 1 p) := by
  rw [cross_spin, phys, phys, mov_rad, mv_rad, mv_dir]; rfl

lemma phys_diff (hu : IsPhase 2 1 U) (hx : x ≠ 0) (p) (hp : p ≠ 0) :
    DifferentiableAt ℝ (Function.uncurry (phys U)) (x, p) := by
  rw [← promote_two]
  exact differentiableAt_promote hx hp (hu.contDiffAt hx).differentiableAt_one

lemma met_cd (hg : Sound n g) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (met g) x :=
  mat.contDiff.contDiffAt.fun_comp x (((sound_cd hg).contDiffAt hx).of_le (by decide))

lemma sliced_near (hg : Sound n g) (hx : x ≠ 0) :
    ∀ᶠ y in 𝓝 x, Sliced (met g y) :=
  (eventually_ne_nhds hx).mono fun _ hy => hg.base.good _ hy

lemma sol_phys (hg : Sound n g) (hx : x ≠ 0) (hu : IsPhase 2 1 U) :
    (∀ p, p ≠ 0 → transport (met g) U x p = 0) ↔
    (∀ p, p ≠ 0 → liouville (met g) (phys U) x p = 0) :=
  transport_zero_iff (met_cd hg hx).differentiableAt_one (sliced_near hg hx)
    hx (.of_forall hu.profile) (fun _ _ => (hu.contDiffAt hx).differentiableAt_one)

/-- Metrics related by rotation on the zone, the right one set up for comparison
of gas on that zone. -/
structure Pair (n : ℕ) (R : SO) (g f : Tensor) : Prop where
  left : Sound n g
  right : Sound n f
  met_eq : ∀ x ∈ zone, met f x = pull (met g (mov R x)) R.spin
  read : ReadZone f zone

variable {R}

namespace Pair

variable {f : Tensor} (h : Pair n R g f)
include h

lemma germ (hx : x ∈ zone) : met f =ᶠ[𝓝 x] Coord.pullback (mov R) (met g) :=
  (zone_open.eventually_mem hx).mono fun y hy => by
    rw [Coord.pullback, mov_jac, h.met_eq _ hy]

lemma paint_grav_eq [GeometryAPI] (hx : x ∈ zone) :
    paint f x (grav f x) =
      pull (paint g (mov R x) (grav g (mov R x))) R.spin := by
  have hy := (mov_ne R).mpr hx.1
  have hd := (h.left.base.good _ hy).det_ne
  have hc := (sound_cd h.left).contDiffAt hy
  have hm : Coord.IsMetricAt 2 (met g) (mov R x) := mat_isMetricAt hc hd
  rw [paint_grav hy hc hd,
    paint_grav hx.1 ((sound_cd h.right).contDiffAt hx.1) (h.right.base.good _ hx.1).det_ne,
    Coord.ricci_congr (h.germ hx), hm.ricci_pullback (mov R).contDiff.contDiffAt
      (by rw [mov_jac]; exact spin_det R), Coord.pullback, mov_jac]

lemma transfer (hx : x ∈ zone) :
    Transfer (met g (mov R x)) R.spin 1 (met f x) 1 := by
  have hg := h.left.base.good _ ((mov_ne R).mpr hx.1)
  have hf := h.right.base.good _ hx.1
  refine ⟨hg, hf, zero_lt_one, ?_, one_mul _, fun v => ?_⟩
  · rw [one_smul, h.met_eq x hx]
  · rw [one_smul, hg.causal_iff, hf.causal_iff, h.met_eq _ hx, bil_pull, R.spin_mulVec]; rfl

lemma transferAt (hx : x ∈ zone) :
    TransferAt (met g) (mov R) 1 (met f) (fun _ => 1) x := by
  have hy := (mov_ne R).mpr hx.1
  refine ⟨(mov R).contDiff.contDiffAt, differentiableAt_const _, met_cd h.left hy,
    met_cd h.right hx.1, sliced_near h.left hy, ?_⟩
  exact (zone_open.eventually_mem hx).mono fun _ hy => by rw [mov_jac]; exact h.transfer hy

lemma transport_rot {p : V 3} (hu : Sol g B U) (hx : x ∈ zone) (hp : rad p = 1) :
    transport (met f) (rotU R U) x p = 0 := by
  have hy := (mov_ne R).mpr hx.1
  refine (sol_phys h.right hx.1 (phase_rotU R hu.phase)).mpr ?_ p
    (rad_pos_iff.mp (by rw [hp]; exact zero_lt_one))
  refine ((h.transferAt hx).iff_zero (phys_diff hu.phase hy) ?_).mpr
    ((sol_phys h.left hy hu.phase).mp (fun _ => hu.forced _ _ hy))
  exact .of_forall fun z p _ => by rw [carry, mov_jac]; exact phys_rot ..

lemma tensor_rot (hu : IsPhase 2 1 U) (hx : x ∈ zone) :
    tensor (met f x) (phys (rotU R U) x) =
      pull (tensor (met g (mov R x)) (phys U (mov R x))) R.spin := by
  have hy := (mov_ne R).mpr hx.1
  have hc (p) (hp : p ≠ 0) : ContinuousAt (phys U (mov R x)) p :=
    (phys_diff hu hy p hp).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hh := promote_homo 2 U (mov R x)
  rw [promote_two] at hh
  rw [(h.transfer hx).tensor_cross hc hh, inv_one, one_smul, funext (phys_rot R U x (met f x))]

lemma sol_rot (hu : Sol g B U) :
    SolOn f zone (rotB R B) 0 (rotU R U) where
  diff _ hx _ _ := ((phase_rotU R hu.phase).contDiffAt hx.1).differentiableAt (by decide)
  bounded := by
    obtain ⟨_, hr⟩ := hu.reg
    unfold rotU
    exact ⟨_, fun _ _ _ _ => PhaseBall.abs_le hr⟩
  trace y p _ _ := by
    rw [rotU, mov_apply, R.spin_mulVec_tx, hu.trace]; rfl
  forced _ _ hx hp := h.transport_rot hu hx hp

variable {C : Launch}

lemma light_eq (hb : (phaseGauge 2 1).mem B) (hc : (phaseGauge 2 1).mem C)
    (he : C = rotB R B) (hx : x ∈ zone) :
    light f C x = rotU R (light g B) x := by
  subst C
  have hu := h.left.sol hb
  exact ((h.right.sol hc).phase.profile x).ext ((phase_rotU R hu.phase).profile x) (by decide)
    (h.right.unique_zone h.read hc (h.sol_rot hu) x hx)

lemma paint_field_eq (hb : (phaseGauge 2 1).mem B) (hc : (phaseGauge 2 1).mem C)
    (he : C = rotB R B) (hx : x ∈ zone) :
    paint f x (stressField f C x) =
      pull (paint g (mov R x) (stressField g B (mov R x))) R.spin := by
  rw [paint_field h.left hb ((mov_ne R).mpr hx.1), stressField_apply f C hx.1,
    h.light_eq hb hc he hx]
  have hu := (h.left.sol hb).phase
  rw [paint_stress hx.1 (h.right.base.good _ hx.1) ((phase_rotU R hu).profile x)]
  exact h.tensor_rot hu hx

end Pair

/-! ## Rotating seed variations -/

variable (R)

lemma rotB_apply (B : Launch) (x p : V 3) :
    rotB R B x p = B (mv R x) (mv R p) := rfl

lemma phase_rotB {l : ℕ} {k : ℕ∞ω} (hb : IsPhase l k B) : IsPhase l k (rotB R B) where
  at_zero := by funext p; rw [rotB_apply, map_zero, hb.at_zero]; rfl
  profile _ := profile_mv R (hb.profile _)
  contDiffAt {x p} hx :=
    (hb.contDiffAt (mv_ne R hx)).comp (f := (mv R).prodMap (mv R)) (x, p)
      ((mv R).prodMap (mv R)).contDiff.contDiffAt

lemma rotB_dilate (a : ℝ) (B : Launch) :
    dilate a (rotB R B) = rotB R (dilate a B) := by
  funext x p
  rw [dilate_apply, rotB_apply, map_smul, rotB_apply, dilate_apply]

lemma rotB_css (hc : IsCSS B) : IsCSS (rotB R B) := by
  intro a ha
  rw [rotB_dilate, hc a ha]

lemma rotB_launch (h : BaseShot n S) : rotB R S.launch = S.launch := by
  funext x p
  have eq := h.valid.root_spin R (tx 0 x) p
  rw [R.spin_mulVec_tx] at eq
  exact eq

variable {m : ℕ} {w : ℝ} {H : Duo Seed}

lemma rotB_poly (hp : LaunchPoly m B) : APoly m (fun R => rotB R B) :=
  IsPoly.pi fun x => IsPoly.pi fun p => hp x p

def rotG : Tensor →ₗ[ℝ] Tensor where
  toFun g := fun x => pullMat R.spin *ᵥ g (mov R x)
  map_add' _ _ := funext fun _ => mulVec_add ..
  map_smul' c g := funext fun x => mulVec_smul (pullMat R.spin) c (g (mov R x))

lemma rotG_apply (g : Tensor) (x : V 4) : rotG R g x = pullMat R.spin *ᵥ g (mov R x) := rfl

def rot : Seed →ₗ[ℝ] Seed :=
  (rotG R).prodMap (rotB R)

lemma cd_rotG {k : ℕ∞ω} (hg : IsCd k g) : IsCd k (rotG R g) where
  at_zero := by rw [rotG_apply, map_zero, hg.at_zero, mulVec_zero]
  contDiffAt {x} hx := contDiffAt_const.matrix_mulVec
    ((hg.contDiffAt ((mov_ne R).mpr hx)).fun_comp x (mov R).contDiff.contDiffAt)

lemma rot_mode (hh : ModeSeed k w H) : ModeSeed k w (fun i => rot R (H i)) where
  cd i := cd_rotG R (hh.cd i)
  phase i := phase_rotB R (hh.phase i)
  wave := hh.wave.map _ fun a _ i => Prod.ext (by
    change dilate a (rotG R (H i).1) = rotG R (dilate a (H i).1)
    funext x
    rw [dilate_apply, rotG_apply, map_smul, rotG_apply, dilate_apply]) (rotB_dilate ..)

lemma rot_poly (hh : PolySeed k m w H) (i) : APoly m (fun R => rot R (H i)) :=
  IsPoly.pair (show APoly m (fun R => rotG R (H i).1) from IsPoly.pi fun x =>
    ((hh.poly i x).map ten.toLinearMap).congr fun R => by
      change ten _ = _
      rw [← ten_mat (rotG _ _ _), rotG_apply, mat_pullMat]; rfl)
    (rotB_poly (hh.launch_poly i))

/-! ## Covariance of the linearizations -/

/-- As above but with seed data related too. We'll use this for the
nearby *nonlinear* inputs on lines through the background. Then
differentiate equivariance in physical variables (hence the use of
`paintedResidual`). -/
structure Compare (n : ℕ) (R : SO) (d e : Seed) : Prop where
  pair : Pair n R d.1 e.1
  left : (srcG 1 8).mem d
  right : (srcG 1 8).mem e
  launch : e.2 = rotB R d.2

namespace Compare

variable {R} {d : Seed} (h : Compare n R d e)
include h

lemma sq_eq : e.2 ^ 2 = rotB R (d.2 ^ 2) := by rw [h.launch]; rfl

lemma light (hx : x ∈ zone) (p) :
    (output 1 e).1 x p = (output 1 d).1 (mov R x) (mv R p) :=
  congrFun (h.pair.light_eq (launch_one h.left) (launch_one h.right) h.sq_eq hx) p

lemma residual_eq [GeometryAPI] (hx : x ∈ zone) :
    paintedResidual e x = pull (paintedResidual d (mov R x)) R.spin := by
  simp only [paintedResidual, stressOp, Pi.sub_apply, map_sub, stressSeed]
  rw [h.pair.paint_grav_eq hx,
    h.pair.paint_field_eq (launch_one h.left) (launch_one h.right) h.sq_eq hx, sub_pull]

end Compare

lemma read_congr (h : BaseShot n S) (hg : ∀ x ∉ zone, g x = S.g x) :
    ReadZone g zone := by
  rcases h.valid.readZone with h | ⟨α, he, hα, h⟩
  · exact Or.inl h
  refine Or.inr ⟨α, he, hα, fun x hx hx' => ?_⟩
  have hz : x ∉ zone := by
    rw [zone, he, mem_region, hx']
    exact fun h => lt_irrefl _ h.2
  rw [met, hg x hz]
  exact h x hx hx'

lemma src_line {d : Seed} (hd : (srcG 1 8).mem d) (he : (srcG 1 8).mem e) (t : ℝ) :
    (srcG 1 8).mem (d + t • e) :=
  srcG_valid.add_mem hd (srcG_valid.smul_mem t he)

section

variable [CoreAPI] (h : BaseShot n S) (hn : 8 ≤ n) (hh : PolySeed 8 m w H)
include h hn hh

lemma compare_line (i) :
    ∀ᶠ t : ℝ in 𝓝 0, Compare n R (S.seed + t • H i) (S.seed + t • rot R (H i)) := by
  have hs := src_lower h.src hn
  have hd := hh.src i
  have he := (rot_mode R hh.toModeSeed).src i
  have near {d : Seed} (hd : (srcG 1 8).mem d) :
      ∀ᶠ t : ℝ in 𝓝 0, Sound n (S.seed + t • d).1 :=
    (h.sound hn).eventually_add_smul (srcG_mem.mp hd).1
  filter_upwards [near hd, near he] with t hd' he'
  refine ⟨⟨hd', he', ?_, read_congr h ?_⟩, src_line hs hd t, src_line hs he t, ?_⟩
  · intro x hx
    change mat (S.g x + t • rotG R (H i).1 x) =
      pull (mat (S.g (mov R x) + t • (H i).1 (mov R x))) R.spin
    rw [rotG_apply, ← round_mov R (shot_round (α := cut 0.210) h Subset.rfl) hx,
      ← mulVec_smul, ← mulVec_add, mat_pullMat]; rfl
  · intro x hx
    have hy : mov R x ∉ lease := fun h => hx ((mov_mem R).mp (lease_subset h))
    change S.g x + t • rotG R (H i).1 x = _
    rw [rotG_apply, hh.support i _ hy, mulVec_zero, smul_zero, add_zero]
  · change S.launch + t • rotB R (H i).2 = rotB R (S.launch + t • (H i).2)
    rw [map_add, rotB_launch R h, map_smul]

lemma deltaU_rot (i) (hx : x ∈ zone) (p) :
    deltaU S (rot R (H i)) x p = deltaU S (H i) (mov R x) (mv R p) := by
  have h₁ := (h.law hn).deriv_fst ((rot_mode R hh.toModeSeed).src i) x p
  have h₂ := (h.law hn).deriv_fst (hh.src i) (mov R x) (mv R p)
  exact h₁.unique (h₂.congr_of_eventuallyEq
    ((compare_line R h hn hh i).mono fun _ ht => ht.light hx p))

lemma response_rot [GeometryAPI] (i) (hx : x ∈ zone) :
    painted S (stressLin S.seed (rot R (H i))) x =
      orbit (painted S (stressLin S.seed (H i))) x R := by
  let A : M →L[ℝ] M := clm (pull · R.spin) ⟨fun _ _ => add_pull .., fun _ _ => smul_pull ..⟩
  have h₁ := deriv_residual h hn ((rot_mode R hh.toModeSeed).src i) hx
  have h₂ := A.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (deriv_residual h hn (hh.src i) ((mov_mem R).mpr hx))
  exact h₁.unique (h₂.congr_of_eventuallyEq
    ((compare_line R h hn hh i).mono fun _ ht => ht.residual_eq hx))

lemma response_poly [GeometryAPI] (i) (x) (hx : x ∈ lease) :
    APoly m (orbit (painted S (stressLin S.seed (H i))) x) ∧
    ∀ p, APoly m (fun R : SO => deltaU S (H i) (R.spin *ᵥ x) (R.1 *ᵥ p)) := by
  have hm (R : SO) : (srcG 1 8).mem (rot R (H i)) := (rot_mode R hh.toModeSeed).src i
  constructor
  · have hp := (h.stress_linear hn).poly hm (rot_poly hh i)
    exact ((hp.apply x).map (paint S.g x).toLinearMap).congr fun R =>
      response_rot R h hn hh i (lease_subset hx)
  · intro p
    have hp := (h.deltaU_linear hn).poly hm (rot_poly hh i)
    exact ((hp.apply x).apply p).congr fun R => deltaU_rot R h hn hh i (lease_subset hx) p

end

/-! ## Direct launch source -/

lemma css_mem (hb : IsPhase 2 k B) (hc : IsCSS B) : (phaseGauge 2 k).mem B :=
  (show Wave 0 (fun _ => B) from wave_zero_iff.mpr (fun _ => hc)).phase_mem
    (by decide) (fun _ => hb) 0

lemma stress_poly (hg : Sound n g) {b : SO → Launch}
    (hb : ∀ R, (phaseGauge 2 8).mem (b R)) (hp : APoly m b) :
    APoly m (fun R => stressField g (b R)) := by
  have hl := hg.law₂ phaseGauge_valid.zero_mem
  have hd : GaugeLin (srcG 2 8) (dOutput 2 (g, 0)) := {
    valid := srcG_valid
    add := hl.add
    smul := hl.smul }
  have he (R) : (srcG 2 8).mem (0, b R) :=
    srcG_mem.mpr ⟨(cdGauge_valid _).zero_mem, hb R⟩
  have h := hd.poly he (IsPoly.pair (IsPoly.const _) hp)
  exact (h.map (LinearMap.snd ℝ _ _)).congr fun R => dStress_zero_metric g 0 (b R)

lemma source_direct [Conservation] [CoreAPI] (h : BaseShot n S) (hn : 100+k ≤ n)
    (hb : IsPhase 2 ((100+k : ℕ) : ℕ∞ω) B)
    (hc : IsCSS B) (hp : LaunchPoly m B) :
    Source k m 0 S (fun _ => stressField S.g B) := by
  have hg := h.sound (by omega)
  have hm := css_mem hb hc
  have hm₈ := phase_mem_lower hm (by omega : 8 ≤ _)
  have hl := hg.law₂ hm₈
  refine ⟨fun _ => ?_, wave_zero_iff.mpr (fun _ => ?_),
    fun _ x _ => congrFun (hg.divert_stressField (phase_mem_lower hm₈ (by decide))) x,
    fun _ x hx => ?_⟩
  · have hd : (srcG 2 (k+1)).mem (S.g, B) :=
      srcG_mem.mpr ⟨(srcG_mem.mp (src_lower h.src (by omega))).1, phase_mem_lower hm (by omega)⟩
    obtain ⟨_, hr⟩ := hl.reg (by omega) hd
    exact hr.2.1
  · intro a ha
    have he := hl.dilate_output ha
    rw [(h.valid.css_g.prod hc) a ha] at he
    exact congrArg Prod.snd he
  · have hr (R : SO) : (phaseGauge 2 8).mem (rotB R B) :=
      phase_mem_lower (css_mem (phase_rotB R hb) (rotB_css R hc)) (by omega)
    refine (((stress_poly hg hr (rotB_poly hp)).apply x).map (paint S.g x).toLinearMap).congr
      fun R => ?_
    have hpair : Pair n R S.g S.g :=
      ⟨hg, hg, fun _ hy => (pull_mov R h hy).symm, h.valid.readZone⟩
    exact hpair.paint_field_eq (phase_mem_lower hm (by omega))
      (phase_mem_lower (hr R) (by decide)) rfl (lease_subset hx)

variable [CoreAPI] [GeometryAPI] [Gravity.API] [Conservation] [BoundsAPI]

public theorem makeVaryAPI : VaryAPI where
  cons_pull h _ ht := cons_pull h ht
  stress_cons h hn _ he _ hx := stress_cons h hn he (lease_subset hx)
  physical h hn _ he _ hx :=
    stress_formula h (by omega) (src_lower he (by decide)) (lease_subset hx)
  localStress_cd hk _ _ h hb _ hx := localStress_cd hk h hb.self_of_nhds hx.1
  deltaU_zero h hn _ he _ _ hx :=
    deltaU_zero h (by omega) (src_lower he (by decide)) (lease_subset hx)
  response_poly h hn _ _ hh := response_poly h (by omega) (hh.of_le (by decide))
  paint_direct h hn _ hb := paint_direct h hn hb
  source_direct h hn _ hb := source_direct h hn hb

end Vary
end

/-! # Part II: density -/

section
namespace Density

open _root_.Set _root_.Filter _root_.Matrix EAlg WJ Cyl Render Retarded
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

local notation "T" => V 4
local notation "G" => Ten ℝ

variable {k : ℕ} {p w σ : ℝ} {x : T} {c : RaySpeed}

/-! ## Sources in a temporal mode -/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : Duo (T → E)}

/-- Euler-homogeneous source on a time half-space. -/
structure Hom (c : RaySpeed) (k : ℕ) (p w : ℝ) (f : Duo (T → E)) : Prop where
  forcing (i) : Forcing c k (f i)
  scale (t : ℝ) ⦃x⦄ : x ∈ past c → ∀ i,
    f i (Real.exp t • x) = Real.exp (p*t) • spin (w*t) (fun j => f j x) i

namespace Hom

theorem of_le (h : Hom c k p w f) {j : ℕ} (hj : j ≤ k) : Hom c j p w f :=
  ⟨fun i => (h.forcing i).of_le hj, h.scale⟩

theorem diff (h : Hom c k p w f) (hk : 1 ≤ k) (hx : x ∈ past c) (i) :
    DifferentiableAt ℝ (f i) x :=
  (((h.of_le hk).forcing i).cd hx).differentiableAt (by decide)

theorem cd (h : Hom c k p w f) (hx : x ∈ past c) :
    ContDiffAt ℝ k (fun y j => f j y) x :=
  contDiffAt_pi.mpr fun j => (h.forcing j).cd hx

theorem euler (h : Hom c k p w f) (hk : 1 ≤ k) (hx : x ∈ past c) (i) :
    fderiv ℝ (f i) x x = p • f i x + w • J (fun j => f j x) i := by
  have hv : Varies (fun t => Real.exp t • x) x x :=
    ⟨by simp, by simpa using (Real.hasDerivAt_exp 0).smul_const x⟩
  have hp : Varies (fun t => Real.exp (p*t)) 1 p :=
    ⟨by simp, by simpa using ((hasDerivAt_id' (0:ℝ)).const_mul p).exp⟩
  let v := fun j => f j x
  have hw : Varies (fun t => spin (w*t) v) v (w • J v) :=
    ⟨by rw [mul_zero, spin_zero], deriv_spin_zero w v⟩
  have hd := (hp.smul hw).apply i
  simp only [one_smul] at hd
  exact (hv.map (h.diff hk hx i)).unique (hd.congr (.of_forall fun t => (h.scale t hx i).symm))

theorem parts (h : Hom c (k+1) p w f) (j) : Hom c k (p-1) w (fun i => pd j (f i)) where
  forcing i := (h.forcing i).partials j
  scale t x hx i := by
    let L : Duo E →L[ℝ] E :=
      Real.exp (p*t) • (ContinuousLinearMap.proj i : Duo E →L[ℝ] E).comp (spinL (w*t))
    let s : T → T := Real.exp t • id
    have hs : DifferentiableAt ℝ s x := differentiableAt_id.const_smul _
    have he : f i ∘ s =ᶠ[𝓝 x] (fun y => L (fun j => f j y)) :=
      (isOpen_past.eventually_mem hx).mono fun _ hy => h.scale t hy i
    have hd := h.diff (by omega) hx
    have hh : DifferentiableAt ℝ (f i) (s x) :=
      h.diff (by omega) (past_smul (Real.exp_pos t) hx) i
    have he' := he.pd_eq (i := j)
    rw [pd_comp hh hs, pd_clm_comp L (differentiableAt_pi.mpr hd), pd_pi hd,
      show pd j s x = Real.exp t • pd j id x from pd_const_smul _,
      pd_id, map_smul] at he'
    apply smul_right_injective E (Real.exp_pos t).ne'
    dsimp only
    rw [smul_smul, ← Real.exp_add, show t + (p-1)*t = p*t by ring]
    exact he'

theorem divergence (h : Hom c (k+1) p w f) (L : Fin 4 → E →L[ℝ] F) :
    Hom c k (p-1) w (fun i x => ∑ j, L j (pd j (f i) x)) where
  forcing i := {
    cd := fun x hx => ContDiffAt.sum fun j _ =>
      (L j).contDiff.contDiffAt.fun_comp x (((h.parts j).forcing i).cd hx)
    outside := fun _ hx ho => Finset.sum_eq_zero fun j _ => by
      rw [((h.parts j).forcing i).outside hx ho, map_zero] }
  scale t x hx i := by
    have he (j) := (h.parts j).scale t hx i
    simp_rw [he, map_smul, ← Finset.smul_sum]
    have hm (j) : L j (spin (w*t) (fun i => pd j (f i) x) i) =
        spin (w*t) (fun i => L j (pd j (f i) x)) i :=
      map_spin (L j).toLinearMap ..
    simp only [hm]
    rw [← Finset.sum_apply, ← map_sum]
    simp only [Finset.sum_fn]

end Hom

/-! ### Euler inversion -/

/-- Algebraic inverse to `a + w J`. -/
def undo (a w : ℝ) : Duo E →L[ℝ] Duo E :=
  (a^2 + w^2)⁻¹ • (a • ContinuousLinearMap.id ℝ _ - w • JL)

theorem undo_apply (a w : ℝ) (v : Duo E) :
    undo a w v = (a^2 + w^2)⁻¹ • (a • v - w • J v) := rfl

theorem undo_id {a : ℝ} (ha : a ≠ 0) (v : Duo E) :
    a • undo a w v + w • J (undo a w v) = v := by
  rw [undo_apply, map_smul, map_sub, map_smul, map_smul, J_sq,
    smul_comm a, smul_comm w, ← smul_add,
    inv_smul_eq_iff₀ (by positivity : a^2 + w^2 ≠ 0)]
  module

theorem undo_spin (a w t : ℝ) (v : Duo E) :
    undo a w (spin t v) = spin t (undo a w v) := by
  have h : J (spin t v) = spin t (J v) := by
    simp only [spin_eq, map_add, map_smul]
  rw [undo_apply, h, undo_apply, map_smul, map_sub, map_smul, map_smul]

/-- Primitive under 5 plus Euler on one mode. We'll stay away from weight -5. -/
def anti (p w : ℝ) (f : Duo (T → E)) : Duo (T → E) :=
  fun i x => undo (5+p) w (fun j => f j x) i

theorem Hom.primitive (h : Hom c k p w f) : Hom c k p w (anti p w f) where
  forcing i := {
    cd := fun x hx => contDiffAt_pi.mp
      ((undo (5+p) w).contDiff.contDiffAt.fun_comp x (h.cd hx)) i
    outside := fun x hx ho => by
      rw [anti, show (fun j => f j x) = 0 from funext fun j => (h.forcing j).outside hx ho,
        map_zero]
      rfl }
  scale t x hx i := by
    have he : (fun j => f j (Real.exp t • x)) =
        Real.exp (p*t) • spin (w*t) (fun j => f j x) :=
      funext (h.scale t hx)
    rw [anti, he, map_smul, undo_spin]; rfl

theorem Hom.primitive_eq (h : Hom c k p w f) (hk : 1 ≤ k) (hp : 5+p ≠ 0)
    (hx : x ∈ past c) (i) :
    (5:ℝ) • anti p w f i x + fderiv ℝ (anti p w f i) x x = f i x := by
  rw [h.primitive.euler hk hx, ← add_assoc, ← add_smul]
  exact congrFun (undo_id (w := w) hp (fun j => f j x)) i

theorem anti_zero (hz : ∀ i, f i x = 0) (p w : ℝ) (i) :
    anti p w f i x = 0 := by
  rw [anti, show (fun j => f j x) = 0 from funext hz, map_zero]; rfl

/-! ### Wave inverse increases weight by two -/

theorem Hom.solve_spin [CompleteSpace E] (h : Hom c k (σ-2) w f) (t : ℝ)
    (hx : x ∈ past c) (i) :
    solve c (f i) (Real.exp t • x) =
      Real.exp (σ*t) • spin (w*t) (fun j => solve c (f j) x) i := by
  let L := Real.exp (σ*t) • (ContinuousLinearMap.proj i : Duo E →L[ℝ] E).comp (spinL (w*t))
  have he (y) (hy : y ∈ past c) :
      L (fun j => f j y) = Real.exp t ^ 2 • f i (Real.exp t • y) := by
    rw [h.scale t hy, smul_smul, sq, ← Real.exp_add, ← Real.exp_add,
      show t+t+(σ-2)*t = σ*t by ring]
    rfl
  rw [solve_scale (Real.exp_pos t) hx, ← solve_map L (fun _ => h.cd) he hx]
  refine congrArg L (funext fun j => ?_)
  exact solve_map (ContinuousLinearMap.proj j : Duo E →L[ℝ] E)
    (fun _ => h.cd) (fun _ _ => rfl) hx

end

/-! ## Projection to conserved densities -/

theorem outer2_exp (x : T) (t : ℝ) :
    outer2 (Real.exp t • x) = Real.exp (2*t) • outer2 x := by
  rw [outer2, outer2, map_smul outer, _root_.smul_apply, map_smul, two_mul, Real.exp_add,
    ← mul_smul (Real.exp t), smul_comm]

theorem patch_spin (u : Duo G) (v : Duo T) (r : Duo ℝ) (x : T) (t : ℝ) (i) :
    spin t (fun j => u j - outer x (v j) + r j • outer2 x) i =
      spin t u i - outer x (spin t v i) + spin t r i • outer2 x := by
  simp only [spin_sum, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    map_sum, map_smul, Finset.sum_smul, smul_smul, smul_eq_mul]

variable {u : Duo Tensor}

theorem Hom.patched {v : Duo (T → T)} {r : Duo (T → ℝ)}
    (hu : Hom c k (σ-2) w u) (hv : Hom c k (σ-3) w v) (hr : Hom c k (σ-4) w r) :
    Hom c k (σ-2) w (fun i => patch (u i) (v i) (r i)) where
  forcing i := {
    cd := fun _ hx =>
      (((hu.forcing i).cd hx).sub
        (outer.contDiff.contDiffAt.clm_apply ((hv.forcing i).cd hx))).add
        (((hr.forcing i).cd hx).smul contDiff_outer2.contDiffAt)
    outside := fun _ hx ho => by
      rw [patch, (hu.forcing i).outside hx ho, (hv.forcing i).outside hx ho,
        (hr.forcing i).outside hx ho, map_zero, zero_smul, add_zero, sub_self] }
  scale t x hx i := by
    simp only [patch]
    rw [hu.scale t hx, hv.scale t hx, hr.scale t hx, outer2_exp,
      patch_spin (fun i => u i x) (fun i => v i x) (fun i => r i x),
      map_smul outer, _root_.smul_apply, map_smul, smul_smul, ← Real.exp_add,
      smul_comm _ (Real.exp (2*t)),
      smul_eq_mul, mul_smul, ← mul_smul (Real.exp (2*t)), ← Real.exp_add]
    rw [show t + (σ-3)*t = (σ-2)*t by ring, show 2*t + (σ-4)*t = (σ-2)*t by ring,
      smul_add, smul_sub]

theorem project (hu : Hom c (k+2) (σ-2) w u) (hσ : 0 ≤ σ) (hk : 1 ≤ k) :
    ∃ f, Hom c k (σ-2) w f ∧
      (∀ i x, x ∈ past c → dv (f i) x = 0) ∧
      ∀ x, (∀ᶠ y in 𝓝 x, ∀ i, dv (u i) y = 0) → ∀ i, f i x = u i x := by
  let d i := dv (u i)
  let v := anti (σ-3) w d
  let e i := dv1 (v i)
  let r := anti (σ-4) w e
  have hd : Hom c (k+1) (σ-3) w d := by
    rw [show (σ-3) = σ-2 - 1 by ring]
    exact hu.divergence (fun j => matCL _ _ (q j))
  have hv : Hom c (k+1) (σ-3) w v := hd.primitive
  have he : Hom c k (σ-4) w e := by
    rw [show (σ-4) = σ-3 - 1 by ring]
    exact hv.divergence (fun j => ContinuousLinearMap.proj j)
  have hr : Hom c k (σ-4) w r := he.primitive
  refine ⟨_, (hu.of_le (by omega)).patched (hv.of_le (by omega)) hr, ?_, ?_⟩
  · intro i x hx
    have h₁ : (5:ℝ) • v i x + fderiv ℝ (v i) x x = dv (u i) x :=
      hd.primitive_eq (by omega) (by linarith only [hσ]) hx i
    have h₂ : 5 * r i x + fderiv ℝ (r i) x x = dv1 (v i) x :=
      he.primitive_eq hk (by linarith only [hσ]) hx i
    rw [dv_patch (hu.diff (by omega) hx i) (hv.diff (by omega) hx i) (hr.diff hk hx i),
      h₁, h₂, sub_self, sub_self, zero_smul, add_zero]
  · intro x hz i
    have hv₀ (j) : v j =ᶠ[𝓝 x] 0 := hz.mono fun _ hy => anti_zero (f := d) hy _ _ _
    have he₀ (j) : e j x = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [(hv₀ j).pd_eq, pd_zero]; rfl
    have hr₀ : r i x = 0 := anti_zero he₀ _ _ _
    rw [patch, (hv₀ i).eq_of_nhds, Pi.zero_apply, hr₀, map_zero, zero_smul, sub_zero, add_zero]

section Criterion

/-! ## A density criterion, with variants for PRS I.C

We give this argument in a form suitable also for a growing weight
and for two axes. `Sector` fixes regions, weight, operator and the
symmetries needed of the conservation law. In the PRS variant:

* The region of the conservation test is the full puncture (`top = 2`).
* `goal` can even be the full space (remembering zero data at zero).
* The homogeneous weight records the real part of a mode. We impose
  conservation on a target field **times** the weight. This lets us
  work with bounded twisted fields and a conjugated operator `L`.
* `core` can be a union of two axial patches. We give the calculation
  in a single patch below.

See `Ready` for the operator hypotheses.
-/

public structure Sector where
  /-- Latitude cutoff for the conservation test. -/
  top : ℝ
  g : Tensor
  symm : Vary.Round g top
  Ω : T → ℝ
  σ : ℝ
  increasing : 0 ≤ σ
  pos (x : T) : 0 < Ω x
  reg {x : V 4} : x ≠ 0 → ContDiffAt ℝ ∞ Ω x
  scale (t) {x : V 4} : x ≠ 0 → Ω (Real.exp t • x) = Real.exp (σ*t) * Ω x
  rotate (R : SO) (x : V 4) : Ω (R.spin *ᵥ x) = Ω x
  /-- Rotate-invariant core, to clear before angular approximation. -/
  core : Set T
  inv {x : V 4} : x ∈ core → ∀ R : SO, R.spin *ᵥ x ∈ core
  /-- The operator to hit. -/
  L : Seed → Tensor
  /-- Where to match a target. -/
  goal : Set T

variable {S : Sector}

/-- A mode source before removing core and high angular frequencies. -/
public structure Raw (k : ℕ) (w : ℝ) (S : Sector) (u : Duo Tensor) : Prop where
  cd : ∀ i, IsCd k (u i)
  wave : Wave w u
  cons : ∀ i x, x ∈ region S.top → divert S.g (S.Ω • u i) x = 0

theorem Sector.reg' (S : Sector) (hx : x ≠ 0) : ContDiffAt ℝ k S.Ω x :=
  (S.reg hx).of_le (WithTop.coe_le_coe.mpr le_top)

public theorem Sector.cd (S : Sector) {f : Tensor} (hf : IsCd k f) :
    IsCd k (S.Ω • f) where
  at_zero := by change S.Ω 0 • f 0 = _; rw [hf.at_zero, smul_zero]
  contDiffAt hx := (S.reg' hx).smul (hf.contDiffAt hx)

/-! ## Center solve in a patch -/

public structure Patch (c : RaySpeed) (a : ℝ) (D : Set T) (S : Sector) : Prop where
  op : IsOpen D
  sub : D ⊆ region S.top
  narrow : D ⊆ cone c 0.35
  time_ne : a ≠ 0
  metric {x : V 4} : x ∈ D → S.g =ᶠ[𝓝 x] fun _ => mink a c.val

namespace Patch
variable {D : Set T} {a : ℝ}

def trim (c : RaySpeed) (s : Tensor) (x : T) : G := hood c x • Vary.physical s x

theorem dv_trim (h : Patch c a D S) {s : Tensor} (hx : x ∈ D)
    (hs : ContDiffAt ℝ 1 s x) (hc : divert S.g s x = 0) :
    dv (trim c s) x = 0 := by
  have he : trim c s =ᶠ[𝓝 x] Vary.physical s := by
    filter_upwards [h.op.eventually_mem hx] with y hy
    rw [trim, hood_one (h.narrow hy), one_smul]
  have hz (g) : chr (g, 0) = 0 := by simpa using chr_smul g 0 0
  rw [Vary.divert_eq_zero_iff (h.sub hx).1 S.g hs,
    j1_flat (h.metric hx), ← j1_congr he, dvg, hz, zero_mulVec, zero_add] at hc
  exact hc

theorem spin_smul (a t : ℝ) (v : Duo G) (i) :
    spin t (fun j => a • v j) i = a • spin t v i :=
  congrFun (map_smul (spin t) a v) i

theorem trim_hom (c : RaySpeed) (hu : Raw k w S u) :
    Hom c k (S.σ-2) w (fun i => trim c (S.Ω • u i)) where
  forcing i := {
    cd := fun _ hx => (cd_hood (past_ne hx)).smul
      (Vary.physical_cd (past_ne hx) ((S.cd (hu.cd i)).contDiffAt (past_ne hx)))
    outside := fun _ _ ho => by rw [trim, hood_outer ho, zero_smul] }
  scale t x hx i := by
    have e (y : T) (j) : trim c (S.Ω • u j) y =
        (hood c y * (rad y ^ 2)⁻¹ * S.Ω y) • u j y := by
      rw [mul_smul, mul_smul]; rfl
    simp only [e]
    rw [hood_smul (Real.exp_pos _), rad_smul, abs_of_pos (Real.exp_pos _),
      S.scale _ (past_ne hx), hu.wave.eval, spin_smul _ _ (fun j => u j x),
      mul_pow, mul_inv, smul_smul, sub_mul, Real.exp_sub, two_mul, Real.exp_add]
    congr 1
    ring

theorem extend (h : Patch c a D S) (hu : Raw (k+2) w S u) (hk : 1 ≤ k) :
    ∃ f, Hom c k (S.σ-2) w f ∧
      (∀ i x, x ∈ past c → dv (f i) x = 0) ∧
      ∀ i x, x ∈ D → f i x = Vary.physical (S.Ω • u i) x := by
  obtain ⟨f, hf, hd, he⟩ := project (trim_hom c hu) S.increasing hk
  refine ⟨f, hf, hd, fun i x hx => ?_⟩
  rw [he, trim, hood_one (h.narrow hx), one_smul]
  filter_upwards [h.op.eventually_mem hx] with y hy
  exact fun j => h.dv_trim hy (((S.cd (hu.cd j)).contDiffAt (h.sub hy).1).of_le
    (by exact_mod_cast (by omega : 1 ≤ k+2))) (hu.cons j y (h.sub hy))

/-- Metric variation: use the harmonic-gauge solve near the axis, cut and normalize. -/
def build (c : RaySpeed) (a : ℝ) (S : Sector) (f : Tensor) (x : T) : G :=
  (hood c x * (S.Ω x)⁻¹) • unbar a c.val (solve c f x)

theorem build_cd {f : Tensor} (hf : Forcing c k f) :
    IsCd k (build c a S f) where
  at_zero := by
    have hz : (0 : T) ∉ cone c 0.36 :=
      fun h => past_ne (cone_past (by norm_num) h) rfl
    rw [build, hood_zero hz, zero_mul, zero_smul]
  contDiffAt {x} hx := by
    by_cases hp : x ∈ past c
    · exact ((cd_hood hx).mul ((S.reg' hx).inv (S.pos _).ne')).smul
        ((unbar _ _).contDiff.contDiffAt.fun_comp x (solve_cd hf hp))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_outerZone.eventually_mem (outer_of_not_past hx hp)] with y hy
      rw [build, hood_outer hy, zero_mul, zero_smul]

theorem build_wave {f : Duo Tensor} (hf : Hom c k (S.σ-2) w f) :
    Wave w (fun i => build c a S (f i)) := by
  rw [wave_field]
  intro t i x
  simp only [build]
  rw [hood_smul (Real.exp_pos _),
    spin_smul _ _ (fun j => unbar a c.val (solve c (f j) x))]
  by_cases hx : x ∈ past c
  · rw [hf.solve_spin _ hx, S.scale _ (past_ne hx), map_smul, _root_.mul_inv_rev,
      ← mul_assoc, mul_smul, inv_smul_smul₀ (Real.exp_pos _).ne']
    exact congrArg _ (map_spin (unbar _ _).toLinearMap ..)
  · have hz : x ∉ cone c 0.36 := fun h => hx (cone_past (by norm_num) h)
    rw [hood_zero hz, zero_mul, zero_smul, zero_mul, zero_smul]

/-- Modes of nonnegative growth can be matched in a flat center patch, as far
as the pure gravitational operator is concerned; the metric variation
is furthermore supported in a controlled region (for handling gas). -/
public theorem solve_grav (h : Patch c a D S)
    (hu : Raw (k+2) w S u) (hk : 2 ≤ k) :
    ∃ H, ModeSeed k w H ∧
      (∀ i, (H i).2 = 0) ∧
      (∀ i x, x ∉ cone c 0.36 → (H i).1 x = 0) ∧
      ∀ i x, x ∈ D → gravLin S.g (S.Ω • (H i).1) x = (S.Ω • u i) x := by
  obtain ⟨f, hf, hd, he⟩ := h.extend hu (by omega)
  let H : Duo Seed := fun i => (build c a S (f i), 0)
  have hh : ModeSeed k w H :=
    ⟨fun i => build_cd (hf.forcing i), fun _ => Gas.IsPhase.zero,
      wave_prod.mpr ⟨build_wave hf, Wave.zero⟩⟩
  refine ⟨H, hh, fun _ => rfl, fun i x hx => ?_, fun i x hx => ?_⟩
  · simp only [H, build, hood_zero hx, zero_mul, zero_smul]
  have hp := cone_past (by norm_num) (h.narrow hx)
  have hs := (hf.forcing i).of_le hk
  have hz : dv (solve c (f i)) =ᶠ[𝓝 x] 0 :=
    (isOpen_past.eventually_mem hp).mono fun _ hy =>
      solve_dv_zero (hs.of_le (by decide)) (hd i) hy
  have hm : S.Ω • (H i).1 =ᶠ[𝓝 x] (fun y => unbar a c.val (solve c (f i) y)) := by
    filter_upwards [h.op.eventually_mem hx] with y hy
    change S.Ω y • build c a S (f i) y = _
    rw [build, hood_one (h.narrow hy), one_mul, smul_inv_smul₀ (S.pos y).ne']
  rw [gravLin_flat h.time_ne c.pos.ne' (h.sub hx).1 (h.metric hx) hm (solve_cd hs hp) hz,
    solve_eqn hs hp, he i x hx, Vary.physical,
    smul_inv_smul₀ (pow_ne_zero _ (rad_pos_iff.mpr (h.sub hx).1).ne')]

end Patch

/-! ## Closure in cylinder gauges

The approximation target is the gauge closure of the range, allowing
free errors outside the true region. A fixed twist `z` is imposed both
on solutions and on small errors. Thus it suffices to approximate
sources locally in C^k: uniformity is automatic by twisted periodicity.
-/

variable {v : Duo Tensor} {z : Circle}

structure Reach (k : ℕ) (S : Sector) (z : Circle) (u : Duo Tensor) : Prop where
  cd : ∀ i, IsCd k (u i)
  twist : LoopTwist 1 z u
  approx : ∀ ε > 0, ∃ (H : Duo Seed) (r : Duo Tensor),
    LoopTwist 1 z H ∧ (∀ i, (Gas.srcG 1 k).mem (H i)) ∧
    LoopTwist 1 z r ∧ (∀ i, cdGauge k (r i) ε) ∧
    ∀ i x, x ∈ S.goal → S.L (H i) x = u i x + r i x

@[expose] public def Sector.paintField (S : Sector) (u : Tensor) (x : T) : M :=
  paint S.g x ((S.Ω • u) x)

/-- The two mode hypotheses at one fixed target order:

* For sources vanishing on the core whose paint has angular polynomials:
  exact solvability on goal.
* For general modes: find solutions matching on core and whose responses
  still satisfy the mode conditions needed for angular approximation.

Orders allow a loss for the second solve, including possibly using a
derivative-losing global solution operator to even form `S.L`.
-/
public structure Ready (k : ℕ) (S : Sector) : Prop where
  add : ∀ {d e}, (Gas.srcG 1 k).mem d → (Gas.srcG 1 k).mem e →
    S.L (d+e) = S.L d + S.L e
  mode : ∀ m w u, Raw (1000+k) w S u →
    (∀ i x, x ∈ region S.top → APoly m (orbit (S.paintField (u i)) x)) →
    (∀ i x, x ∈ S.core → u i x = 0) →
    ∃ H, ModeSeed k w H ∧ ∀ i x, x ∈ S.goal → S.L (H i) x = u i x
  center : ∀ w u, Raw (1010+k) w S u →
    ∃ H, ModeSeed k w H ∧ Raw (1000+k) w S (fun i => S.L (H i)) ∧
      ∀ i x, x ∈ S.core → S.L (H i) x = u i x

section
variable (h : Ready k S)
include h

theorem L_zero : S.L 0 = 0 := by
  simpa using (h.add Gas.srcG_valid.zero_mem Gas.srcG_valid.zero_mem).symm

theorem reach_add (hu : Reach k S z u) (hv : Reach k S z v) :
    Reach k S z (u+v) where
  cd i := (hu.cd i).add (hv.cd i)
  twist := hu.twist.add hv.twist
  approx ε hε := by
    obtain ⟨H, r, ht, hm, hr, hb, he⟩ := hu.approx _ (half_pos hε)
    obtain ⟨H', r', ht', hm', hr', hb', he'⟩ := hv.approx _ (half_pos hε)
    refine ⟨H+H', r+r', ht.add ht', fun i => Gas.srcG_valid.add_mem (hm i) (hm' i),
      hr.add hr', fun i => ?_, fun i x hx => ?_⟩
    · rw [← add_halves ε]
      exact (cdGauge_valid k).add (hb i) (hb' i)
    · simp only [Pi.add_apply]
      rw [h.add (hm i) (hm' i), Pi.add_apply, he i x hx, he' i x hx, add_add_add_comm]

theorem reach_zero (z : Circle) : Reach k S z 0 where
  cd _ := IsCd.zero
  twist := .zero
  approx ε hε := by
    refine ⟨0, 0, .zero, fun _ => Gas.srcG_valid.zero_mem, .zero,
      fun _ => (cdGauge_valid k).zero_of_nonneg hε.le, fun _ _ _ => ?_⟩
    simp only [Pi.zero_apply, L_zero h, add_zero]

theorem reach_sum {ι : Type} [Fintype ι] {a : ι → Duo Tensor}
    (ha : ∀ i, Reach k S z (a i)) : Reach k S z (∑ i, a i) :=
  Finset.sum_induction a (Reach k S z) (fun _ _ => reach_add h)
    (reach_zero h z) (fun i _ => ha i)

end

/-- Twist corresponding to frequency in log-radius. -/
def tag (w : ℝ) := Circle.exp (w * (↑(1 : ℕ) * Real.log 2))

theorem reach_exact (hu : Raw k w S u) {H : Duo Seed} (hh : ModeSeed k w H)
    (he : ∀ i x, x ∈ S.goal → S.L (H i) x = u i x) :
    Reach k S (tag w) u where
  cd := hu.cd
  twist := hu.wave.twist 1
  approx ε hε := by
    refine ⟨H, 0, hh.wave.twist 1, hh.src, .zero,
      fun _ => (cdGauge_valid k).zero_of_nonneg hε.le, fun i x hx => ?_⟩
    simp only [Pi.zero_apply, add_zero]
    exact he i x hx

theorem small_twist (d : ℕ → Duo Tensor) (ht : ∀ n, LoopTwist 1 z (d n))
    (hd : ∀ n i, IsCd k (d n i))
    (hl : ∀ i x, x ≠ 0 → TendsCAt k atTop (fun n => d n i) 0 x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, cdGauge k (d n i) ε := by
  have hb : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ band 0 (0 + shift (↑(1 : ℕ))),
      cnorm k (d n i) x ≤ ε/2 :=
    eventually_all.mpr fun i => (isCompact_band ..).eventually_all fun x hx =>
      (tendsto_cnorm hx.1 tendsto_snd ((hl i x hx.1).reindex tendsto_fst)).eventually_le_const
        (by rw [cnorm_zero_fun]; exact half_pos hε)
  filter_upwards [hb] with n hn i
  refine cdBall_of_band (a := 0) (Int.natCast_pos.mpr Nat.one_pos)
    (hd n i).at_zero hε.le fun j y hy =>
      ⟨((hd n i).recenter _).contDiffAt hy.1, ?_⟩
  rw [Twists.int_mul (ht n) j i]
  refine (cnorm_cscale_circle (hd n) hy.1 _ i).trans ?_
  rw [Fin.sum_univ_two, ← add_halves ε]
  exact add_le_add (hn 0 y hy) (hn 1 y hy)

theorem reach_limit {f : ℕ → Duo Tensor}
    (hc : ∀ i, IsCd k (u i)) (ht : LoopTwist 1 z u)
    (hf : ∀ n, Reach k S z (f n))
    (hl : ∀ i x, x ≠ 0 → TendsCAt k atTop (fun n => f n i) (u i) x) :
    Reach k S z u where
  cd := hc
  twist := ht
  approx ε hε := by
    have hd (n) := (hf n).twist.sub ht
    obtain ⟨n, hn⟩ := (small_twist (fun n => f n - u) hd
      (fun n i => ((hf n).cd i).sub (hc i)) (fun i x hx => by
        rw [← sub_self (u i)]
        exact (hl i x hx).sub ((hc i).contDiffAt hx).tendsCAt)
      (half_pos hε)).exists
    obtain ⟨H, r, hH, hm, hr, hb, he⟩ := (hf n).approx _ (half_pos hε)
    refine ⟨H, f n - u + r, hH, hm, (hd n).add hr, fun i => ?_, fun i x hx => ?_⟩
    · rw [← add_halves ε]
      exact (cdGauge_valid k).add (hn i) (hb i)
    · simp only [Pi.add_apply, Pi.sub_apply]
      rw [he i x hx, ← add_assoc, add_sub_cancel]

namespace Raw

public theorem of_le (hu : Raw k w S u) {j : ℕ} (hj : j ≤ k) : Raw j w S u :=
  ⟨fun i => (hu.cd i).of_le (Nat.cast_le.mpr hj), hu.wave, hu.cons⟩

theorem smul (hu : Raw k w S u) (a : ℝ) : Raw k w S (a • u) where
  cd i := (hu.cd i).const_smul _
  wave := hu.wave.smul _
  cons i x hx := by
    rw [Pi.smul_apply, smul_comm S.Ω, (divert_linear _).smul,
      Pi.smul_apply, hu.cons i x hx, smul_zero]

theorem sub (hu : Raw k w S u) (hv : Raw k w S v) (hk : 1 ≤ k) : Raw k w S (u-v) where
  cd i := (hu.cd i).sub (hv.cd i)
  wave := hu.wave.sub hv.wave
  cons i x hx := by
    rw [Pi.sub_apply, smul_sub, (divert_linear _).sub (S.cd ((hu.of_le hk).cd i))
      (S.cd ((hv.of_le hk).cd i)), Pi.sub_apply, hu.cons i x hx, hv.cons i x hx, sub_self]

end Raw

/-! ## Averages of conserved sources -/

open MeasureTheory

section

variable {P : Type} [TopologicalSpace P]

/-- Family of conserved sources with enough regularity to move spatial
derivatives through weighted averages. -/
structure Cloud (k : ℕ) (S : Sector) (f : P → Duo Tensor) : Prop where
  smooth : ∀ i, Fam k univ ({0}ᶜ) (fun a => f a i)
  zero : ∀ a i, f a i 0 = 0
  cons : ∀ a i x, x ∈ region S.top → divert S.g (S.Ω • f a i) x = 0

variable {f : P → Duo Tensor}

theorem divert_test (g : Tensor) (hx : x ≠ 0) :
    ∃ L : G × (T →L[ℝ] G) →L[ℝ] T, ∀ s : Tensor, divert g s x = L (s x, fderiv ℝ s x) := by
  let B : G × (T →L[ℝ] G) →L[ℝ] Jet1 G :=
    clm (fun z => (z.1, fun i => rad x • z.2 (Pi.single i 1)))
      ⟨fun _ _ => Prod.ext rfl (funext fun _ => smul_add ..),
       fun c z => Prod.ext rfl (funext fun i => smul_comm (rad x) c (z.2 (Pi.single i 1)))⟩
  refine ⟨(clm _ (Gravity.dJet_linear (dir x) (rj1 g x))).comp B, fun s => ?_⟩
  rw [divert, puncture_eq _ hx]; rfl

theorem Cloud.fam (hf : Cloud k S f) (K : Set P) (i) :
    Fam k K ({0}ᶜ) (fun a => f a i) :=
  fun _ hx _ _ => hf.smooth i _ hx _ trivial

theorem Cloud.cont (hf : Cloud k S f) (i x) : Continuous (fun a => f a i x) := by
  by_cases hx : x = 0
  · simp [hx, hf.zero, continuous_const]
  exact continuousOn_univ.mp ((hf.smooth i).cont hx)

variable [MeasurableSpace P]

def mean (μ : Measure P) (K : Set P) (b : P → ℝ) (f : P → Duo Tensor) : Duo Tensor :=
  fun i => avField μ K b (fun a => f a i)

variable [T2Space P] [OpensMeasurableSpace P] {μ : Measure P} [IsFiniteMeasureOnCompacts μ]
  {K : Set P} {b : P → ℝ} (hK : IsCompact K) (hb : ContinuousOn b K)

include hK hb

theorem Cloud.vector (hf : Cloud k S f) (x) :
    (fun i => mean μ K b f i x) = avg μ K b (fun a i => f a i x) := by
  have hc := continuous_pi (fun i => hf.cont i x)
  exact funext fun i => (avg_clm hK hb hc.continuousOn (ContinuousLinearMap.proj i)).symm

theorem Cloud.raw (hf : Cloud k S f) (hk : 1 ≤ k) (hw : Wave w (mean μ K b f)) :
    Raw k w S (mean μ K b f) where
  wave := hw
  cd i := {
    at_zero := by simp [mean, avField, avg, hf.zero]
    contDiffAt hx := (hf.fam K i).contDiffAt_av hK hb isClosed_singleton.isOpen_compl hx }
  cons i x hx := by
    obtain ⟨L, hL⟩ := divert_test S.g hx.1
    have hc : Fam k K ({0}ᶜ) (fun a => S.Ω • f a i) :=
      fun _ hy a ha => (S.reg' hy).tendsCAt.smul (hf.fam K i _ hy a ha)
    have he : S.Ω • mean μ K b f i = avField μ K b (fun a => S.Ω • f a i) := by
      funext y
      rw [Pi.smul_apply', mean, avField, avField, avg, avg, ← integral_smul]
      simp_rw [smul_comm (S.Ω y)]; rfl
    replace hc := hc.of_le (by exact_mod_cast hk : (1:ℕ∞ω) ≤ k)
    rw [hL, he, hc.jet_av hK hb isClosed_singleton.isOpen_compl hx.1 L]
    simp only [avg, ← hL, hf.cons _ i x hx, smul_zero, integral_zero]

end

/-! ## Cutting off high angular frequencies -/

section

open Vary
open scoped FrameHaar
open MeasureTheory.Measure (haar)

def rotated (u : Duo Tensor) (R : SO) : Duo Tensor :=
  fun i => turn R⁻¹ (u i)

/-- Smoothed source, concentrating to the input as m increases. -/
def angular (m : ℕ) (u : Duo Tensor) : Duo Tensor :=
  mean haar univ (rotPeak.kernel haar m) (rotated u)

def act (R : SO) : G →L[ℝ] G := matCL _ _ (weigh R.spin)

theorem cont_act : Continuous act := by
  refine (matCL _ _).continuous.comp (continuous_iff_continuousAt.mpr fun R => ?_)
  exact (weigh_cd (n := 1) contDiffAt_id (spin_det R)).continuousAt.comp (f := SO.spin)
    SO.continuous_spin.continuousAt

theorem rotated_eq (u : Duo Tensor) (R : SO) (i x) :
    rotated u R i x = act R⁻¹ (u i (mov R⁻¹ x)) := rfl

theorem turn_weight (S : Sector) (f : Tensor) (R : SO) :
    S.Ω • turn R f = turn R (S.Ω • f) := by
  funext x
  rw [Pi.smul_apply', turn, turn, Pi.smul_apply', mov_apply, S.rotate, mulVec_smul]

theorem cloud_rotated [GeometryAPI]
    (hu : Raw k w S u) (hk : 1 ≤ k) : Cloud k S (rotated u) where
  smooth i x hx R _ := by
    have hm : Continuous mov := (matCL _ _).continuous.comp SO.continuous_spin
    exact (tendsCAt_const ((cont_act.comp continuous_inv).tendsto R)).clm_apply
      (((tendsCAt_const ((hm.comp continuous_inv).tendsto R)).clm_apply tendsCAt_id).andThen
        ((hu.cd i).contDiffAt ((mov_ne _).mpr hx)).tendsCAt)
  zero R i := by rw [rotated_eq, map_zero, (hu.cd i).at_zero, map_zero]
  cons R i x hx := by
    rw [rotated, turn_weight]
    exact turn_cons R⁻¹ S.symm hx
      ((S.cd ((hu.of_le hk).cd i)).contDiffAt ((mov_ne _).mpr hx.1))
      (hu.cons i _ ((mov_mem _).mpr hx))

variable (hc : Cloud k S (rotated u))
include hc

theorem angular_wave (hu : Wave w u) (m : ℕ) :
    Wave w (angular m u) := by
  rw [wave_field]
  intro t
  have he (x) : (fun i => angular m u i x) = rotAvg m (fun R i => rotated u R i x) :=
    hc.vector isCompact_univ (rotPeak.kernel_cont _ _) x
  suffices ∀ x, (fun i => angular m u i (Real.exp t • x)) =
      spinL (w*t) (fun i => angular m u i x) from fun i x => congrFun (this x) i
  intro x
  rw [he, he, rotAvg, rotAvg, avg_clm isCompact_univ (rotPeak.kernel_cont _ _)
    (continuous_pi (fun i => hc.cont i x)).continuousOn]
  refine congrArg _ (funext fun R => funext fun i => ?_)
  rw [rotated_eq, map_smul, hu.eval]
  exact map_spin (act R⁻¹).toLinearMap ..

theorem turn_poly (m : ℕ) (i x) :
    APoly (m*2) (fun R => turn R (angular m u i) x) := by
  have hc' : Continuous (fun R => turn R (u i) x) :=
    ((hc.cont i x).comp continuous_inv).congr (fun R => by rw [Function.comp_apply,
      rotated, inv_inv])
  refine (rotAvg_poly m hc').congr fun R => ?_
  change rotAvg m (fun g => turn (g⁻¹ * R) (u i) x) =
    act R (rotAvg m (fun g => rotated u g i (mov R x)))
  rw [rotAvg, rotAvg, avg_clm isCompact_univ (rotPeak.kernel_cont _ _)
    (hc.cont i _).continuousOn]
  exact congrArg _ (funext fun g => congrFun (turn_mul g⁻¹ R (u i)) x)

theorem angular_poly (m : ℕ) (i x) (hx : x ∈ region S.top) :
    APoly (m*2) (orbit (S.paintField (angular m u i)) x) := by
  let L := S.Ω x • (paint S.g x).toLinearMap
  refine ((turn_poly hc m i x).map L).congr fun R => ?_
  change S.Ω x • paint S.g x (turn R (angular m u i) x) = _
  rw [← map_smul, ← Pi.smul_apply', turn_weight]
  exact paint_turn R S.symm hx _

theorem angular_limit (i) (hx : x ≠ 0) :
    TendsCAt k atTop (fun m => angular m u i) (u i) x := by
  have he : rotated u 1 i = u i := by rw [rotated, inv_one, turn_one]
  rw [← he]
  exact (hc.smooth i).tends_rotAvg isClosed_singleton.isOpen_compl hx

omit hc in
theorem angular_zero (hz : ∀ i x, x ∈ S.core → u i x = 0)
    (m : ℕ) (i x) (hx : x ∈ S.core) : angular m u i x = 0 := by
  have he (R : SO) : rotated u R i x = 0 := by
    rw [rotated_eq, mov_apply, hz _ _ (S.inv hx _), map_zero]
  simp [angular, mean, avField, avg, he]

end

open scoped FrameHaar in
theorem reach_off_center [GeometryAPI] (h : Ready k S)
    (hu : Raw (1000+k) w S u) (hz : ∀ i x, x ∈ S.core → u i x = 0) :
    Reach k S (tag w) u := by
  have hk : k ≤ 1000+k := by omega
  have hc := cloud_rotated hu (by omega)
  refine reach_limit (hu.of_le hk).cd (hu.wave.twist 1) (f := fun m => angular m u) ?_
    (fun i _ hx => (angular_limit hc i hx).of_le (Nat.cast_le.mpr hk))
  intro m
  have hs := hc.raw isCompact_univ (rotPeak.kernel_cont _ _) (by omega)
    (angular_wave hc hu.wave m)
  obtain ⟨H, hh, he⟩ := h.mode _ _ _ hs (angular_poly hc m) (angular_zero hz m)
  exact reach_exact (hs.of_le hk) hh he

theorem reach_mode [GeometryAPI]
    (h : Ready k S) (hu : Raw (1010+k) w S u) : Reach k S (tag w) u := by
  obtain ⟨H, hh, hv, hm⟩ := h.center _ _ hu
  let v i := S.L (H i)
  have hr := reach_off_center h ((hu.of_le (by omega)).sub hv (by omega)) (by
    intro i x hx
    exact sub_eq_zero.mpr (hm i x hx).symm)
  rw [← sub_add_cancel u v]
  exact reach_add h hr (reach_exact (hv.of_le (by omega)) hh (fun _ _ _ => rfl))

/-! ## Temporal modes -/

local notation "π" => Real.pi

/-- Time step per radian. -/
def step : ℝ := Real.log 2 / (2*π)

theorem step_pos : 0 < step := div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem step_period : step * (2*π) = Real.log 2 := div_mul_cancel₀ _ (by positivity)

/-- Twist corresponding to frequency in angular time (step as time unit). -/
def phase (w : ℝ) := Circle.exp (w * (2*π))

theorem phase_surj (z : Circle) : ∃ w, phase w = z := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z
  exact ⟨a / (2*π), congrArg Circle.exp (div_mul_cancel₀ a (by positivity))⟩

theorem tag_freq (w : ℝ) (m : ℤ) :
    tag ((w+m)/step) = phase w := by
  rw [tag, phase, Nat.cast_one, one_mul, ← step_period, ← mul_assoc,
    div_mul_cancel₀ _ step_pos.ne', add_mul, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- Shift by `step * t` and compensate the rotation by `w * t`. -/
def track (w : ℝ) (u : Duo Tensor) (t : ℝ) : Duo Tensor :=
  fun i x => spin (-w*t) (fun j => u j (Real.exp (step*t) • x)) i

def trackAt (w : ℝ) (u : Duo Tensor) (x : T) (t : ℝ) : Duo G :=
  fun i => track w u t i x

theorem track_zero (w : ℝ) (u : Duo Tensor) : track w u 0 = u := by
  funext i x
  simp [track, spin_zero]

theorem cloud_track (hk : 1 ≤ k) (hc : ∀ i, IsCd k (u i))
    (hd : ∀ i, divert S.g (S.Ω • u i) = 0) (w : ℝ) : Cloud k S (track w u) where
  smooth i x hx t _ := by
    have hs := ((continuous_const (y := step)).mul continuous_id).rexp.tendsto t
    have hu : ContDiffAt ℝ k (fun y j => u j y) (Real.exp (step*t) • x) :=
      contDiffAt_pi.mpr fun j => (hc j).contDiffAt (smul_ne_zero (Real.exp_pos _).ne' hx)
    have hl : Continuous (fun s => spinL (E := G) (-w*s)) :=
      (cd_spinL (E := G) (k := 1)).continuous.comp (continuous_const.mul continuous_id)
    exact ((tendsCAt_const (hl.tendsto t)).clm_apply
      (((tendsCAt_const hs).smul tendsCAt_id).andThen hu.tendsCAt)).apply i
  zero t i := by
    rw [track, smul_zero, show (fun j => u j 0) = 0 from funext fun j => (hc j).at_zero,
      map_zero]; rfl
  cons t i x _ := by
    let v j := S.Ω • u j
    have he : S.Ω • track w u t i =
        (Real.exp (S.σ * (step*t)))⁻¹ • dilate (Real.exp (step*t)) (spin (-w*t) v i) := by
      funext y
      rw [Pi.smul_apply', track, Pi.smul_apply, dilate_apply, spin_eval]
      simp only [v, Pi.smul_apply']
      rw [Patch.spin_smul]
      by_cases hy : y = 0
      · rw [hy, smul_zero, show (fun j => u j 0) = 0 from funext fun j => (hc j).at_zero]
        simp
      · rw [S.scale _ hy, mul_smul, inv_smul_smul₀ (Real.exp_pos _).ne']
    have hs : ∀ j, IsCd 1 (v j) :=
      fun j => S.cd ((hc j).of_le (by exact_mod_cast hk) : IsCd (1 : ℕ) (u j))
    have hv : divert S.g (spin (-w*t) v i) = 0 := by
      rw [spin, (divert_linear _).map_cscale hs,
        show (fun j => divert S.g (v j)) = 0 from funext hd, map_zero]; rfl
    rw [he, (divert_linear _).smul, ← S.symm.css _ (Real.exp_pos (step*t)),
      divert_dilate (Real.exp_pos _), hv, map_zero, smul_zero]
    rfl

theorem trackAt_eq (w : ℝ) (u : Duo Tensor) (x : T) (t : ℝ) :
    trackAt w u x t = spin (-w*t) (fun j => u j (Real.exp (step*t) • x)) := rfl

theorem track_shift (w : ℝ) (u : Duo Tensor) (x : T) (s t : ℝ) :
    trackAt w u (Real.exp (step*s) • x) t =
      spin (w*s) (trackAt w u x (t+s)) := by
  simp only [trackAt_eq, ← spin_add, mul_add, Real.exp_add, mul_smul]
  rw [show w*s + (-w*t + -w*s) = -w*t by ring]

theorem track_periodic (ht : LoopTwist 1 (phase w) u) (x : T) :
    Function.Periodic (trackAt w u x) (2*π) := by
  have he (y) : (fun j => u j ((2:ℝ) • y)) = spin (w*(2*π)) (fun j => u j y) := by
    funext j
    simpa [dy, spin, phase] using twists_iff.mp ht j y
  intro t
  simp only [trackAt_eq, mul_add, step_period, Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<2)]
  rw [mul_comm (Real.exp _) 2]
  simp only [mul_smul, he, ← spin_add]
  rw [neg_mul w (2*π), neg_add_cancel_right]

local notation "interval" => Set.Icc (-π) π

/-- Projection (up to normalization) onto the mode indexed by m within this twist. -/
def component (w : ℝ) (u : Duo Tensor) (m : ℤ) : Duo Tensor :=
  mean volume interval (fun _ => 1) (track (w+m) u)

variable (hc : ∀ a : ℝ, Cloud k S (track a u))
include hc

theorem track_cont (w : ℝ) (x : T) : Continuous (trackAt w u x) :=
  continuous_pi fun i => (hc w).cont i x

theorem component_eq (w : ℝ) (m : ℤ) (x : T) :
    (fun i => component w u m i x) = (spinPhase G).mode m (trackAt w u x) := by
  rw [component, (hc _).vector isCompact_Icc continuousOn_const]
  have he (t : ℝ) : trackAt (w+m) u x t = spin (-m*t) (trackAt w u x t) := by
    rw [trackAt_eq, trackAt_eq, ← spin_add, show -(w+(m:ℝ))*t = -m*t + -w*t by ring]
  change avg volume interval _ (trackAt (w+m) u x) = _
  simp only [avg, one_smul, he]
  rfl

theorem component_raw (hk : 1 ≤ k) (ht : LoopTwist 1 (phase w) u) (m : ℤ) :
    Raw k ((w+m)/step) S (component w u m) := by
  refine (hc _).raw isCompact_Icc continuousOn_const hk ?_
  change Wave _ (component w u m)
  rw [wave_field]
  intro t i x
  obtain ⟨s, rfl⟩ : ∃ s, step*s = t := ⟨t/step, mul_div_cancel₀ t step_pos.ne'⟩
  have he := (spinPhase G).mode_shift m s w (track_cont hc _ x) (track_periodic ht x)
    (track_shift _ _ x s)
  rw [← component_eq hc, ← component_eq hc] at he
  rw [← mul_assoc, div_mul_cancel₀ _ step_pos.ne']
  exact congrFun he i

/-- Temporal cutoff at fixed twist. -/
def sweep (w : ℝ) (u : Duo Tensor) (n : ℕ) : Duo Tensor :=
  mean volume interval (timePeak.kernel volume n) (track w u)

theorem sweep_sum (w : ℝ) (n : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℤ) (c : ℝ),
      sweep w u n = ∑ i, c • component w u (m i) := by
  obtain ⟨ι, fin, m, c, he⟩ := (spinPhase G).avg_sum_mode n
  refine ⟨ι, fin, m, c, ?_⟩
  funext j x
  have h : (fun i => sweep w u n i x) =
      c • ∑ i, (spinPhase G).mode (m i) (trackAt w u x) :=
    ((hc w).vector isCompact_Icc (timePeak.kernel_cont _ _) x).trans
      (he _ (track_cont hc _ x))
  simp_rw [← component_eq hc, Finset.smul_sum] at h
  simpa only [Finset.sum_apply, Pi.smul_apply] using congrFun h j

theorem sweep_limit (w : ℝ) (i) (hx : x ≠ 0) :
    TendsCAt k atTop (fun n => sweep w u n i) (u i) x := by
  have h := timePeak.tendsto_av (μ := volume)
    ((hc w).fam interval i) isClosed_singleton.isOpen_compl hx
  rw [track_zero] at h
  exact h

omit hc

/-! ## Assembly -/

variable [GeometryAPI]

theorem reach_all (h : Ready k S) (ht : LoopTwist 1 z u)
    (hu : ∀ i, IsCd (↑(1010+k : ℕ)) (u i)) (hd : ∀ i, divert S.g (S.Ω • u i) = 0) :
    Reach k S z u := by
  obtain ⟨w, rfl⟩ := phase_surj z
  have hc := cloud_track (by omega) hu hd
  have hk : (k : ℕ∞ω) ≤ (1010+k : ℕ) := Nat.cast_le.mpr (by omega)
  refine reach_limit (fun i => (hu i).of_le hk) ht ?_
    (fun i _ hx => (sweep_limit hc w i hx).of_le hk)
  intro j
  obtain ⟨ι, fin, m, c, he⟩ := sweep_sum hc w j
  rw [he]
  refine reach_sum h fun i => ?_
  rw [← tag_freq w (m i)]
  exact reach_mode h ((component_raw hc (by omega) ht (m i)).smul c)

/-- Density in the cylinder gauge (including error twist), at the levels of
`Render.PhysicalDense`. The `α` here has no significance: it just selects
the gas mode gauge on seeds. -/
public theorem Ready.approx (h : Ready (900+baseLevel) S) (α : ℝ)
    (ht : LoopTwist 1 z u) (hu : ∀ i, IsCd (1000000 + baseLevel : ℕ) (u i))
    (hd : ∀ i, divert S.g (S.Ω • u i) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (H : Duo Seed) (r : Duo Tensor),
      LoopTwist 1 z H ∧ (∀ i, (seedC (gasMode α) (900+baseLevel)).mem (H i)) ∧
      LoopTwist 1 z r ∧ (∀ i, cdGauge (800+baseLevel) (r i) ε) ∧
      ∀ i x, x ∈ S.goal → S.L (H i) x = u i x + r i x := by
  have hr := reach_all h ht (fun i => (hu i).of_le (Nat.cast_le.mpr (by omega))) hd
  obtain ⟨H, r, hH, hm, ht', hb, he⟩ := hr.approx ε hε
  refine ⟨H, r, hH, fun i => ?_, ht', fun i => CdBall.lower (hb i) (by omega), he⟩
  obtain ⟨h₁, h₂⟩ := Gas.srcG_mem.mp (hm i)
  exact mem_seedC.mpr ⟨h₁, mem_launchC.mpr ⟨(by intro hf; cases hf), h₂⟩⟩

end Criterion

/-! ## Application to the double in SB -/

variable {n : ℕ} {S : Stage}

/-- Image of chamber i through radius .04 (open). -/
def center : Set (V 4) :=
  {x | x ∈ domI ∧ rad (sp (toI x)) < 0.04}

theorem isOpen_center : IsOpen center := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hc : ContinuousAt (fun y => rad (sp (toI y))) x :=
    (continuous_rad.comp (spCLM 3).continuous).continuousAt.comp (contDiffAt_toI hx.1).continuousAt
  exact (isOpen_domI.eventually_mem hx.1).and (hc.eventually (gt_mem_nhds hx.2))

theorem ofI_center {u : V 4} (hu : rad (sp u) < 0.04) : ofI u ∈ center :=
  ⟨ofI_mem _, by rwa [toI_ofI]⟩

theorem ofI_core {u : T} (hu : rad (sp u) < 0.04) :
    ofI u = Real.exp (-u 0) • tx (-1) (sp u) := by
  apply ofI_left
  unfold World.radiusAt World.rim
  linarith only [hu, Real.add_one_le_exp (-1 / 2 / 100)]

theorem mov_center (hx : x ∈ center) (R : SO) : Vary.mov R x ∈ center := by
  let u := toI x
  let v := tx (u 0) (R.1 *ᵥ sp u)
  have hv : rad (sp v) < 0.04 := by rw [sp_tx, R.rad_mulVec]; exact hx.2
  have he : Vary.mov R x = ofI v := by
    rw [← ofI_toI hx.1, ofI_core hx.2, ofI_core hv, map_smul, Vary.mov_apply,
      R.spin_mulVec_tx, sp_tx]; rfl
  rw [he]
  exact ofI_center hv

theorem center_ne (hx : x ∈ center) : x ≠ 0 := domI_subset_X hx.1

theorem center_lat (hx : x ∈ center) : lat x < -0.9 := by
  rw [← ofI_toI hx.1, ofI_core hx.2, lat_smul (Real.exp_pos _), lat,
    rad_tx, tx_zero, div_lt_iff₀ (by positivity)]
  have h : Real.sqrt ((-1)^2 + rad (sp (toI x)) ^ 2) < 1.1 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num)]
    linarith only [pow_le_pow_left₀ (rad_nonneg _) hx.2.le 2]
  linarith only [h]

theorem center_lease (hx : x ∈ center) : x ∈ lease :=
  ⟨center_ne hx, ((center_lat hx).trans (by norm_num)).trans (cut_pos _)⟩

theorem speed (h : BaseShot n S) : 2 < S.Y := by
  linarith only [h.valid.length_large, h.valid.c_large]

theorem axis_mink (S : Stage) : S.axisI = mat (mink S.CI S.Y) := by
  rw [Stage.axisI, mat_mink]
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [spaceBlock, diagonal_apply, Ne.symm (Fin.succ_ne_zero _), one_apply, div_eq_mul_inv]

theorem metric_center (h : BaseShot n S) (hx : x ∈ center) :
    S.g =ᶠ[𝓝 x] (fun _ => mink S.CI S.Y) := by
  filter_upwards [isOpen_center.eventually_mem hx] with y hy
  apply mat_injective
  rw [← ofI_toI hy.1, ← axis_mink]
  exact h.valid.axisI_eq hy.2.le

theorem root_center (h : BaseShot n S) (hx : x ∈ center) : S.root x = 0 := by
  have hr : 0.04 ≤ S.radius (-4) := by
    rw [h.valid.le_radius (by norm_num), h.valid.height_core ⟨by norm_num, le_rfl⟩]
    rw [sub_le_comm, le_div_iff₀ (by norm_num)]
    linarith only [speed h]
  rw [← ofI_toI hx.1]
  exact h.valid.root_core (hx.2.le.trans hr)

open Render.Gas in
theorem stress_center [VaryAPI] (h : BaseShot n S) (hn : 100 ≤ n)
    {e : Seed} (he : (srcG 1 100).mem e) (hx : x ∈ center) :
    stressLin S.seed e x = gravLin S.g e.1 x := by
  have hr := root_center h hx
  have hu : light S.g (S.launch ^ 2) x = 0 := by
    rw [h.matched x (Vary.lease_subset (center_lease hx)), hr, sq, zero_mul]
  have hd (p) : deltaU S e x p = 0 :=
    VaryAPI.deltaU_zero h hn he x p (center_lease hx) (by rw [hr]; rfl)
  have hz : dStressSeed S.seed e x = 0 := by
    change dStressOf _ (light S.g (S.launch ^ 2)) e.1 (deltaU S e) x = _
    rw [dStressOf_apply _ _ _ _ (center_ne hx)]
    simp [hu, hd]
  rw [stressLin, Pi.sub_apply, hz, sub_zero]; rfl

def sector (h : BaseShot n S) : Sector where
  top := cut 0.209
  g := S.g
  symm := Vary.shot_round h Vary.lease_subset
  Ω := 1
  σ := 0
  increasing := le_rfl
  pos _ := one_pos
  reg _ := contDiffAt_const
  scale _ _ := by simp
  rotate _ _ := rfl
  core := center
  inv := mov_center
  L := stressLin S.seed
  goal := region (cut 0.206)

theorem uniform (h : BaseShot n S) (f : Tensor) :
    (sector h).Ω • f = f := one_smul (T → ℝ) f

theorem sector_patch (h : BaseShot n S) :
    Patch ⟨S.Y, h.valid.Y_pos, 1, .inl rfl⟩ S.CI center (sector h) where
  op := isOpen_center
  sub _ := center_lease
  narrow x hx := by
    change rad (sp x) < 0.35 * (S.Y * (-1 * x 0))
    rw [← ofI_toI hx.1, ofI_core hx.2, sp_smul, sp_tx, rad_smul,
      abs_of_pos (Real.exp_pos _), Pi.smul_apply, tx_zero, smul_eq_mul, mul_neg_one,
      neg_one_mul, neg_neg, ← mul_assoc, mul_comm (0.35 * S.Y)]
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    exact hx.2.trans (by linarith only [speed h])
  time_ne := h.valid.CI_pos.ne'
  metric := metric_center h

theorem sector_ready [VaryAPI] [Gas.CoreAPI] (h : BaseShot n S)
    (hk : 100 ≤ k) (hn : 1010+k ≤ n)
    (hm : ∀ m w u, Source (1000+k) m w S u →
      (∃ r > (0 : ℝ), ∀ i x, rad (sp x) < r → u i (ofI x) = 0) →
      ∃ H, ModeSeed k w H ∧ ∀ i, Cap (cut 0.206) (stressLin S.seed (H i) - u i)) :
    Ready k (sector h) where
  add hd he :=
    (h.stress_linear (by omega)).add (src_lower hd (by omega)) (src_lower he (by omega))
  mode m w u hu hp hz := by
    have hs : Source (1000+k) m w S u := {
      cd := hu.cd
      wave := hu.wave
      cons := by simpa only [uniform] using! hu.cons
      poly := by unfold Sector.paintField at hp; simpa only [uniform] using! hp }
    obtain ⟨H, hh, he⟩ := hm m w u hs
      ⟨0.04, by norm_num, fun _ _ hx => hz _ _ (ofI_center hx)⟩
    exact ⟨H, hh, fun i x hx => sub_eq_zero.mp (he i x hx)⟩
  center w u hu := by
    obtain ⟨H, hh, -, -, he⟩ := (sector_patch h).solve_grav (k := 8+(1000+k))
      (hu.of_le (by omega)) (by omega)
    simp only [uniform] at he
    have high : 100 ≤ n := by omega
    have bound (i) := src_lower (hh.src i) (j := 100) (by omega)
    refine ⟨H, hh.of_le (by omega), ?_, fun i x hx =>
      (stress_center h high (bound i) hx).trans (he i x hx)⟩
    exact {
      cd := fun i => h.stress_cd (by omega) (hh.src i)
      wave := hh.stress_wave (by omega) h (by omega)
      cons := fun i x hx => by
        rw [uniform]
        exact VaryAPI.stress_cons h high (bound i) x hx }

theorem physical_dense [GeometryAPI] (h : BaseShot n S) (hs : Ready (900+baseLevel) (sector h)) :
    PhysicalDense (gasMode (cut 0.206)) 1 S.seed := by
  intro z u ht hu hd ε hε
  obtain ⟨H, r, hH, hm, ht', hb, he⟩ := hs.approx (cut 0.206) ht hu
    (fun i => by rw [uniform]; exact hd i) hε
  refine ⟨H, r, hH, hm, ht', hb, fun i x hx => ?_⟩
  have he' : stressLin S.seed (H i) x = u i x + r i x := he i x hx
  rw [Pi.sub_apply, Pi.sub_apply, he', add_sub_cancel_left, sub_self]

variable [GeometryAPI] [VaryAPI] [Gas.CoreAPI]

public theorem makeDensityAPI [ModeAPI] : DensityAPI where
  density := by
    filter_upwards [ModeAPI.mode (900+baseLevel), eventually_ge_atTop (1010+(900+baseLevel))]
      with n hm hn
    obtain ⟨ε, hε, hm⟩ := hm
    exact ⟨ε, hε, fun S hs h => physical_dense h (sector_ready h (by omega) hn (hm S hs h))⟩

end Density
end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Linear.Density.makeDensityAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Sphere.Linear.Vary.makeVaryAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Linear
