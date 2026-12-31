module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Chamber.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Local chamber kinematics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Chamber
open SmoothBranching
open scoped SmoothBranching.RealArith

open Filter Set SmoothBranching.World SmoothBranching.Graph
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open SmoothBranching.ADS.Star (Core)

/-!
## Basic E geometry and radial depth
-/

section

/-- Direction at a spacetime point. -/
def dirAt (p : V 4) : V 3 := angle (sp p)

/-- Radial depth `q`, positive on `pre`. -/
def depth (c : Core) (p : V 4) : ℝ := -c.h.gap p

/-- A point on the horizon, by label. -/
def track (c : Core) (z : V 3) (t : ℝ) : V 4 := c.h.cyl (t, z)

/-- Price primitive along the horizon, by label. -/
def tab (c : Core) (z : V 3) (t : ℝ) : ℝ := price c 0 t z

/-- Radial vector: move against it to increase depth. -/
def ray (p : V 4) : V 4 := tx 0 (dirAt p)

variable {ρ : ℝ} {c : Core} {p : V 4} {z : V 3} {t : ℝ}

lemma rad_sp_pos (hp : p ∈ eCoords) : 0 < rad (sp p) :=
  rim_pos.trans_le hp.2.1

lemma sp_ne (hp : p ∈ eCoords) : sp p ≠ 0 :=
  rad_pos_iff.mp (rad_sp_pos hp)

lemma rad_dirAt (p : V 4) : rad (dirAt p) = 1 := rad_angle _

lemma norm_ray (p : V 4) : ‖ray p‖ ≤ 1 := by
  rw [ray, norm_tx, norm_zero]
  exact max_le zero_le_one ((norm_le_rad _).trans_eq (rad_dirAt _))

lemma rad_le_two {n : ℕ} (hn : n ≤ 4) (x : V n) : rad x ≤ 2 * ‖x‖ := by
  have h : (n : ℝ) ≤ 4 := by exact_mod_cast hn
  have r : √(n : ℝ) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by rarith, by rarith [h]⟩
  exact (rad_le _).trans (mul_le_mul_of_nonneg_right r (norm_nonneg _))

private lemma angle_bound {x : V 3} (hx : rim ≤ rad x) (y : V 3) :
    ‖angle y - angle x‖ ≤ 24 * ‖y - x‖ := by
  have he : rad x • (angle y - angle x) =
      (rad x - rad y) • angle y + (y - x) := by
    rw [smul_sub, sub_smul, rad_smul_angle, rad_smul_angle, ← add_sub_assoc, sub_add_cancel]
  have hu := norm_add_le ((rad x - rad y) • angle y) (y - x)
  rw [← he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (rad_nonneg _), abs_sub_comm (rad x)] at hu
  have hr := (abs_rad_sub_rad_le y x).trans (rad_le_two (by decide) _)
  have hy := (norm_le_rad _).trans_eq (rad_angle y)
  unfold rim at hx
  rarith [hu, hr, abs_nonneg (rad y - rad x) * hy, hx * norm_nonneg (angle y - angle x)]

lemma dist_dirAt (hp : p ∈ eCoords) (y : V 4) :
    dist (dirAt y) (dirAt p) ≤ 24 * dist y p := by
  rw [dirAt, dirAt, dist_eq_norm, dist_eq_norm]
  refine (angle_bound hp.2.1 _).trans ?_
  rw [← sp_sub]
  rarith [norm_sp_le (y - p)]

lemma diff_ray (hp : p ∈ eCoords) : DifferentiableAt ℝ ray p := by
  have ha : DifferentiableAt ℝ dirAt p :=
    ((contDiffAt_angle (sp_ne hp)).differentiableAt one_ne_zero).comp p
      differentiable_sp.differentiableAt
  exact (txCLE 3).differentiableAt.comp p ((differentiableAt_const _).prodMk ha)

lemma fderiv_ray (hp : p ∈ eCoords) : ‖fderiv ℝ ray p‖ ≤ 24 := by
  refine norm_fderiv_le_of_lip' _ (by rarith) (.of_forall fun x => ?_)
  rw [← dist_eq_norm, ray, ray, dist_tx, dist_self, max_eq_right dist_nonneg, ← dist_eq_norm]
  exact dist_dirAt hp x

lemma depth_pos (hp : p ∈ pre c) : 0 < depth c p := neg_pos.mpr hp.2

lemma depth_eq (c : Core) (p : V 4) :
    depth c p = c.h.r (RadGraph.base p) - rad (sp p) :=
  neg_sub ..

lemma track_time (c : Core) (z : V 3) (t : ℝ) : track c z t 0 = t := rfl

lemma proj_eq_track (hz : dirAt p = c.h.flow (p 0, z)) :
    c.h.proj p = track c z (p 0) :=
  congrArg (fun x => c.h.pt (p 0, x)) hz

lemma dist_track_le (hp : p ∈ pre c) (hz : dirAt p = c.h.flow (p 0, z)) :
    dist p (track c z (p 0)) ≤ depth c p := by
  rw [← proj_eq_track hz]
  exact (c.h.dist_proj_le p).trans_eq (abs_of_neg hp.2)

variable (m : Market ρ c)
include m

lemma sliced (hp : p ∈ eCoords) : Sliced (c.ge p) :=
  (m.reg p hp.1).2.self_of_nhds

lemma depth_le_one (hp : p ∈ pre c) : depth c p ≤ 1 := by
  rw [depth_eq]
  have h : c.h.r (RadGraph.base p) < stop :=
    m.horizon.upper hp.1.1 (rad_angle _)
  unfold stop at h
  rarith [h, rad_nonneg (sp p)]

lemma cd_depth (hp : p ∈ eCoords) : ContDiffAt ℝ 1 (depth c) p :=
  ((m.horizon.reg.cd_gap hp.1 (sp_ne hp)).of_le (by decide)).neg

lemma track_mem (hz : rad z = 1) (ht : t ≤ 0) : track c z t ∈ eCoords :=
  m.horizon.cyl_mem ht hz

lemma dir_track (hz : rad z = 1) (ht : t ≤ 0) :
    dirAt (track c z t) = c.h.flow (t, z) :=
  m.horizon.angle_cyl ht hz

lemma rad_track (hz : rad z = 1) (ht : t ≤ 0) :
    rad (sp (track c z t)) = c.h.r (t, c.h.flow (t, z)) :=
  m.horizon.reg.rad_pt ht (m.horizon.rad_flow ht hz)

lemma cd_track (hz : rad z = 1) (ht : t ≤ 0) :
    ContDiffAt ℝ 1 (track c z) t :=
  ((m.horizon.cd_cyl ht hz).of_le (by decide)).comp t
    (contDiffAt_id.prodMk contDiffAt_const)

lemma track_proj (hp : p ∈ eCoords) :
    track c (c.h.mark p) (p 0) = c.h.proj p :=
  m.horizon.cyl_mark_proj hp.1

end

/-!
## Quadratic price of deviations from the optimal velocity

A `Stage` consists of E metric and radial graph; we will consider the actual
E stage and time-shifted/rescaled stages in windows. Its `jet p` feeds the
support operator of `Graph.Speed`: it uses the slope of the graph at this
direction, but the radius of `p`. The optimal velocity `vel p` maximizes
depth derivative.

Here we record exact, pointwise kinematics; in particular for velocities of
time component one, the causal cone test is equivalent to requiring that
the deficit in depth derivative covers a positive quadratic `fee` on the
deviation from the optimal velocity.
-/

section

structure Stage where
  g : V 4 → Mat 4 4
  h : RadGraph

def actual (c : Core) : Stage := ⟨c.ge, c.h.toRadGraph⟩

namespace Stage
variable (s : Stage)

def jet (p : V 4) : Jet :=
  (RadGraph.base p, rad (sp p), fderiv ℝ s.h.r (RadGraph.base p))

def speed (p : V 4) : ℝ := Graph.speed s.g (s.jet p)
def vel (p : V 4) : V 4 := Graph.velocity s.g (s.jet p)
def alpha (p : V 4) : ℝ := Graph.alpha s.g (s.jet p)

/-- Covector supporting the cone. -/
def covector (p : V 4) : V 4 :=
  Graph.cov (dirAt p) (rad (sp p)) (s.jet p).2.2 (s.speed p)

def lapse (p : V 4) : ℝ :=
  ((s.g p)⁻¹ *ᵥ s.covector p) 0

def fee (p u : V 4) : ℝ :=
  s.lapse p / 2 * bil (s.g p) u u

lemma fee_zero (p : V 4) : s.fee p 0 = 0 := by
  rw [fee, bil_zero_left, mul_zero]

lemma fee_smul (p : V 4) (a : ℝ) (u : V 4) :
    s.fee p (a • u) = a^2 * s.fee p u := by
  rw [fee, fee, bil_smul_smul, mul_left_comm]

variable [SpeedAPI] {p : V 4} (hp : p ∈ eCoords) (hs : Sliced (s.g p))
include hp hs

lemma optimal :
    Optimal (s.g p) (dirAt p) (rad (sp p)) (s.jet p).2.2 (s.speed p) (s.vel p) := by
  have hs' : Sliced (s.g (place (RadGraph.base p) (rad (sp p)))) := by
    rw [place_base]; exact hs
  have h := Graph.optimal (rad_sp_pos hp) hs' (s.jet p).2.2
  rw [place_base] at h
  exact h

lemma lapse_pos : 0 < s.lapse p := (s.optimal hp hs).pos

lemma vel_time : s.vel p 0 = 1 := (s.optimal hp hs).time

lemma fee_pos {u : V 4} (hu : u 0 = 0) (hu0 : u ≠ 0) : 0 < s.fee p u :=
  mul_pos (half_pos (s.lapse_pos hp hs)) (hs.bil_pos hu hu0)

lemma fee_deviation (v : V 4) :
    s.covector p ⬝ᵥ v + s.fee p (v - s.vel p) = s.fee p v := by
  have he : (s.g p)⁻¹ *ᵥ s.covector p = s.lapse p • s.vel p :=
    (s.optimal hp hs).raise
  rw [fee, fee, bil_sub_self hs.isSymm, (s.optimal hp hs).null,
    ← bil_raise_right hs.det_ne, he, bil_smul_right]
  rarith

lemma causal_iff {v : V 4} (hv : v 0 = 1) :
    (Cone.ofSlice (s.g p)).causal v ↔
    s.covector p ⬝ᵥ v + s.fee p (v - s.vel p) ≤ 0 := by
  have hn : 0 ≤ v 0 := hv.ge.trans' zero_le_one
  rw [hs.causal_iff, and_iff_left hn, s.fee_deviation hp hs, fee,
    ← mul_le_mul_iff_right₀ (half_pos (s.lapse_pos hp hs)), mul_zero]

end Stage

/-! ## In the actual stage -/

variable {ρ : ℝ} {c : Core} {p v : V 4} (m : Market ρ c)
include m

omit m in
lemma dq (c : Core) (p v : V 4) :
    fderiv ℝ (depth c) p v = -fderiv ℝ c.h.gap p v :=
  DFunLike.congr_fun (fderiv_fun_neg (f := c.h.gap) (x := p)) v

lemma covector_dot (hp : p ∈ eCoords) (hv : v 0 = 1) :
    (actual c).covector p ⬝ᵥ v = fderiv ℝ (depth c) p v - (actual c).speed p := by
  have hd : DifferentiableAt ℝ c.h.r (RadGraph.base p) :=
    (m.horizon.reg.cd hp.1 (rad_angle _)).differentiableAt (by decide)
  have he := normal_gap (rad_angle _) (rad_sp_pos hp) hd v
  rw [place_base] at he
  rw [Stage.covector, cov, sub_dotProduct, neg_dotProduct, smul_dotProduct,
    single_one_dotProduct, hv, smul_eq_mul, mul_one, dq, ← he]
  rfl

variable [SpeedAPI]

lemma causal_criterion (hp : p ∈ eCoords) (hv : v 0 = 1) :
    (Cone.ofSlice (c.ge p)).causal v ↔
    fderiv ℝ (depth c) p v + (actual c).fee p (v - (actual c).vel p) ≤ (actual c).speed p := by
  refine ((actual c).causal_iff hp (sliced m hp) hv).trans ?_
  rw [covector_dot m hp hv, sub_add_eq_add_sub, sub_nonpos]

/-! ## On the graph: speed zero and the ruling realizes optimal velocity -/

private lemma speed_nonpos (hp : p ∈ eCoords) (hg : c.h.gap p = 0) :
    (actual c).speed p ≤ 0 := by
  have o := (actual c).optimal hp (sliced m hp)
  have hn := m.null.outflow hp.1 hg o.causal
  have h := (actual c).fee_deviation hp (sliced m hp) ((actual c).vel p)
  rw [covector_dot m hp o.time, dq, sub_self, Stage.fee_zero, Stage.fee, o.null] at h
  rarith [h, hn]

variable {z : V 3} {t : ℝ}

lemma speed_track (hz : rad z = 1) (ht : t ≤ 0) :
    (actual c).speed (track c z t) = 0 ∧
    deriv (track c z) t = (actual c).vel (track c z t) := by
  let x := track c z t
  let u := deriv (track c z) t
  have hx : x ∈ eCoords := track_mem m hz ht
  have hs := sliced m hx
  have hu : u 0 = 1 := m.horizon.deriv_cyl_time (by decide) ht hz
  have hd : fderiv ℝ c.h.gap x u = 0 :=
    m.horizon.deriv_gap_cyl (by decide) (uniqueDiffOn_Iic _) ht hz
  have hlo := (causal_criterion m hx hu).mp (m.null.causal ht hz)
  rw [dq, hd, neg_zero, zero_add] at hlo
  have hhi : (actual c).speed x ≤ 0 :=
    speed_nonpos m hx (m.horizon.gap_cyl ht hz)
  have he : (u - (actual c).vel x) 0 = 0 := by
    rw [Pi.sub_apply, hu, Stage.vel_time _ hx hs, sub_self]
  have hu' : u - (actual c).vel x = 0 := by
    by_contra hn
    exact (hlo.trans hhi).not_gt ((actual c).fee_pos hx hs he hn)
  rw [hu', Stage.fee_zero] at hlo
  exact ⟨le_antisymm hhi hlo, sub_eq_zero.mp hu'⟩

lemma speed_proj (hp : p ∈ eCoords) : (actual c).speed (c.h.proj p) = 0 := by
  rw [← track_proj m hp]
  exact (speed_track m (m.horizon.rad_mark hp.1) hp.1).1

omit [SpeedAPI] in
lemma jet_track (hz : rad z = 1) (ht : t ≤ 0) :
    (actual c).jet (track c z t) = c.h.jet (t, c.h.flow (t, z)) := by
  rw [Stage.jet, rad_track m hz ht, RadGraph.base, track_time, ← dirAt, dir_track m hz ht]
  rfl

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Market.speed_zero (ht : t ≤ 0) {x : V 3} (hx : rad x = 1) :
    speed c.ge (c.h.jet (t, x)) = 0 := by
  have hz := m.horizon.rad_label ht hx
  have h := (speed_track m hz ht).1
  rw [Stage.speed, jet_track m hz ht, m.horizon.flow_label ht hx] at h
  exact h

lemma flow_deriv (hz : rad z = 1) (ht : t ≤ 0) :
    HasDerivAt (fun u => c.h.flow (u, z)) (angular c.ge (c.h.jet (t, c.h.flow (t, z)))) t := by
  let q := (t, c.h.flow (t, z))
  let r := c.h.r q
  have dy := ((cd_track m hz ht).differentiableAt one_ne_zero).hasDerivAt
  rw [(speed_track m hz ht).2, Stage.vel, jet_track m hz ht] at dy
  have hy := sp_ne (track_mem m hz ht)
  have db := ((RadGraph.cd_base hy).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t dy
  have hx := m.horizon.rad_flow ht hz
  have hturn := fderiv_base_place q (m.horizon.reg.pos ht hx)
  have he : place q r = track c z t := place_pt _ hx
  rw [he] at hturn
  rw [hturn] at db
  let f u := c.h.flow (u, z)
  have df : DifferentiableAt ℝ f t :=
    ((m.horizon.cd_flow ht hz).differentiableAt (by decide)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const z))
  have dp := (hasDerivAt_id t).prodMk df.hasDerivAt
  have eq (u) (hu : u ∈ Iic 0) : RadGraph.base (track c z u) = (u, f u) :=
    Prod.ext rfl (dir_track m hz hu)
  have d := (uniqueDiffOn_Iic 0 t ht).eq_deriv _ (dp.hasDerivWithinAt.congr eq (eq t ht))
    db.hasDerivWithinAt
  have e : deriv f t = angular c.ge (c.h.jet (t, c.h.flow (t, z))) := congrArg Prod.snd d
  exact e ▸ df.hasDerivAt

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Market.horizontal {s : ℝ} {x : V 3}
    (ht : t ≤ 0) (hs : s ≤ 0) (hx : rad x = 1) :
    HasDerivAt (fun u => traceAngle c t u x)
      (angular c.ge (c.h.jet (s, traceAngle c t s x))) s :=
  flow_deriv m (m.horizon.rad_label ht hx) hs

omit [SpeedAPI] in
lemma alpha_track (hz : rad z = 1) (ht : t ≤ 0) :
    (actual c).alpha (track c z t) = rate c t (c.h.flow (t, z)) := by
  rw [Stage.alpha, jet_track m hz ht]
  rfl

end

/-!
## Uniform collar kinematics: bounds package

The geometric inputs to our differential comparisons: a Lipschitz bound
in each slice for optimal velocity and radial speed coefficient, graph
clearance from the rim, ellipticity of the fee.
-/

section

namespace Stage

variable (s : Stage)

/-- Combined response fields that need a Lipschitz bound. -/
def response (p : V 4) := (s.alpha p, s.vel p)

def margin (p : V 4) : ℝ := s.h.r (RadGraph.base p) - rim

def screen : Set (V 4) := {u | ‖u‖ = 1 ∧ u 0 = 0}

structure Control (U : Set (V 4)) (K : ℝ) : Prop where
  one : 1 ≤ K
  amp {p} : p ∈ U → ‖s.response p‖ ≤ K
  lip {p q} : p ∈ U → q ∈ U → p 0 = q 0 →
    dist (s.response p) (s.response q) ≤ K * dist p q
  room {p} : p ∈ U → 1 ≤ K * s.margin p
  fee_unit {p u} : p ∈ U → u ∈ screen → 1 ≤ K * s.fee p u ∧ s.fee p u ≤ K

namespace Control

variable {s} {U : Set (V 4)} {K : ℝ} (b : s.Control U K) {p q u : V 4}
include b

lemma pos : 0 < K := zero_lt_one.trans_le b.one

lemma alpha_bd (hp : p ∈ U) : |s.alpha p| ≤ K :=
  (le_max_left _ _).trans (b.amp hp)

lemma vel_bd (hp : p ∈ U) : ‖s.vel p‖ ≤ K :=
  (le_max_right _ _).trans (b.amp hp)

lemma alpha_lip (hp : p ∈ U) (hq : q ∈ U) (h : p 0 = q 0) :
    |s.alpha p - s.alpha q| ≤ K * dist p q :=
  (le_max_left _ _).trans (b.lip hp hq h)

lemma vel_lip (hp : p ∈ U) (hq : q ∈ U) (h : p 0 = q 0) :
    dist (s.vel p) (s.vel q) ≤ K * dist p q :=
  (le_max_right _ _).trans (b.lip hp hq h)

lemma elliptic (hp : p ∈ U) (hu : u 0 = 0) :
    ‖u‖ ^ 2 ≤ K * s.fee p u ∧ s.fee p u ≤ K * ‖u‖ ^ 2 := by
  rcases eq_or_ne u 0 with rfl | hn
  · rw [norm_zero, fee_zero]
    constructor <;> rarith
  let w := ‖u‖⁻¹ • u
  have hw : w ∈ screen :=
    ⟨norm_smul_inv_norm (𝕜 := ℝ) hn, by rw [show w 0 = ‖u‖⁻¹ * u 0 from rfl, hu, mul_zero]⟩
  have he : s.fee p u = ‖u‖ ^ 2 * s.fee p w := by
    rw [← fee_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨hl, hh⟩ := b.fee_unit hp hw
  rw [he]
  constructor
  · rarith [hl * sq_nonneg ‖u‖]
  · rarith [hh * sq_nonneg ‖u‖]

end Control
end Stage

end

end Chamber

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
