module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Pair.BlocksShooterPair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksChartStrong
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasPhysical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Momentum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith

/-!
# Paired stationary placement

SB Ra and PRS I.B–D. Interface for placing a spherical self-similar
solution `Pair` (in center-normalized EF gauges) on the Cartesian
cylinder. Compare `Sphere.Stage`, for a different configuration of
horizons.

* The two charts overlap through the full bridge; relative scale is
  chosen so the seam corresponds to the launching slice of the
  Cartesian cylinder.
* A `portal i` places the side-`i` EF chart in side-`i` chamber
  coordinates. A `panel i` maps that same EF chart into (shared)
  Cartesian coordinates. In particular Cartesian time orientation is
  **reversed** in the second chart (`i = true`, future side).
* We place all pairs, including the weak ones (larger rates); at a
  weak horizon we don't impose differentiability on the solution.
  Small rates give high regularity. No loss away from both horizons.

`Box.Valid` is the overall specification: coordinate geometry
(`Dry`), realization of metric and gas (`Scene`), equations (`Music`),
regularity. For families, use `SmoothAt`. The contract `Boxes` states
that such placements can be made for every valid pair, preserving
smooth dependence.

Here are coordinate conventions.
* Side `i = false` uses EF time `s` oriented as in Cartesian
  coordinates; side `true` uses reversed EF time. `sign i` is the
  relative sign. In either chamber's own coordinates (`portal i`),
  `σ = 1`: both chamber times are in the shrinking direction.
* EF tag `t = (s,y)`; chamber radius `r`; `y = height i r`.
  Chamber time is `s + lag i y`. Genuine EF chart:
  `y < top i`. These two charts cover the cylinder off the axes,
  with change of coordinates `(s - p.w i y, p.Y - y)`.
  For convenience the position map is even bijective (with arbitrary
  time lag) on the *whole* EF half-plane extended to all real
  `y`, mapping to the cylinder off the axes; the overlap height
  rule is also global, though the full change of coordinates is only
  required on the genuine overlap (`p.c i < y`, `y < top i`).

We include API on fields and on geometry (chart domains, overlap,
symmetries, Minkowski core description).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Sphere Render Set Filter
open Real (exp log)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise
sb_fix_matrix

structure Box where
  p : Pair
  portal : Bool → Portal
  C : Bool → ℝ
  g : Fabric
  root : V 4 → V 3 → ℝ

namespace Box

variable (S : Box)

def panel (i : Bool) := (S.portal i).panel.post (into i)

def sign (i : Bool) : ℝ := if i then -1 else 1

/-- Chart upper limit. -/
def top (i : Bool) := S.p.Y - S.p.c (!i)

abbrev q (i : Bool) := (S.p.rad i).q

/-- Area radius squared. -/
def a (i : Bool) (t : ℝ × ℝ) := (exp (-t.1) / (S.p.rad i).R t.2) ^ 2

abbrev height (i : Bool) := (S.portal i).height

abbrev radius (i : Bool) := (S.portal i).radius

abbrev lag (i : Bool) := (S.portal i).lag

/-- Area radius squared in the normalized chamber metric. -/
def b (i : Bool) (y : ℝ) := (exp (S.lag i y) / (S.p.rad i).R y) ^ 2

/-- True radial clock in the chamber. -/
def zoom (i : Bool) (y : ℝ) := Mirror.clock (S.radius i y)

/-- Common wave speed very near the axes. -/
def speed : ℝ := exp (-100)

/-- Linear change to Minkowski coordinates near an axis. Time component
is **positive**, spatial orientation unchanged. -/
def D (i : Bool) : Mat 4 4 := S.C i • spaceBlock (-sign i) (speed⁻¹ • 1)

/-- Image of the indicated chart subdomain (typically `U ⊆ Iio (S.top i)`). -/
def Domain (i : Bool) (U : Set ℝ) : Set (V 4) :=
  {x | ∃ t : ℝ × ℝ, t.2 ∈ U ∧ ∃ h, (S.panel i).atFrame t h = x}

/-- Height less than `y`, with axis. -/
def Core (i : Bool) (y : ℝ) : Set (V 4) :=
  {x | x ∈ port i ∧ rad (sp (outof i x)) < S.radius i y}

/-- Inverse EF tag, with angle recovered separately as `dir (sp x)`. -/
def loc (i : Bool) (x : V 4) := (S.portal i).loc (outof i x)

abbrev B := Gas.promote 1 S.root

def launch (v : V 3) := S.root (tx 0 v)

def seed : Seed := (S.g, S.launch)

/-- Points of guaranteed regularity. -/
structure Regular (n : ℕ) (x : V 4) : Prop where
  order : 2 ≤ n
  ne : x ≠ 0
  small : ∀ i, x ∈ S.Domain i {S.p.c i} → S.p.Small i n

/-! ## Specifications -/

/-- Coordinate geometry (independent of `g` and `root`). -/
structure Dry : Prop where
  pair : S.p.Valid
  sound : ∀ i, (S.portal i).Sound
  σ : ∀ i, (S.portal i).σ = 1
  height_cd : ∀ i {r}, 0 < r → ContDiffAt ℝ ∞ (S.height i) r
  radius_cd : ∀ i y, ContDiffAt ℝ ∞ (S.radius i) y
  lag_cd : ∀ i {y}, y < S.top i → ContDiffAt ℝ ∞ (S.lag i) y
  height_deriv : ∀ i {r}, 0 < r → 0 < deriv (S.height i) r
  -- Center
  C_pos : ∀ i, 0 < S.C i
  radius_core : ∀ i {y}, y ≤ -3.7 → S.radius i y = speed / (-1 - y)
  lag_core : ∀ i {y}, y ≤ -3.7 → exp (S.lag i y) * (1 + 1 / y) = S.C i
  -- Marking near horizon
  height_mark : ∀ i {r}, r ∈ Icc 0.08 0.103 →
    S.height i r = S.p.c i + (r - 0.1)
  lag_mark : ∀ i {v}, |v| ≤ 0.03 →
    S.lag i (S.p.c i + v) = S.lag i (S.p.c i) + 0.01 * v
  -- Seam
  height_mid : ∀ i, S.height i 0.125 = S.p.m i
  lag_mid : ∀ i, S.lag i (S.p.m i) = log ((S.p.rad i).R (S.p.m i))
  -- Overlap
  zoom_match : ∀ i y, S.zoom (!i) (S.p.Y - y) = Mirror.swap (S.zoom i y)
  lag_match : ∀ i {y}, S.p.c i < y → y < S.top i →
    S.p.w i y + S.lag i y - S.lag (!i) (S.p.Y - y) = Mirror.shift (S.zoom i y)
  -- Temporal chamber zone
  room : ∀ i, S.height i 0.142 < S.top i
  lag_deriv : ∀ i {y}, S.radius i y ≤ 0.142 →
    0 < deriv (S.lag i) y ∧ 0 < 1 + S.q i y * deriv (S.lag i) y

/-- Metric and gas. -/
structure Scene : Prop where
  base : ∀ i, Base (face i S.g)
  g_zero : S.g 0 = 0
  css : ∀ {a : ℝ}, 0 < a → ∀ x, S.g (a • x) = S.g x
  spin : ∀ (h : SO) x, pull (met S.g (SO.spin h *ᵥ x)) (SO.spin h) = met S.g x
  root_profile : ∀ x, Gas.Profile 1 (S.root x)
  root_nonneg : ∀ x v, 0 ≤ S.root x v
  root_zero : S.root 0 = 0
  root_css : ∀ {a : ℝ}, 0 < a → ∀ x, S.root (a • x) = S.root x
  root_spin : ∀ (h : SO) x v, S.root (SO.spin h *ᵥ x) (h.1 *ᵥ v) = S.root x v
  met_core : ∀ i {x}, x ∈ S.Core i (-3.7) → met S.g x = pull (eta 4) (S.D i)
  root_core : ∀ i {x}, x ∈ S.Core i (-3.7) → S.root x = 0
  view : ∀ i {t : ℝ × ℝ}, t.2 < S.top i → ∀ h,
    View (met S.g ((S.panel i).atFrame t h)) ((S.panel i).frame t h)
      (S.q i t.2) (S.a i t) (sign i)
  arc : ∀ i {t : ℝ × ℝ}, t.2 < S.top i → ∀ h,
    ArcRoot ((S.panel i).frame t h) (S.q i t.2) (sign i)
      (S.B ((S.panel i).atFrame t h)) (fun z => exp (-t.1) * (S.p.rad i).f t.2 z)
  chamber : ∀ i {t : ℝ × ℝ}, S.radius i t.2 ≤ 0.142 → ∀ h,
    View (gi (face i S.g) ((S.portal i).panel.atFrame t h))
      ((S.portal i).panel.frame t h) (S.q i t.2) (S.b i t.2) 1

/-- Field equations on the regular part. -/
structure Music : Prop where
  liouville : ∀ {x}, S.Regular 2 x → ∀ {v}, v ≠ 0 →
    Gas.liouville (met S.g) S.B x v = 0
  ricci : ∀ {x}, S.Regular 2 x →
    Coord.ricci (met S.g) x = Gas.tensor (met S.g x) ((S.B x) ^ 2)
  einstein : ∀ {x}, S.Regular 2 x →
    Coord.einstein (met S.g) x = Gas.tensor (met S.g x) ((S.B x) ^ 2)
  lit : S.p.Live → ∀ i u, rad (sp u) ∈ insert 0.099 (Icc 0.112 0.13) →
    Coord.ricci (met S.g) (into i u) ≠ 0

structure SoftAt (F : ℝ → Box) (s : ℝ) : Prop where
  pair : Pair.SmoothAt (fun u => (F u).p) s
  C : ∀ i, ContDiffAt ℝ ∞ (fun u => (F u).C i) s
  height : ∀ i {r}, 0 < r → ContDiffAt ℝ ∞ (fun u => (F u.1).height i u.2) (s, r)
  radius : ∀ i y, ContDiffAt ℝ ∞ (fun u => (F u.1).radius i u.2) (s, y)
  lag : ∀ i {y}, y < (F s).top i →
    ContDiffAt ℝ ∞ (fun u => (F u.1).lag i u.2) (s, y)
  σ : ∀ i, ContDiffAt ℝ ∞ (fun u => ((F u).portal i).σ) s

/-- Regularity in a family. -/
structure SmoothAt (F : ℝ → Box) (s : ℝ) : Prop extends SoftAt F s where
  cont : ∀ {x}, x ≠ 0 → ContinuousAt (fun u => (F u.1).g u.2) (s, x)
  g : ∀ {n x}, (F s).Regular n x → ContDiffAt ℝ n (fun u => (F u.1).g u.2) (s, x)
  root : ∀ {n x}, (F s).Regular n x → ∀ v,
    ContDiffAt ℝ n (fun u => (F u.1).root u.2.1 u.2.2) (s, x, v)

/-- Box specification. -/
structure Valid : Prop extends S.Dry, S.Scene, S.Music where
  smooth : SmoothAt (fun _ => S) 0

/-- High regularity. -/
structure High (n : ℕ) : Prop extends S.Valid where
  order : 2 ≤ n
  small : ∀ i, S.p.Small i n

structure Maker (F : Pair → Box) : Prop where
  pair : ∀ p, (F p).p = p
  valid : ∀ {p}, p.Valid → (F p).Valid
  smooth : ∀ {p : ℝ → Pair}, (∀ s, (p s).Valid) →
    (∀ s, Pair.SmoothAt p s) → ∀ s, SmoothAt (F ∘ p) s

end Box

class Boxes : Prop where
  exists_maker : ∃ F, Box.Maker F

namespace Box
open scoped DecArith RealArith

variable {S : Box} {i : Bool} {r y : ℝ} {t : ℝ × ℝ} {x : V 4}

/-! ## Field regularity -/

section
variable {n m : ℕ}

private theorem small_down {p : Pair} (h : p.Small i n) (hm : m ≤ n) : p.Small i m := by
  have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
  unfold Pair.Small at *
  rarith [h, hmn]

theorem Regular.of_le (hx : S.Regular n x) (hm : m ≤ n) (hm' : 2 ≤ m) :
    S.Regular m x :=
  ⟨hm', hx.ne, fun i h => small_down (hx.small i h) hm⟩

theorem Regular.two (hx : S.Regular n x) : S.Regular 2 x := hx.of_le hx.order le_rfl

namespace Valid
variable (H : S.Valid)
include H

theorem cont (hx : x ≠ 0) : ContinuousAt S.g x :=
  (H.smooth.cont hx).comp (f := fun x => (0, x)) (continuousAt_const.prodMk_nhds continuousAt_id)

theorem g_cd_regular (hx : S.Regular n x) : ContDiffAt ℝ n S.g x :=
  (H.smooth.g hx).comp (f := fun x => (0, x)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem root_cd_regular (hx : S.Regular n x) (v) :
    ContDiffAt ℝ n (Function.uncurry S.root) (x, v) :=
  (H.smooth.root hx v).comp (f := fun z => (0, z)) _ (contDiffAt_const.prodMk contDiffAt_id)

end Valid

namespace High
variable (H : S.High n)
include H

theorem of_le (hm : m ≤ n) (hm' : 2 ≤ m) : S.High m :=
  ⟨H.toValid, hm', fun i => small_down (H.small i) hm⟩

theorem reg (hx : x ≠ 0) : S.Regular n x := ⟨H.order, hx, fun i _ => H.small i⟩

theorem g_cd (hx : x ≠ 0) : ContDiffAt ℝ n S.g x := H.g_cd_regular (H.reg hx)

theorem root_cd (hx : x ≠ 0) (v) :
    ContDiffAt ℝ n (Function.uncurry S.root) (x, v) :=
  H.root_cd_regular (H.reg hx) v

end High

theorem Maker.high {F} (H : Maker F) {p : Pair}
    (hp : p.Valid) (hn : 2 ≤ n) (hs : ∀ i, p.Small i n) :
    (F p).High n :=
  ⟨H.valid hp, hn, by rw [H.pair]; exact hs⟩

end

/-! ## Zones -/

theorem sign_not (i) : sign (!i) = -sign i := by cases i <;> simp [sign]

theorem sign_mul_self (i) : sign i * sign i = 1 := by cases i <;> simp [sign]

theorem speed_pos : 0 < speed := Real.exp_pos _

section
variable (S i)

theorem Y_mid : S.p.Y - S.p.m i = S.p.m (!i) := by
  cases i <;> simp [Pair.Y]

theorem lt_top : y < S.top i ↔ S.p.c (!i) < S.p.Y - y := lt_sub_comm

theorem lt_top_other : S.p.Y - y < S.top (!i) ↔ S.p.c i < y := by
  rw [S.lt_top, Bool.not_not, sub_sub_cancel]

end

namespace Dry

variable (H : S.Dry)
include H

section
variable (i)

theorem c_lt_mid : S.p.c i < S.p.m i := by darith [H.pair.m_lower i]

theorem mid_lt_top : S.p.m i < S.top i := by
  rw [S.lt_top, S.Y_mid]
  exact H.c_lt_mid _

theorem c_lt_top : S.p.c i < S.top i := (H.c_lt_mid i).trans (H.mid_lt_top i)

theorem core_lt_top : -3.7 < S.top i := by darith [H.pair.c_lower i, H.c_lt_top i]

theorem radius_pos (y) : 0 < S.radius i y := (H.sound i).pos _

theorem height_radius (y) : S.height i (S.radius i y) = y := (H.sound i).height_radius _

theorem radius_height (hr : 0 < r) : S.radius i (S.height i r) = r :=
  (H.sound i).radius_height hr

theorem height_mono : StrictMonoOn (S.height i) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hr => (H.height_cd i hr).continuousAt.continuousWithinAt)
    (fun _ hr => H.height_deriv i (interior_subset hr))

theorem radius_mono : StrictMono (S.radius i) := by
  intro y v h
  rwa [← (H.height_mono i).lt_iff_lt (H.radius_pos _ _) (H.radius_pos _ _),
    H.height_radius, H.height_radius]

theorem radius_lt (hr : 0 < r) : S.radius i y < r ↔ y < S.height i r := by
  rw [← (H.height_mono i).lt_iff_lt (H.radius_pos _ _) hr, H.height_radius]

theorem lt_radius (hr : 0 < r) : r < S.radius i y ↔ S.height i r < y := by
  rw [← (H.height_mono i).lt_iff_lt hr (H.radius_pos _ _), H.height_radius]

theorem radius_le (hr : 0 < r) : S.radius i y ≤ r ↔ y ≤ S.height i r :=
  le_iff_le_iff_lt_iff_lt.mpr (H.lt_radius _ hr)

theorem le_radius (hr : 0 < r) : r ≤ S.radius i y ↔ S.height i r ≤ y :=
  le_iff_le_iff_lt_iff_lt.mpr (H.radius_lt _ hr)

theorem height_c : S.height i 0.1 = S.p.c i := by
  rw [H.height_mark _ (by constructor <;> norm_num), sub_self, add_zero]

theorem radius_c : S.radius i (S.p.c i) = 0.1 := by
  rw [← H.height_c, H.radius_height _ (by norm_num)]

theorem radius_mid : S.radius i (S.p.m i) = 0.125 := by
  rw [← H.height_mid, H.radius_height _ (by norm_num)]

theorem radius_deriv (y) : 0 < deriv (S.radius i) y := by
  have hr := H.radius_pos i y
  have hd := ((H.height_cd i hr).differentiableAt (by simp)).hasDerivAt.comp y
    (((H.radius_cd i y).differentiableAt (by simp)).hasDerivAt)
  rw [show S.height i ∘ S.radius i = id from funext (H.height_radius i)] at hd
  exact pos_of_mul_pos_right ((hd.unique (hasDerivAt_id y)).symm ▸ zero_lt_one)
    (H.height_deriv i hr).le

end

theorem zone (h : S.radius i y ≤ 0.142) : y < S.top i :=
  ((H.radius_le i (by norm_num)).mp h).trans_lt (H.room i)

theorem bridge (h : 0.1 < S.radius i y) : S.p.c i < y := by
  rwa [H.lt_radius i (by norm_num), H.height_c] at h

theorem q_pos (hl : S.p.c i < y) (hy : y < S.top i) : 0 < S.q i y := H.pair.q_pos _ _ hl hy

theorem q_ne (hc : y ≠ S.p.c i) (hy : y < S.top i) : S.q i y ≠ 0 :=
  hc.lt_or_gt.elim (fun h => (H.pair.q_neg _ _ h).ne) (fun h => (H.q_pos h hy).ne')

theorem R_pos (hy : y < S.top i) : 0 < (S.p.rad i).R y :=
  (H.pair.frozen _ _ hy).R_pos

theorem a_pos (hy : t.2 < S.top i) : 0 < S.a i t :=
  pow_pos (div_pos (Real.exp_pos _) (H.R_pos hy)) _

theorem b_pos (hy : y < S.top i) : 0 < S.b i y :=
  pow_pos (div_pos (Real.exp_pos _) (H.R_pos hy)) _

theorem a_match (hl : S.p.c i < t.2) (hy : t.2 < S.top i) :
    S.a (!i) (t.1 - S.p.w i t.2, S.p.Y - t.2) = S.a i t := by
  unfold a
  dsimp only
  rw [(H.pair.matching _ _ hl hy).R, neg_sub, sub_eq_add_neg, Real.exp_add,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem good (hy : y < S.top i) : (S.portal i).GoodAt ∞ y where
  toSound := H.sound _
  lag := H.lag_cd _ hy
  radius := H.radius_cd _ _
  height := H.height_cd _ (H.radius_pos _ _)

theorem reg_portal (hy : t.2 < S.top i) (h) : (S.portal i).panel.RegularAt ∞ t h :=
  (H.good hy).regular (by simp) _

variable (i)

/-! Near the mark -/

theorem q_mark (hr : r ∈ Icc 0.08 0.103) : -1 < S.q i (S.height i r) := by
  apply H.pair.q_near
  · rw [H.height_mark _ hr]; darith [hr.1]
  · exact H.zone (by rw [H.radius_height _ (by darith [hr.1])]; darith [hr.2])

theorem dheight_mark (hr : r ∈ Ioo 0.08 0.103) : deriv (S.height i) r = 1 :=
  (((hasDerivAt_id' r).sub_const _).const_add _ |>.congr_of_eventuallyEq
    ((eventually_mem_set.mpr (isOpen_Ioo.mem_nhds hr)).mono
      (fun _ h => H.height_mark _ (Ioo_subset_Icc_self h)))).deriv

theorem radius_mark {v : ℝ} (hv : |v| < 0.003) :
    S.radius i (S.p.c i + v) = 0.1 + v := by
  rw [abs_lt] at hv
  have e := H.height_mark i (r := 0.1 + v) ⟨by darith [hv], by darith [hv]⟩
  rw [add_sub_cancel_left] at e
  rw [← e, H.radius_height _ (by darith [hv])]

theorem radius_near_c :
    S.radius i =ᶠ[𝓝 (S.p.c i)] fun y => 0.1 + (y - S.p.c i) := by
  filter_upwards [Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 0.003)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  rw [← H.radius_mark i hy, add_sub_cancel]

theorem lag_near (hy : |y - S.p.c i| < 0.03) :
    S.lag i =ᶠ[𝓝 y] fun v => S.lag i (S.p.c i) + 0.01 * (v - S.p.c i) := by
  filter_upwards [(continuousAt_id.sub continuousAt_const).abs.eventually
    (gt_mem_nhds hy)] with v hv
  change |v - S.p.c i| < 0.03 at hv
  rw [← H.lag_mark i hv.le, add_sub_cancel]

theorem dradius_c : deriv (S.radius i) (S.p.c i) = 1 :=
  ((((hasDerivAt_id' _).sub_const _).const_add _).congr_of_eventuallyEq (H.radius_near_c i)).deriv

theorem dlag_mark (hy : |y - S.p.c i| < 0.03) : deriv (S.lag i) y = 0.01 :=
  (((((hasDerivAt_id' _).sub_const _).const_mul _).const_add _).congr_of_eventuallyEq
    (H.lag_near i hy)).deriv.trans (mul_one _)

theorem dlag_c : deriv (S.lag i) (S.p.c i) = 0.01 := H.dlag_mark i (by norm_num)

end Dry

/-! ## Flat-core matrix -/

theorem sign_ne (i) : sign i ≠ 0 := left_ne_zero_of_mul_eq_one (sign_mul_self i)

theorem Dry.D_det (H : S.Dry) (i) : (S.D i).det ≠ 0 := by
  rw [D, Matrix.det_smul, det_spaceBlock, Matrix.det_smul, Matrix.det_one, mul_one]
  exact mul_ne_zero (pow_ne_zero _ (H.C_pos i).ne') (mul_ne_zero (neg_ne_zero.mpr (sign_ne _))
    (pow_ne_zero _ (inv_ne_zero speed_pos.ne')))

section
variable (S i)

theorem D_mulVec (x) :
    S.D i *ᵥ x = S.C i • tx (-sign i * x 0) (speed⁻¹ • sp x) := by
  rw [D, Matrix.smul_mulVec, spaceBlock_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem D_spin (h : SO) : S.D i * SO.spin h = SO.spin h * S.D i := by
  rw [D, SO.spin, smul_mul_assoc, mul_smul_comm, ← spaceBlock_mul, ← spaceBlock_mul, one_mul,
    mul_one, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]

theorem eta_block : eta 4 = spaceBlock (-1) 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem D_pull :
    pull (eta 4) (S.D i) = S.C i ^ 2 • spaceBlock (-1) ((speed ^ 2)⁻¹ • 1) := by
  rw [D, pull, Matrix.transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← sq, transpose_spaceBlock, Matrix.transpose_smul, Matrix.transpose_one, eta_block,
    ← spaceBlock_mul, ← spaceBlock_mul, Matrix.mul_one, smul_mul_assoc, Matrix.one_mul,
    smul_smul, ← sq, inv_pow]
  rw [neg_mul_neg, mul_neg, mul_one, sign_mul_self]

end

private theorem neg_sign_inv (i) (a) : -sign i * (a * -sign i) = a := by
  rw [mul_comm a, ← mul_assoc, neg_mul_neg, sign_mul_self, one_mul]

private theorem core_image (hr : 0 < r) :
    rad (sp x) < r * (-sign i * x 0) ↔
    ∃ u : V 4, rad (sp u) < r ∧ x = exp (-u 0) • tx (-sign i) (sp u) := by
  constructor
  · intro h
    have ht := pos_of_mul_pos_right ((rad_nonneg _).trans_lt h) hr.le
    refine ⟨tx (-log (-sign i * x 0)) ((-sign i * x 0)⁻¹ • sp x), ?_, ?_⟩
    · rwa [sp_tx, rad_smul, abs_of_pos (inv_pos.mpr ht), inv_mul_lt_iff₀ ht, mul_comm _ r]
    · rw [tx_zero, neg_neg, Real.exp_log ht, sp_tx, ← tx_smul, smul_inv_smul₀ ht.ne',
        mul_assoc, neg_sign_inv, tx_sp]
  · rintro ⟨u, h, rfl⟩
    rwa [sp_smul, sp_tx, rad_smul, abs_of_pos (Real.exp_pos _), Pi.smul_apply, smul_eq_mul,
      tx_zero, neg_sign_inv, mul_comm r, mul_lt_mul_iff_right₀ (Real.exp_pos _)]

theorem Dry.radius_core_le (H : S.Dry) (i) (hy : y ≤ -3.7) : S.radius i y ≤ speed := by
  rw [H.radius_core _ hy]
  exact div_le_self speed_pos.le (by darith [hy])

theorem Dry.flat_coords (H : S.Dry) (i) (hy : t.2 ≤ -3.7) (θ) :
    S.D i *ᵥ (exp (-(t.1 + S.lag i t.2)) • tx (-sign i) (S.radius i t.2 • θ)) =
      tx (exp (-t.1) * (1 + 1 / t.2)) ((exp (-t.1) / (-t.2)) • θ) := by
  have hsp := speed_pos
  have e : exp (-(t.1 + S.lag i t.2)) * S.C i = exp (-t.1) * (1 + 1 / t.2) := by
    rw [← H.lag_core i hy, ← mul_assoc, ← Real.exp_add, neg_add, add_assoc,
      neg_add_cancel, add_zero]
  rw [Matrix.mulVec_smul, D_mulVec, tx_zero, neg_mul_neg, sign_mul_self, sp_tx, smul_smul, e,
    ← tx_smul, mul_one, smul_smul, smul_smul, H.radius_core _ hy, mul_assoc, ← mul_div_assoc,
    inv_mul_cancel₀ hsp.ne']
  have hy0 : t.2 < 0 := by darith [hy]
  have hyp : 0 < -1 - t.2 := by darith [hy]
  congr 2
  field_simp [hy0.ne]
  rarith

variable {u : V 4}

theorem into_speed (i) (hu : rad (sp u) ≤ speed) :
    into i u = exp (-u 0) • tx (-sign i) (sp u) := by
  conv_lhs => rw [← tx_sp u]
  rw [into_near_axis _ _ (hu.trans (Real.exp_le_exp.mpr (by norm_num))), ← tx_smul]
  cases i <;> simp [sign]

theorem into_core (S : Box) (i) (y) (u) :
    into i u ∈ S.Core i y ↔ rad (sp u) < S.radius i y := by
  rw [Core, mem_ofPred, and_iff_right (into_mem _ _), outof_into]

theorem Dry.core_iff (H : S.Dry) (i) (hy : y ≤ -3.7) :
    x ∈ S.Core i y ↔ rad (sp x) < speed / (-1 - y) * (-sign i * x 0) := by
  rw [← H.radius_core i hy, core_image (H.radius_pos _ _)]
  have hr := H.radius_core_le i hy
  constructor
  · rintro ⟨hp, hx⟩
    exact ⟨_, hx, (into_outof hp).symm.trans (into_speed _ (hx.le.trans hr))⟩
  · rintro ⟨u, hu, rfl⟩
    rwa [← into_speed _ (hu.le.trans hr), S.into_core]

theorem Dry.D_island (H : S.Dry) (hx : x ∈ S.Core i (-3.7)) :
    rad (sp (S.D i *ᵥ x)) < (S.D i *ᵥ x) 0 := by
  have hr := (H.core_iff i le_rfl).mp hx
  rw [← H.radius_core i le_rfl] at hr
  rw [D_mulVec, sp_smul, sp_tx, rad_smul, abs_of_pos (H.C_pos _),
    Pi.smul_apply, smul_eq_mul, tx_zero, mul_lt_mul_iff_right₀ (H.C_pos _),
    rad_smul, abs_of_pos (inv_pos.mpr speed_pos), inv_mul_lt_iff₀ speed_pos]
  exact hr.trans_le (mul_le_mul_of_nonneg_right (H.radius_core_le i le_rfl)
    (pos_of_mul_pos_right ((rad_nonneg _).trans_lt hr) (H.radius_pos _ _).le).le)

/-! ## Panel geometry -/

theorem turn_time_sign (i) (x) : turn i x 0 = sign i * x 0 := by
  rw [turn_time]
  cases i <;> simp [sign]

theorem mem_port (i) (hx : sp x ≠ 0) : x ∈ port i :=
  Or.inl (sp_turn_zero.not.mpr hx)

theorem sp_into_zero : sp (into i u) = 0 ↔ sp u = 0 := by simp [into]

theorem outof_ne (i) (hx : sp x ≠ 0) : sp (outof i x) ≠ 0 := by
  rwa [ne_eq, ← sp_into_zero (i := i), into_outof (mem_port i hx)]

theorem dir_into (i) (u) : dir (sp (into i u)) = dir (sp u) := by
  have e (x) : dir (sp (turn i x)) = dir (sp x) := by
    cases i
    · rfl
    · rw [turn, Mirror.rev, sp_tx, dir_smul (Real.exp_pos _)]
  rw [into, e, sp_ofI, dir_smul (Real.exp_pos _)]

section
variable (S i)

theorem atFrame (t) (h) :
    (S.panel i).atFrame t h = into i ((S.portal i).panel.atFrame t h) := rfl

theorem atFrame_ne (t) (h) : (S.panel i).atFrame t h ≠ 0 := into_ne _ _

theorem radial : (S.panel i).IsRadial := (S.portal i).radial.post (into_spin i)

theorem isOpen_core (y) : IsOpen (S.Core i y) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨hp, h⟩
  have hc : ContinuousAt (fun x => rad (sp (outof i x))) x :=
    (continuous_rad.comp continuous_sp).continuousAt.comp
      (contDiffAt_outof hp).continuousAt
  exact inter_mem ((isOpen_port i).mem_nhds hp) (hc.eventually (gt_mem_nhds h))

end

namespace Dry
variable (H : S.Dry)
include H

section
variable (i)

theorem portal_time (t) (h) : (S.portal i).panel.atFrame t h 0 = t.1 + S.lag i t.2 := by
  rw [Portal.atFrame_zero, H.σ, one_mul]

theorem portal_rad (t) (h) : rad (sp ((S.portal i).panel.atFrame t h)) = S.radius i t.2 :=
  (H.sound i).rad_atFrame t h

theorem D_atFrame (hy : t.2 ≤ -3.7) (h) :
    S.D i *ᵥ (S.panel i).atFrame t h =
      tx (exp (-t.1) * (1 + 1 / t.2)) ((exp (-t.1) / (-t.2)) • SO.ang h) := by
  rw [S.atFrame, into_speed _ (by rw [H.portal_rad]; exact H.radius_core_le _ hy),
    H.portal_time, Portal.sp_atFrame]
  exact H.flat_coords i hy _

theorem atFrame_mid (s h) :
    (S.panel i).atFrame (s, S.p.m i) h =
      tx 0 ((exp (-s) / (S.p.rad i).R (S.p.m i)) • (0.125 : ℝ) • SO.ang h) := by
  rw [S.atFrame, into_rim _ (by simp [H.portal_rad, H.radius_mid]),
    H.portal_time, Portal.sp_atFrame]
  change tx 0 (exp (-(s + _)) • S.radius i (S.p.m i) • _) = _
  rw [H.lag_mid, H.radius_mid, neg_add, ← sub_eq_add_neg, Real.exp_sub,
    Real.exp_log (H.R_pos (H.mid_lt_top i))]

theorem atFrame_le (t h) :
    sign i * (S.panel i).atFrame t h 0 ≤ 0 ↔ t.2 ≤ S.p.m i := by
  rw [← turn_time_sign, S.atFrame, turn_rim_time, (ofI_sign _).1, H.portal_rad,
    ← H.radius_mid i, (H.radius_mono i).le_iff_le]

theorem atFrame_lt (t h) :
    sign i * (S.panel i).atFrame t h 0 < 0 ↔ t.2 < S.p.m i := by
  rw [← turn_time_sign, S.atFrame, turn_rim_time, (ofI_sign _).2, H.portal_rad,
    ← H.radius_mid i, (H.radius_mono i).lt_iff_lt]

theorem sp_ne (t h) : sp ((S.panel i).atFrame t h) ≠ 0 :=
  sp_into_zero.not.mpr ((H.sound i).sp_ne t h)

theorem loc_atFrame (t h) : S.loc i ((S.panel i).atFrame t h) = t := by
  rw [loc, S.atFrame, outof_into, (H.sound i).loc_atFrame]

theorem dir_atFrame (t h) : dir (sp ((S.panel i).atFrame t h)) = SO.ang h := by
  rw [S.atFrame, dir_into, (H.sound i).dir_atFrame]

theorem exists_atFrame (hx : sp x ≠ 0) :
    ∃ h, (S.panel i).atFrame (S.loc i x) h = x := by
  obtain ⟨h, hh⟩ := (H.sound i).exists_atFrame (outof_ne i hx)
  exact ⟨h, by rw [S.atFrame, loc, hh, into_outof (mem_port i hx)]⟩

theorem point_loc (hx : sp x ≠ 0) : (S.panel i).point (S.loc i x) (dir (sp x)) = x := by
  obtain ⟨h, e⟩ := H.exists_atFrame i hx
  have ed := H.dir_atFrame i (S.loc i x) h
  rw [e] at ed
  rw [ed]
  exact e

theorem injective (U) : (S.panel i).InjectiveOn U := by
  intro t v h g ht hv e
  rw [S.atFrame, S.atFrame] at e
  exact (H.sound i).injective U ht hv (into_injective _ e)

theorem domain_iff (U) : x ∈ S.Domain i U ↔ sp x ≠ 0 ∧ (S.loc i x).2 ∈ U := by
  constructor
  · rintro ⟨t, ht, h, rfl⟩
    exact ⟨H.sp_ne _ _ _, by rw [H.loc_atFrame]; exact ht⟩
  · rintro ⟨hx, hy⟩
    exact ⟨_, hy, H.exists_atFrame i hx⟩

theorem atFrame_domain (t h U) : (S.panel i).atFrame t h ∈ S.Domain i U ↔ t.2 ∈ U := by
  rw [H.domain_iff, and_iff_right (H.sp_ne _ _ _), H.loc_atFrame]

theorem atFrame_core (t h y) : (S.panel i).atFrame t h ∈ S.Core i y ↔ t.2 < y := by
  rw [S.atFrame, S.into_core, H.portal_rad, (H.radius_mono i).lt_iff_lt]

theorem core_axis (y) (hx : sp x = 0) : x ∈ S.Core i y ↔ x ∈ port i :=
  ⟨fun h => h.1, fun hp => by
    rw [← into_outof hp] at hx ⊢
    rw [S.into_core, sp_into_zero.mp hx, rad_zero]
    exact H.radius_pos i y⟩

theorem core_domain (y) (hx : sp x ≠ 0) :
    x ∈ S.Core i y ↔ x ∈ S.Domain i (Iio y) := by
  obtain ⟨h, e⟩ := H.exists_atFrame i hx
  rw [← e, H.atFrame_core, H.atFrame_domain, mem_Iio]

end

theorem core_mono (i) : Monotone (S.Core i) := fun _ _ h _ hx =>
  ⟨hx.1, hx.2.trans_le ((H.radius_mono i).monotone h)⟩

theorem cover (hx : x ≠ 0) : ∃ i, x ∈ S.Core i (S.top i) := by
  obtain ⟨i, hp, hr⟩ := own_exists hx
  rw [← H.radius_mid i] at hr
  exact ⟨i, hp, hr.trans_lt (H.radius_mono i (H.mid_lt_top i))⟩

theorem cover_axis (hx : x ≠ 0) (he : sp x = 0) : ∃ i, ∀ y, x ∈ S.Core i y := by
  obtain ⟨i, hi⟩ := H.cover hx
  exact ⟨i, fun _ => (H.core_axis _ _ he).mpr hi.1⟩

/-! Regularity and symmetries -/

theorem regular (hy : t.2 < S.top i) (h) : (S.panel i).RegularAt ∞ t h :=
  (H.reg_portal hy h).post (by simp) (contDiff_into i).contDiffAt (jac_into_det _ _)

theorem regular_one (hy : t.2 < S.top i) (h) : (S.panel i).RegularAt 1 t h :=
  (H.regular hy h).of_le (by simp)

theorem frame (hy : t.2 < S.top i) (h) :
    (S.panel i).frame t h = jacmat (into i) ((S.portal i).panel.atFrame t h) *
      (S.portal i).panel.frame t h :=
  Panel.post_frame ((H.reg_portal hy h).map.differentiableAt (by simp)) (diff_into _ _)

theorem frame_spin (hy : t.2 < S.top i) (g h) :
    (S.panel i).frame t (g * h) = SO.spin g * (S.panel i).frame t h :=
  (S.radial i).frame (H.regular_one hy h) _

theorem similar (i) (t : ℝ × ℝ) (s : ℝ) (h) :
    (S.panel i).atFrame (t.1 + s, t.2) h = exp (-s) • (S.panel i).atFrame t h := by
  rw [S.atFrame, S.atFrame, ← into_shift]
  simp only [Panel.atFrame, Portal.panel_point, H.σ, one_mul, ← tx_add, add_zero,
    add_right_comm t.1 s]

theorem frame_shift (hy : t.2 < S.top i) (s : ℝ) (h) :
    (S.panel i).frame (t.1 + s, t.2) h = exp (-s) • (S.panel i).frame t h := by
  have sh (u : ℝ × ℝ) : u + (s, 0) = (u.1 + s, u.2) := Prod.ext rfl (add_zero _)
  have e := Panel.frame_transform (Q := S.panel i) (R := 1) (v := (s, 0))
    (M := exp (-s) • 1) (H.regular_one hy h)
    (Eventually.of_forall fun _ _ => by
      rw [sh, one_mul, H.similar, Matrix.smul_mulVec, Matrix.one_mulVec])
  rwa [sh, one_mul, smul_mul_assoc, Matrix.one_mul] at e

/-! ## Overlap -/

theorem radius_match (i y) :
    S.radius (!i) (S.p.Y - y) = Mirror.dual (S.radius i y) := by
  rw [← Mirror.radiusAt_clock (H.radius_pos (!i) _)]
  exact congrArg World.radiusAt (H.zoom_match _ _)

theorem rad_across (i t h) :
    rad (sp (across ((S.portal i).panel.atFrame t h))) =
      S.radius (!i) (S.p.Y - t.2) := by
  rw [Mirror.rad_across ((H.sound i).sp_ne _ _), H.portal_rad, H.radius_match]

theorem loc_other_snd (i t h) :
    (S.loc (!i) ((S.panel i).atFrame t h)).2 = S.p.Y - t.2 := by
  rw [S.atFrame, loc, outof_into_other _ ((H.sound i).sp_ne _ _)]
  simp only [Portal.loc, Portal.y, H.rad_across]
  exact H.height_radius (!i) _

theorem domain_other (i t h U) :
    (S.panel i).atFrame t h ∈ S.Domain (!i) U ↔ S.p.Y - t.2 ∈ U := by
  rw [H.domain_iff, and_iff_right (H.sp_ne _ _ _), H.loc_other_snd]

theorem core_other (i t h y) :
    (S.panel i).atFrame t h ∈ S.Core (!i) y ↔ S.p.Y - t.2 < y := by
  rw [H.core_domain _ _ (H.sp_ne _ _ _), H.domain_other, mem_Iio]

theorem bridge_other (i t h) :
    (S.panel i).atFrame t h ∈ S.Core (!i) (S.top (!i)) ↔ S.p.c i < t.2 := by
  rw [H.core_other, S.lt_top_other]

theorem regular_atFrame {n} (hn : 2 ≤ n) (hy : t.2 < S.top i) (h)
    (hs : t.2 = S.p.c i → S.p.Small i n) :
    S.Regular n ((S.panel i).atFrame t h) := by
  refine ⟨hn, S.atFrame_ne _ _ _, fun j hj => ?_⟩
  rcases show j = i ∨ j = (!i) from by cases i <;> cases j <;> decide with rfl | rfl
  · exact hs ((H.atFrame_domain _ _ _ _).mp hj)
  · exact False.elim (((S.lt_top i).mp hy).ne' ((H.domain_other _ _ _ _).mp hj))

section
variable (hl : S.p.c i < t.2) (hy : t.2 < S.top i)
include hl hy

theorem across_match (h) :
    across ((S.portal i).panel.atFrame t h) =
      (S.portal (!i)).panel.atFrame (t.1 - S.p.w i t.2, S.p.Y - t.2) h := by
  rw [← tx_sp (across _), ← tx_sp ((S.portal (!i)).panel.atFrame _ _)]
  congr 1
  · rw [across, tx_zero, H.portal_time, H.portal_time, rI, H.portal_rad]
    change _ - Mirror.shift (S.zoom i t.2) =
      t.1 - S.p.w i t.2 + S.lag (!i) (S.p.Y - t.2)
    rarith [H.lag_match i hl hy]
  · rw [← rad_smul_dir (sp (across _)), H.rad_across, across, sp_tx,
      Mirror.flip, dir_smul (Real.exp_pos _), (H.sound i).dir_atFrame,
      Portal.sp_atFrame]

theorem atFrame_match (h) :
    (S.panel i).atFrame t h =
      (S.panel (!i)).atFrame (t.1 - S.p.w i t.2, S.p.Y - t.2) h := by
  rw [S.atFrame, S.atFrame, ← H.across_match hl hy,
    into_other _ ((H.sound i).sp_ne _ _)]

theorem frame_match (h) :
    (S.panel i).frame t h =
      (S.panel (!i)).frame (t.1 - S.p.w i t.2, S.p.Y - t.2) h * swapFrame (S.q i t.2) := by
  refine Panel.frame_swap (H.regular_one hy h)
    (H.regular_one ((S.lt_top_other i).mpr hl) h)
    ?_ rfl (H.pair.matching _ _ hl hy).dw
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hl),
    continuousAt_snd.eventually (gt_mem_nhds hy)] with u hl hy
  exact H.atFrame_match hl hy

end

end Dry

/-! ## Smooth geometry -/

namespace SoftAt

variable {F : ℝ → Box} {s : ℝ} (H : SoftAt F s)
include H

theorem top (i) : ContDiffAt ℝ ∞ (fun v => (F v).top i) s :=
  ((H.pair.m false).add (H.pair.m true)).sub (H.pair.c _)

theorem D (i) : ContDiffAt ℝ ∞ (fun v => (F v).D i) s := (H.C i).smul contDiffAt_const

theorem portal (hy : t.2 < (F s).top i) (θ) :
    Panel.SmoothAt ∞ (fun v => ((F v).portal i).panel) s t θ :=
  Portal.smoothAt_panel (P := fun v => (F v).portal i)
    (H.σ i) (H.lag i hy) (H.radius i _)

theorem panel (hy : t.2 < (F s).top i) (θ) :
    Panel.SmoothAt ∞ (fun v => (F v).panel i) s t θ :=
  ((contDiff_into i).comp_contDiffAt _ (H.portal hy θ) :)

theorem loc_snd (i) (hx : sp x ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => ((F v.1).loc i v.2).2) (s, x) := by
  have hu := (contDiffAt_outof (mem_port i hx)).comp (s, x) contDiffAt_snd
  have he := outof_ne i hx
  exact (cdComp (contDiffAt_fst.prodMk (cdComp
    (cdComp hu contDiff_sp.contDiffAt) (contDiffAt_rad he)))
    (H.height i (rad_pos_iff.mpr he)) :)

theorem loc (hx : sp x ≠ 0) (hy : ((F s).loc i x).2 < (F s).top i) :
    ContDiffAt ℝ ∞ (fun v => (F v.1).loc i v.2) (s, x) := by
  have hu := (contDiffAt_outof (mem_port i hx)).comp (s, x) contDiffAt_snd
  have he := H.loc_snd i hx
  have ht := cdComp hu (contDiff_apply ℝ ℝ 0).contDiffAt
  exact (((cdComp contDiffAt_fst (H.σ i)).mul ht).sub
    (cdComp (contDiffAt_fst.prodMk he) (H.lag i hy))).prodMk he

end SoftAt

namespace Dry

variable (H : S.Dry)
include H

theorem soft : SoftAt (fun _ => S) 0 where
  pair := H.pair.smooth
  C _ := contDiffAt_const
  height i _ hr := (H.height_cd i hr).comp _ contDiffAt_snd
  radius i _ := (H.radius_cd i _).comp _ contDiffAt_snd
  lag i _ hy := (H.lag_cd i hy).comp _ contDiffAt_snd
  σ _ := contDiffAt_const

theorem loc_snd_cd (i) (hx : sp x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => (S.loc i x).2) x :=
  (H.soft.loc_snd i hx).comp (f := fun x => (0, x)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem loc_cd (hx : sp x ≠ 0) (hy : (S.loc i x).2 < S.top i) :
    ContDiffAt ℝ ∞ (S.loc i) x :=
  (H.soft.loc hx hy).comp (f := fun x => (0, x)) x (contDiffAt_const.prodMk contDiffAt_id)

theorem isOpen_domain (i) {U} (hU : IsOpen U) : IsOpen (S.Domain i U) := by
  refine isOpen_iff_mem_nhds.mpr (fun x hx => ?_)
  obtain ⟨hne, hy⟩ := (H.domain_iff _ _).mp hx
  filter_upwards [continuous_sp.continuousAt.eventually_ne hne,
    (H.loc_snd_cd i hne).continuousAt.eventually (hU.mem_nhds hy)] with y hne hy
  exact (H.domain_iff _ _).mpr ⟨hne, hy⟩

end Dry

end Box

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
