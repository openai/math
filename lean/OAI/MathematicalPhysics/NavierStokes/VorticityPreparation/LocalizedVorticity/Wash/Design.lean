module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Wash.Geometry
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.Definition
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.LimitingProfile
public import OAI.Analysis.VectorCalculus.Basic
public import OAI.Analysis.NormEstimates.Triangle
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Staircase displacement and kick design

In each period, contract by a factor `q` in the whole basin except
for a thin transition near the seams. Even there keep slope at least
`q`. We define the full design (including kick) here.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped FastNormed FastVector Topology ContDiff

namespace VorticityPreparation.LocalizedVorticity.Wash

def wrap (P : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x - Grid.nearest P x)

def band (N : ℝ) : ℝ → ℝ :=
  cutBall 0 (N / 2 - 1 / 8) (N / 2 - 1 / 16)

def displacement (N x : ℝ) : ℝ :=
  (q N - 1) * (x * band N x)

/-- Offset of the tap in axial coordinates. -/
def spot (N : ℝ) (d : Dock) : ℝ :=
  offsetX N d + if d = .rightFace then -(1 / 2) else 1 / 2

def docks : Finset Dock := {.center, .left, .right, .leftFace, .rightFace}

def axialKick (N x : ℝ) : ℝ :=
  chiNorm⁻¹ * ∑ d ∈ docks, chiBump (x - spot N d)

def lastKick (x : ℝ) : ℝ := chiBump (x - 0.01)

def design (N : ℝ) : Cycle.Design where
  pitch := N
  d := wrap N (displacement N)
  a := wrap N (fun x => (q N)⁻¹ ^ 2 * axialKick N x)
  b := wrap (4 * N) chiBump
  c := wrap (4 * N) lastKick

/-! ## Wrapping cores -/

/-- Core supported just inside a fundamental cell. -/
structure Wraps (P : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < P
  inside {x} : f x ≠ 0 → |x| ≤ P / 2 - 1 / 16

namespace Wraps
variable {P x a : ℝ} {f : ℝ → ℝ}

theorem eq (h : Wraps P f) (ha : Grid P a) (hx : |x - a| < P / 2 + 1 / 16) :
    wrap P f x = f (x - a) := by
  let b := Grid.nearest P x
  change f (x - b) = _
  by_cases he : a = b
  · rw [he]
  have hb : Grid P b := Grid.near_grid ..
  have sep : P ≤ |x - a| + |x - b| := by
    have t := abs_sub_le a x b
    rw [abs_sub_comm a x] at t
    exact (ha.gap hb he).trans t
  have hx' : |x - b| ≤ P / 2 := Grid.near h.pos x
  have fa : f (x - a) = 0 := not_not.mp fun hn => by
    tiny_linarith (α := ℝ) only [sep, hx', h.inside hn]
  have fb : f (x - b) = 0 := not_not.mp fun hn => by
    tiny_linarith (α := ℝ) only [sep, hx, h.inside hn]
  rw [fa, fb]

theorem local_eq (h : Wraps P f) (ha : Grid P a) (hx : |x - a| ≤ P / 2) :
    wrap P f =ᶠ[𝓝 x] (fun y => f (y - a)) := by
  filter_upwards [(continuous_id'.sub continuous_const).abs.continuousAt
    (gt_mem_nhds (show |x - a| < P / 2 + 1 / 16 by tiny_linarith only [hx]))]
    with y hy
  exact h.eq ha hy

theorem periodic (h : Wraps P f) : Function.Periodic (wrap P f) P := by
  intro x
  let a := Grid.nearest P x
  have ha : Grid P a := Grid.near_grid ..
  have hx : |x - a| ≤ P / 2 := Grid.near h.pos x
  rw [h.eq (ha.add (Grid.one P)) (by rw [add_sub_add_right_eq_sub]; tiny_linarith only [hx]),
    add_sub_add_right_eq_sub]
  rfl

end Wraps

theorem jet_sub_const {k : ℕ} {σ r B x a : ℝ} {f : ℝ → ℝ}
    (hf : JetBoundAt k σ r f (x - a) B) :
    JetBoundAt k σ r (fun y => f (y - a)) x B := by
  simp only [sub_eq_neg_add] at hf ⊢
  exact hf.shift

theorem Wraps.jet {P : ℝ} {f : ℝ → ℝ} (h : Wraps P f)
    {k : ℕ} {σ r B : ℝ}
    (hf : ∀ x, |x| ≤ P / 2 → JetBoundAt k σ r f x B) (x : ℝ) :
    JetBoundAt k σ r (wrap P f) x B :=
  (jet_sub_const (hf _ (Grid.near h.pos x))).congr
    (h.local_eq (Grid.near_grid ..) (Grid.near h.pos x))

/-! ## Displacement cost -/

variable (N : ℝ) [Big N]

private theorem band_radius : 0 ≤ N / 2 - 1 / 8 := by tiny_linarith only [large N]

omit [Big N] in
private theorem band_gap : N / 2 - 1 / 8 < N / 2 - 1 / 16 := by tiny_linarith only

theorem wraps_disp : Wraps N (displacement N) := by
  refine ⟨pos N, fun {x} hx => le_of_not_gt (fun hlo => hx ?_)⟩
  rw [displacement, band, cutBall_zero (band_radius N) (band_gap N)
    (by rw [dist_zero_right]; exact hlo.le), mul_zero, mul_zero]

private theorem qsmall : 0 < q N ∧ q N ≤ 1 :=
  ⟨by pay [big N], by pay [big N]⟩

private theorem delta : ‖q N - 1‖ ≤ 1 :=
  abs_le.mpr (by constructor <;> tiny_linarith only [qsmall N])

private theorem jet_d (k : ℕ) (x : ℝ) :
    JetBoundAt k 2 N⁻¹ (design N).d x (N ^ 2) := by
  refine (wraps_disp N).jet (fun y hy => ?_) x
  have hj : JetBoundAt k 2 N⁻¹ (band N) y 36 := by
    refine (jetAt_cutBall (band_radius N) (band_gap N)).shrink ?_
    rw [show N / 2 - 1 / 16 - (N / 2 - 1 / 8) = 1 / 16 by tiny_linarith only]
    pay [big N]
  refine ((JetBoundAt.id.mul hj).const_smul (q N - 1)).weaken ?_
  pay [big N, hy, delta N]

theorem cost_d : Cycle.Cost (N ^ (1000000 : ℝ)) (design N).d :=
  fun k x => ((jet_d N k x).shrink (by pay [big N])).weaken (by pay [big N])

theorem smooth_d : ContDiff ℝ ∞ (design N).d := (cost_d N).sm

private theorem deriv_le (x : ℝ) : ‖deriv (design N).d x‖ ≤ N ^ 3 := by
  rw [norm_deriv_eq_norm_fderiv]
  exact ((jet_d N 1 x).fderiv_le (by pay [big N]) le_rfl).trans (by pay [big N])

/-! ## Monotonicity -/

private theorem band_anti {x y : ℝ} (h : |x| ≤ |y|) :
    band N y ≤ band N x := by
  apply Real.smoothTransition.monotone
  have hn : ‖x - 0‖ ≤ ‖y - 0‖ := by rw [sub_zero, sub_zero]; exact h
  have hp := band_radius N
  apply div_le_div_of_nonneg_right
  · gcongr
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hp (band_gap N).le 2)

private theorem outer_mono : Monotone (fun x => x * (1 - band N x)) := by
  intro x y h
  have hn (z) : 0 ≤ 1 - band N z := sub_nonneg.mpr cutBall_le_one
  rcases le_total y 0 with hy | hy
  · refine mul_le_mul_of_nonpos_of_nonneg h
      (sub_le_sub_left (band_anti N ?_) _) hy (hn x)
    rw [abs_of_nonpos hy, abs_of_nonpos (h.trans hy)]
    exact neg_le_neg h
  rcases le_total x 0 with hx | hx
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hx (hn x)) (mul_nonneg hy (hn y))
  · refine mul_le_mul h (sub_le_sub_left (band_anti N ?_) _) (hn x) hy
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact h

private theorem has_deriv_d (x) :
    HasDerivAt (design N).d (deriv (design N).d x) x :=
  ((smooth_d N).differentiable (by simp) x).hasDerivAt

private theorem deriv_lower (x : ℝ) : q N - 1 ≤ deriv (design N).d x := by
  let a := Grid.nearest N x
  let F y := (1 - q N) * ((y - a) * (1 - band N (y - a)))
  have mono : Monotone F :=
    fun _ _ h => mul_le_mul_of_nonneg_left (outer_mono N (sub_le_sub_right h _))
      (sub_nonneg.mpr (qsmall N).2)
  have he : F =ᶠ[𝓝 x] fun y => (1 - q N) * (y - a) + (design N).d y := by
    have loc := (wraps_disp N).local_eq (Grid.near_grid ..) (Grid.near (pos N) x)
    filter_upwards [loc] with y hy
    change (design N).d y = displacement N (y - a) at hy
    unfold F
    rw [hy, displacement, mul_sub (y - a), mul_one, mul_sub (1 - q N),
      show q N - 1 = -(1 - q N) by tiny_linarith only, neg_mul, sub_eq_add_neg]
  have hf := ((((hasDerivAt_id' x).sub_const a).const_mul (1 - q N)).add
    (has_deriv_d N x)).congr_of_eventuallyEq he
  have := mono.deriv_nonneg (x := x)
  rw [hf.deriv, mul_one] at this
  tiny_linarith only [this]

/-! ## Map and slope -/

abbrev ramp (N : ℝ) := (design N).map
abbrev slope (N : ℝ) := (design N).slope
abbrev path (N : ℝ) := (design N).path

theorem has_deriv (r x) : HasDerivAt (ramp N r) (slope N r x) x :=
  (hasDerivAt_id' x).add ((has_deriv_d N x).const_mul r)

theorem cont_ramp (r) : Continuous (ramp N r) :=
  continuous_iff_continuousAt.mpr fun _ => (has_deriv N r _).continuousAt

theorem cont_slope (r) : Continuous (slope N r) :=
  continuous_const.add (continuous_const.mul ((smooth_d N).continuous_deriv (by simp)))

variable {r : ℝ}

theorem slope_lower (hr : r ∈ Icc 0 1) (x) : q N ≤ slope N r x := by
  have h := mul_le_mul_of_nonneg_left (deriv_lower N x) hr.1
  have k := mul_le_mul_of_nonpos_right hr.2 (sub_nonpos.mpr (qsmall N).2)
  change _ ≤ 1 + r * deriv (design N).d x
  tiny_linarith only [h, k]

theorem slope_pos (hr : r ∈ Icc 0 1) (x) : 0 < slope N r x :=
  (qsmall N).1.trans_le (slope_lower N hr x)

theorem slope_le (hr : r ∈ Icc 0 1) (x) : slope N r x ≤ N ^ 5 := by
  change 1 + r * deriv (design N).d x ≤ _
  pay [big N, hr.1, hr.2, deriv_le N x]

theorem strict_mono (hr : r ∈ Icc 0 1) : StrictMono (ramp N r) :=
  strictMono_of_deriv_pos fun x =>
    (has_deriv N r x).deriv.symm ▸ slope_pos N hr x

theorem ramp_disp (hr : r ∈ Icc 0 1) (x) : |ramp N r x - x| ≤ N := by
  let z := x - Grid.nearest N x
  change |x + r * displacement N z - x| ≤ _
  rw [add_sub_cancel_left, displacement]
  have hz : |z| ≤ N / 2 := Grid.near (pos N) x
  have hb : 0 ≤ band N z ∧ band N z ≤ 1 := ⟨cutBall_nonneg, cutBall_le_one⟩
  pay [big N, hr.1, hr.2, hz, hb, delta N]

theorem cont_path (r) : Continuous (path N r) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (cont_ramp N r).comp (PiLp.continuous_apply 2 _ i))

theorem path_disp (hr : r ∈ Icc 0 1) (x) : ‖path N r x - x‖ ≤ 3 * N :=
  norm_le_three_mul N fun i => ramp_disp N hr (x i)

/-! ## Contraction in the basin -/

variable {N}

section
variable {a x : ℝ}

private theorem ramp_core (ha : Grid N a) (hx : |x - a| < N / 2 - 1 / 8) :
    ramp N 1 x = q N * (x - a) + a := by
  change x + 1 * wrap N (displacement N) x = _
  rw [one_mul, (wraps_disp N).eq ha (by tiny_linarith only [hx]),
    displacement, band, cutBall_one (band_gap N) (by rw [dist_zero_right]; exact hx.le),
    mul_one, sub_mul]
  tiny_linarith only

theorem slope_core (ha : Grid N a) (hx : |x - a| ≤ N / 2 - 1 / 4) :
    slope N 1 x = q N := by
  have he : ramp N 1 =ᶠ[𝓝 x] fun y => q N * (y - a) + a := by
    filter_upwards [(continuous_id'.sub continuous_const).abs.continuousAt
      (gt_mem_nhds (show |x - a| < N / 2 - 1 / 8 by tiny_linarith only [hx]))]
      with y hy
    exact ramp_core ha hy
  have hd := (((hasDerivAt_id' x).sub_const a).const_mul (q N)).add_const a
  rw [mul_one] at hd
  exact (has_deriv N 1 x).unique (hd.congr_of_eventuallyEq he)

theorem ramp_near (ha : Grid N a) (hx : |x - a| ≤ N / 2 - 1 / 4) :
    |ramp N 1 x - a| ≤ N ^ (-999 : ℝ) := by
  rw [ramp_core ha (by tiny_linarith only [hx]), add_sub_cancel_right]
  have : |x - a| ≤ N := by tiny_linarith only [hx, pos N]
  pay [big N, this]

private theorem preimage_cube (ha : Grid N a)
    (hx : |ramp N 1 x - a| ≤ 7 * N / 8) :
    |x - a| ≤ 3 * N / 4 := by
  have hsm : N ^ (-999 : ℝ) ≤ N / 8 := by pay [big N]
  have hmono := strict_mono N (r := 1) ⟨zero_le_one, le_rfl⟩
  apply abs_le.mpr
  constructor
  · have h := ramp_near (x := a - 3 * N / 4) (ha.sub (Grid.one N))
      (abs_le.mpr (by constructor <;> tiny_linarith only [large N]))
    have : a - 3 * N / 4 ≤ x := hmono.le_iff_le.mp
      (by tiny_linarith only [abs_le.mp hx, abs_le.mp h, hsm])
    tiny_linarith only [this]
  · have h := ramp_near (x := a + 3 * N / 4) (ha.add (Grid.one N))
      (abs_le.mpr (by constructor <;> tiny_linarith only [large N]))
    have : x ≤ a + 3 * N / 4 := hmono.le_iff_le.mp
      (by tiny_linarith only [abs_le.mp hx, abs_le.mp h, hsm])
    tiny_linarith only [this]

end

def Basin (N : ℝ) (v : R3) : Set R3 := {x | ∀ i, |x i - v i| ≤ N / 2 - 1 / 4}

variable {v x y : R3}

theorem basin_cube (hx : x ∈ Basin N v) : x ∈ Cube N v := fun i => by
  tiny_linarith only [hx i, pos N]

theorem basin_of_norm (hx : ‖x - v‖ ≤ N / 3) : x ∈ Basin N v := fun i => by
  tiny_linarith only [coord x v i, hx, large N]

theorem path_near (hv : LatticePoint N v) (hx : x ∈ Basin N v) :
    ‖path N 1 x - v‖ ≤ N ^ (-998 : ℝ) :=
  (norm_le_three_mul _ fun i => ramp_near (hv.grid i) (hx i)).trans (by pay [big N])

/-- Predecessor set including a margin for kernel replacement. -/
def pre (N r : ℝ) (y : R3) : Set R3 :=
  {x | ‖y - path N r x‖ ≤ D N}

theorem pre_disp (hr : r ∈ Icc 0 1) (hx : x ∈ pre N r y) :
    ‖x - y‖ ≤ 4 * N := by
  change ‖y - path N r x‖ ≤ _ at hx
  rw [norm_sub_rev]
  refine err_via (path N r x) ?_
  tiny_linarith only [hx, path_disp N hr x, Dsmall N, pos N]

theorem pre_cube (hv : LatticePoint N v) (hy : y ∈ Cube N v) (hx : x ∈ pre N 1 y) :
    x ∈ Cube N v := by
  intro i
  apply preimage_cube (hv.grid i)
  change |(path N 1 x) i - v i| ≤ _
  refine (abs_sub_le _ (y i) _).trans ?_
  rw [abs_sub_comm ((path N 1 x) i)]
  have h := (coord y (path N 1 x) i).trans hx
  tiny_linarith only [h, hy i, Dsmall N, pos N]

theorem pre_basin (hv : LatticePoint N v) (hx : x ∈ Basin N v)
    (hy : ‖y - v‖ ≤ D N / 4) : x ∈ pre N 1 y := by
  refine err_via v ?_
  rw [norm_sub_rev v]
  pay [big N, hy, path_near hv hx]

theorem pre_outer (hv : LatticePoint N v) (hy : 4 * D N ≤ ‖y - v‖) (hx : x ∈ pre N 1 y) :
    4 * D N ≤ ‖x - v‖ := by
  by_contra! hn
  have h := path_near hv (basin_of_norm (x := x) (by pay [big N, hn]))
  change ‖y - path N 1 x‖ ≤ _ at hx
  pay [big N, hy, h, hx, norm_sub_le_norm_sub_add_norm_sub y (path N 1 x) v]

end VorticityPreparation.LocalizedVorticity.Wash

/-!
## Kick design

Each active basin carries a density `rho`, with one copy (or reflection)
of `chi` for each non-erasure dock. The cycle design coefficient `kick`
is supported in these basins, and in the full-motion target it combines
with transverse slopes to give `rho` on each basin.
-/

namespace VorticityPreparation.LocalizedVorticity.Wash

open Classical in
def rho (N : ℝ) (v x : R3) : ℝ :=
  if WashSink N v then
    axialKick N (x 0 - v 0) * chiBump (x 1 - v 1) * lastKick (x 2 - v 2)
  else 0

variable {d : Dock}

theorem mem_docks : d ∈ docks ↔ d ≠ .erase := by cases d <;> decide

/-! ## Supports -/

private theorem spot_bound (N : ℝ) [Big N] (d : Dock) :
    |spot N d| ≤ N / 2 - 1 / 2 := by
  unfold spot
  split
  · next h =>
      rw [h, offsetX]
      exact abs_le.mpr (by constructor <;> tiny_linarith only [large N])
  · next h =>
      exact abs_le.mpr (by
        constructor <;> tiny_linarith only [offsetX_lower N d, offsetX_upper N h, large N])

private theorem bump_support {x} (h : chiBump x ≠ 0) : |x| ≤ 1 / 4 :=
  (chiBump_support h).le.trans (by pay)

private theorem axial_support (N : ℝ) [Big N] {x} (h : axialKick N x ≠ 0) :
    |x| ≤ N / 2 - 1 / 4 := by
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  exact abs_le.mpr (by
    constructor <;> tiny_linarith only [abs_le.mp (bump_support hd),
      abs_le.mp (spot_bound N d)])

private theorem last_support {x} (h : lastKick x ≠ 0) : |x| ≤ 1 := by
  have hx := abs_le.mp (bump_support h)
  have : (0 : ℝ) ≤ 0.01 ∧ (0.01 : ℝ) ≤ 1 / 4 := ⟨by pay, by pay⟩
  exact abs_le.mpr (by constructor <;> tiny_linarith only [hx, this])

variable (N : ℝ) [Big N]

private theorem wraps_axial : Wraps N (fun x => (q N)⁻¹ ^ 2 * axialKick N x) :=
  ⟨pos N, fun h => (axial_support N (right_ne_zero_of_mul h)).trans (by tiny_linarith only)⟩

private theorem wraps_bump : Wraps (4 * N) chiBump :=
  ⟨by pay [pos N], fun h => (bump_support h).trans (by tiny_linarith only [large N])⟩

private theorem wraps_last : Wraps (4 * N) lastKick :=
  ⟨by pay [pos N], fun h => (last_support h).trans (by tiny_linarith only [large N])⟩

/-! ## Costs -/

open Filter
open scoped Topology

private theorem jet_bump (k : ℕ) (x : ℝ) :
    JetBoundAt k 2 ((N ^ (1000000 : ℝ))⁻¹) chiBump x 2 := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have hj : JetBoundAt k 2 1 (fun y => 1 - (1000 * y) ^ 2) x N :=
      ((JetBoundAt.const (1 : ℝ)).sub ((JetBoundAt.id.const_smul (1000 : ℝ)).pow 2)).weaken
        (by pay [big N, hx])
    refine (jetAt_glue _).comp' hj.smooth ?_
    rw [← mul_one ((N ^ (1000000 : ℝ))⁻¹)]
    exact (jetSeminorm_shrink (by pay [big N]) (by pay [big N])).trans (by pay [big N, hj.hle])
  · have he : chiBump =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt (lt_mem_nhds hx)] with y hy
      exact not_not.mp fun hn => hy.not_ge ((bump_support hn).trans (by pay))
    exact (JetBoundAt.zero.congr he).weaken (by pay)

private theorem jet_axial (k : ℕ) (x : ℝ) :
    JetBoundAt k 2 ((N ^ (1000000 : ℝ))⁻¹) (axialKick N) x (N ^ 2) := by
  have h (d) : JetBoundAt k 2 ((N ^ (1000000 : ℝ))⁻¹) (fun y => chiBump (y - spot N d)) x 2 :=
    jet_sub_const (jet_bump N k _)
  refine ((JetBoundAt.sum (s := docks) (fun d _ => h d)).const_smul chiNorm⁻¹).weaken ?_
  rw [Finset.sum_const, show docks.card = 5 by decide, nsmul_eq_mul]
  pay [big N, Big.chi (N := N)]

theorem design_ok : Cycle.DesignOK N (design N) where
  pitch_pos := show 1 ≤ N by pay [big N]
  pitch_le := show N ≤ N ^ 3 by pay [big N]
  slope x := le_trans (by pay [big N]) (slope_lower N ⟨zero_le_one, le_rfl⟩ x)
  d_per := (wraps_disp N).periodic
  a_per := (wraps_axial N).periodic
  b_per := (wraps_bump N).periodic
  c_per := (wraps_last N).periodic
  d_cost := cost_d N
  a_cost k x := (wraps_axial N).jet (fun y _ =>
    ((jet_axial N k y).const_smul ((q N)⁻¹ ^ 2)).weaken (by pay [big N])) x
  b_cost k x := (wraps_bump N).jet (fun y _ =>
    (jet_bump N k y).weaken (by pay [big N])) x
  c_cost k x := (wraps_last N).jet (fun _ _ =>
    (jet_sub_const (jet_bump N k _)).weaken (by pay [big N])) x

/-! ## Density -/

theorem cont_rho (v : R3) : Continuous (rho N v) := by
  have ha : Continuous (axialKick N) :=
    continuous_iff_continuousAt.mpr fun _ => (jet_axial N 0 _).smooth.continuousAt
  have hb := contDiff_chiBump.continuous
  unfold rho lastKick
  split
  · fun_prop
  · exact continuous_const

theorem rho_bound (v x) : ‖rho N v x‖ ≤ N ^ 3 := by
  unfold rho lastKick
  split
  · pay [big N, (jet_axial N 0 (x 0 - v 0)).norm_le, (jet_bump N 0 (x 1 - v 1)).norm_le,
      (jet_bump N 0 (x 2 - v 2 - 0.01)).norm_le]
  · rw [norm_zero]
    pay [big N]

variable {N} {v x : R3}

omit [Big N] in
theorem rho_inactive (h : ¬ WashSink N v) (x) : rho N v x = 0 := by
  rw [rho, ite_eq_right h]

omit [Big N] in
theorem rho_sink (h : rho N v x ≠ 0) : WashSink N v :=
  not_not.mp fun hn => h (rho_inactive hn x)

theorem rho_basin (h : rho N v x ≠ 0) : x ∈ Basin N v := by
  rw [rho, ite_eq_left (rho_sink h), mul_ne_zero_iff, mul_ne_zero_iff] at h
  intro i
  fin_cases i
  · exact axial_support N h.1.1
  · exact (bump_support h.1.2).trans (by tiny_linarith only [large N])
  · exact (last_support h.2).trans (by tiny_linarith only [large N])

private theorem kick_cell (hv : WashSink N v)
    (h₀ : |x 0 - v 0| ≤ N / 2) (h₁ : |x 1 - v 1| ≤ 4 * N / 2) (h₂ : |x 2 - v 2| ≤ 4 * N / 2) :
    (design N).kick x = (q N)⁻¹ ^ 2 * rho N v x := by
  have ha : (design N).a (x 0) = (q N)⁻¹ ^ 2 * axialKick N (x 0 - v 0) :=
    (wraps_axial N).eq (hv.grid _) (by tiny_linarith only [h₀])
  have hb : (design N).b (x 1) = chiBump (x 1 - v 1) :=
    (wraps_bump N).eq (hv.transverse 1 (by decide)) (by tiny_linarith only [h₁])
  have hc : (design N).c (x 2) = lastKick (x 2 - v 2) :=
    (wraps_last N).eq (hv.transverse 2 (by decide)) (by tiny_linarith only [h₂])
  rw [Cycle.Design.kick, ha, hb, hc, rho, ite_eq_left hv, mul_assoc ((q N)⁻¹ ^ 2),
    mul_assoc ((q N)⁻¹ ^ 2)]

theorem kick_sink (h : (design N).kick x ≠ 0) : ∃ v, rho N v x ≠ 0 := by
  let v := !₂[Grid.nearest N (x 0), Grid.nearest (4 * N) (x 1), Grid.nearest (4 * N) (x 2)]
  have tr i (hi : i ≠ 0) : Grid (4 * N) (v i) := by
    fin_cases i
    · contradiction
    · exact Grid.near_grid ..
    · exact Grid.near_grid ..
  have hv : WashSink N v := by
    refine ⟨⟨fun i => ?_⟩, tr⟩
    rcases eq_or_ne i 0 with rfl | hi
    · exact Grid.near_grid ..
    · exact (tr i hi).half.of_double
  have hp : 0 < 4 * N := by pay [pos N]
  rw [kick_cell (x := x) hv (Grid.near (pos N) _) (Grid.near hp _) (Grid.near hp _)] at h
  exact ⟨v, right_ne_zero_of_mul h⟩

theorem kick_rho (h : rho N v x ≠ 0) :
    slope N 1 (x 1) * slope N 1 (x 2) * (design N).kick x = rho N v x := by
  have hv := rho_sink h
  have hx := rho_basin h
  have hs (i) := slope_core (hv.grid i) (hx i)
  rw [hs, hs, kick_cell (x := x) hv (by tiny_linarith only [hx 0])
    (by tiny_linarith only [hx 1, pos N]) (by tiny_linarith only [hx 2, pos N]), ← mul_assoc]
  rw [show q N * q N * (q N)⁻¹ ^ 2 = 1 by pay [big N], one_mul]

theorem kick_local {y : R3} (hv : LatticePoint N v) (hy : y ∈ Cube N v)
    (hx : x ∈ pre N 1 y) :
    slope N 1 (x 1) * slope N 1 (x 2) * (design N).kick x = rho N v x := by
  by_cases h : (design N).kick x = 0
  · by_cases hr : rho N v x = 0
    · rw [h, mul_zero, hr]
    · exact kick_rho hr
  obtain ⟨w, hr⟩ := kick_sink h
  have hw := (rho_sink hr).toLatticePoint
  have e : w = v := by
    apply cube_eq hv hw hy
    change ‖y - path N 1 x‖ ≤ _ at hx
    refine err_via (path N 1 x) ?_
    pay [big N, hx, path_near hw (rho_basin hr)]
  rw [← e]
  exact kick_rho hr

/-! ## Near a dock -/

private theorem offsetX_gap_abs {b : Dock} (hb : b ≠ .erase) (hd : d ≠ .erase) (hne : b ≠ d) :
    N / 10 ≤ |offsetX N b - offsetX N d| := by
  have h := offset_gap (N := N) hb hd hne
  rw [offset_vec N hb, offset_vec N hd, ← sub_smul, norm_smul, norm_unitVec, mul_one] at h
  exact h

private theorem axial_dock (hd : d ≠ .erase) {z : ℝ} (hz : |z| ≤ N / 16) :
    axialKick N (offsetX N d + z) = chiNorm⁻¹ *
      chiBump ((if d = .rightFace then -z else z) - 0.5) := by
  have spot_diff (b) : |spot N b - offsetX N b| ≤ 1 / 2 := by
    unfold spot
    split <;> exact abs_le.mpr (by constructor <;> tiny_linarith only)
  have others (b) (hb : b ∈ docks) (hne : b ≠ d) :
      chiBump (offsetX N d + z - spot N b) = 0 := by
    by_contra hn
    have hgap := offsetX_gap_abs (N := N) (mem_docks.mp hb) hd hne
    have : |offsetX N b - offsetX N d| < N / 10 :=
      abs_lt.mpr (by
        constructor <;> tiny_linarith only [abs_le.mp hz, abs_le.mp (spot_diff b),
          abs_le.mp (bump_support hn), large N])
    exact hgap.not_gt this
  rw [axialKick, Finset.sum_eq_single_of_mem d (mem_docks.mpr hd) others, spot,
    show (0.5 : ℝ) = 1 / 2 by norm_num, add_sub_add_left_eq_sub]
  split
  · rw [show -z - 1 / 2 = -(z - -(1 / 2)) by tiny_linarith only,
      chiBump, chiBump, mul_neg, neg_sq]
  · rfl

theorem rho_dock (hv : WashSink N v) (hd : d ≠ .erase) (hx : ‖x‖ ≤ N / 16) :
    rho N v (v + d.offset N + x) =
      chi (if d = .rightFace then Dock.flipX x else x) := by
  have e (i : Fin 3) : (v + d.offset N + x) i - v i = d.offset N i + x i := by
    rw [PiLp.add_apply, PiLp.add_apply]
    tiny_linarith only
  rw [rho, ite_eq_left hv, e, e, e, offset_ax N hd, offset_tr N hd (by decide : (1 : Fin 3) ≠ 0),
    offset_tr N hd (by decide : (2 : Fin 3) ≠ 0), zero_add, zero_add,
    axial_dock hd ((PiLp.norm_apply_le x 0).trans hx), mul_assoc chiNorm⁻¹, mul_assoc chiNorm⁻¹,
    chi, div_eq_inv_mul]
  split <;> rfl

/-! ## Taps: integrate the density against the second component -/

open _root_.MeasureTheory
open scoped ComplexConjugate

def taps (N : ℝ) (v : R3) (W : R3 → C3) : ℂ :=
  ∫ x, rho N v x • W x 1

theorem rho_compact (N : ℝ) [Big N] (v : R3) : HasCompactSupport (rho N v) :=
  .of_support_subset_isCompact (isCompact_closedBall v (3 * N)) fun _ hx =>
    Metric.mem_closedBall.mpr ((dist_eq_norm_sub ..).trans_le
      (cube_norm (basin_cube (rho_basin hx))))

variable (N) (v) {W X : R3 → C3}

theorem taps_integrable (h : Continuous W) :
    Integrable (fun x => rho N v x • W x 1) :=
  ((cont_rho N v).smul ((PiLp.continuous_apply _ _ 1).comp h)).integrable_of_hasCompactSupport
    (rho_compact N v).smul_right

theorem taps_sub (h : Continuous W) (g : Continuous X) :
    taps N v (W - X) = taps N v W - taps N v X := by
  simp only [taps, Pi.sub_apply, PiLp.sub_apply, smul_sub]
  exact integral_sub (taps_integrable N v h) (taps_integrable N v g)

section
omit [Big N]

theorem taps_smul (c : ℂ) (W) :
    taps N v (c • W) = c * taps N v W := by
  rw [taps, taps, ← smul_eq_mul, ← integral_smul]
  exact integral_congr_ae (.of_forall fun x => smul_comm (rho N v x) c (W x 1))

variable {N v}
theorem taps_inactive (h : ¬ WashSink N v) (W) : taps N v W = 0 := by
  simp [taps, rho_inactive h]

end

theorem taps_le {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ Cube N v, ‖W x‖ ≤ B) :
    ‖taps N v W‖ ≤ N ^ 13 * B := by
  refine (integral_ball N v (N ^ 3 * B) (by pay [big N, hB]) ?_).trans (by pay [big N, hB])
  intro x hx
  have hc := basin_cube (rho_basin (left_ne_zero_of_smul hx))
  rw [norm_smul]
  exact ⟨(cube_norm hc).trans (by pay [big N]),
    mul_le_mul (rho_bound N v x) ((PiLp.norm_apply_le _ _).trans (h x hc))
      (norm_nonneg _) (by pay [big N])⟩

private theorem dock_integral (d : Dock) (W : R3 → C3) :
    (∫ x, chi (if d = .rightFace then Dock.flipX x else x) • W x 1) = d.tap W := by
  unfold Dock.tap readChi
  split
  · rw [← Dock.flipEquiv.measurePreserving.integral_comp
      Dock.flipEquiv.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change chi (Dock.flipX (Dock.flipX x)) • W (Dock.flipX x) 1 = _
    rw [Dock.flipX_flipX, Complex.real_smul]
    rfl
  · exact integral_congr_ae (.of_forall fun _ => Complex.real_smul)

variable {N v}

theorem taps_dock (hv : WashSink N v) (hd : d ≠ .erase)
    (hsupp : ∀ x, N / 16 < ‖x‖ → W x = 0) :
    taps N v (fun y => W (y - (v + d.offset N))) = d.tap W := by
  rw [← dock_integral, taps, ← integral_add_left_eq_self _ (v + d.offset N)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  beta_reduce
  rw [add_sub_cancel_left]
  rcases le_or_gt ‖x‖ (N / 16) with hx | hx
  · rw [rho_dock hv hd hx]
  · rw [hsupp x hx, PiLp.zero_apply, smul_zero, smul_zero]

end VorticityPreparation.LocalizedVorticity.Wash

end

end OAI.MathematicalPhysics.NavierStokes
