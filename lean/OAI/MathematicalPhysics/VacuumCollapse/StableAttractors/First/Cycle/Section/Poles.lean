module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section.Console
import Mathlib.Analysis.ODE.ExistUnique
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthScreen

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section

set_option autoImplicit false

/-!
# Pole readings and dynamics

At both inner horizon poles we read the angular velocity (detecting
equilibrium), its two-by-two derivative, and the rate test (detecting
frequency growth at equilibrium). We slightly adjust one entry of
the derivative to capture the spin rate exactly.

From prescriptions as in Studio we get exact poles, hyperbolicity
with the desired exponents and lines, and the required frequencies
and spin (`Tuned.settings`). Also sufficiency of a Lyapunov condition
for north-south dynamics (`Tuned.ns`).

This file works at a fixed CSS metric. Perturbation theory for these
settings is in Static.
-/

open scoped Accelerate FastAdditive
open Drive Cyl Filter Topology

@[expose] public section

/-! ## Reading -/
abbrev pole (b : Bool) : X 3 := stereoPole b
abbrev Y : X 3 := axis _ (0:Fin 2).succ
abbrev Z : X 3 := axis _ (1:Fin 2).succ
abbrev ribbon (g : Met) (b : Bool) : Mat 3 :=
  gram .inner g (shape g .inner) (pole b)

def shear (M : Mat 3) := M.bil Y Z / M.bil Y Y

def ratio (M : Mat 3) :=
  let V := Z - shear M • Y
  Real.sqrt (M.bil V V / M.bil Y Y)

/-- If the first basis vector `Y` is an eigenvector for `N`, make its
upper-right entry the one read in an oriented orthonormal frame (for
the metric given by the ribbon, i.e. Gram matrix).

Indeed, set `W = Z - shear • Y` to make an orthogonal basis.
Then `N W = N₁₁ • W + (N₀₁ + (N₁₁ - N₀₀)*shear) • Y` in row,column notation.
Divide the latter coefficient by the length ratio |W|/|Y| when normalizing. -/
def adjust (M : Mat 3) (N : Fin 2 → X 2) : Fin 2 → X 2 :=
  let u := (N 1 0 + (N 1 1 - N 0 0) * shear M) / ratio M
  ![N 0, ![u, N 1 1]]

def initial (g : Met) := reply (fun s => display s g)

/-- Pole readings, with the gradient component adjusted. Thus at an
equilibrium pole it's easy to prescribe eigenvalues of the generator
flow together with its skew part. -/
def reading (g : Met) : Notes := fun b =>
  let v := initial g b
  (v.1, v.2.1, adjust (ribbon g b) v.2.2)

theorem pole_mem (b : Bool) : pole b ∈ shell 3 := by simp [pole]
theorem pole_ne (b : Bool) : pole b ≠ 0 := ne_zero_of_mem_shell (pole_mem b)
theorem pole_ang (b : Bool) : ang (pole b) = pole b := ang_of_mem (pole_mem b)

variable {b : Bool} {v : X 3}

theorem tangent_pole : ang (pole b) ⬝ᵥ v = 0 ↔ v 0 = 0 := by
  rw [pole_ang, dotProduct_comm, dot_stereoPole]
  cases b <;> simp

theorem y0 : Y 0 = 0 := by rfl
theorem z0 : Z 0 = 0 := by rfl
theorem yne : Y ≠ 0 := fun e => one_ne_zero (congrFun e 1 : (1:ℝ) = 0)

structure Firm (M : Mat 3) : Prop where
  yy : 0 < M.bil Y Y
  zz (c : ℝ) : 0 < M.bil (Z - c • Y) (Z - c • Y)

variable {M : Mat 3}

theorem Firm.ratio_pos (f : Firm M) : 0 < ratio M :=
  Real.sqrt_pos.mpr (div_pos (f.zz _) f.yy)

variable [Cut] {g : Met}

omit [Cut] in
theorem ribbon_bil (hb : Bool) (v w : X 3) (hv : v 0 = 0) :
    (ribbon g hb).bil v w =
      (g (loc g .inner (pole hb))).bil
        (span g .inner (pole hb) v) (span g .inner (pole hb) w) := by
  rw [ribbon, gram_bil, tangent_pole.mpr hv, zero_mul, add_zero]

theorem ribbon_pos (h : Still g) (b : Bool) {v : X 3} (hv : v 0 = 0) (ne : v ≠ 0) :
    0 < (ribbon g b).bil v v := by
  rw [ribbon_bil _ _ _ hv]
  have d := soundShape h .inner (pole_ne b)
  exact d.sheet_pos (tangent_pole.mpr hv) ne

theorem firm (h : Still g) (b : Bool) : Firm (ribbon g b) where
  yy := ribbon_pos h b y0 yne
  zz c := ribbon_pos h b (by simp) (by
    intro e
    have := congrFun e 2
    change 1 - c * 0 = 0 at this
    simp at this)

theorem span_pole (h : Still g) {b : Bool} {v : X 3} (hv : v 0 = 0) :
    span g .inner (pole b) v =
      X.cons 0 (shape g .inner (pole b) • v +
        fderiv ℝ (shape g .inner) (pole b) v • pole b) := by
  have tv := tangent_pole (b := b) |>.mpr hv
  rw [pole_ang] at tv
  rw [spanD_apply _ (pole_ne b) (soundShape h _ (pole_ne b)).reg,
    fderiv_ang_of_mem (pole_mem b), tanPart_of_dot tv, pole_ang]

theorem display_reg (h : Still g) (s : Side) {n : X 3} (hn : n ≠ 0) :
    CAt 11 (display s g) n :=
  ((vista_const h).face s _ hn _ cv_const).reg

abbrev north := pole true
abbrev northLift (g : Met) := lift g .inner north

/-! ## Exact tuning -/
/-- The small-angle margins needed when tuning. -/
structure Poised (g : Met) : Prop extends Still g where
  shear_lt (b : Bool) : |shear (ribbon g b)| < 0.01
  ratio_lt (b : Bool) : ratio (ribbon g b) < 2
  focused : ‖(northLift g).1 - focus‖ < 0.01
  neg : (northLift g).2 0 < -0.9

/-- Target settings in actual scale. -/
structure Tuned (g : Met) (μ : ℝ) (v : Rates) (south : ℝ) : Prop
    extends Poised g, Gap v (2 * μ) where
  note : reading g = tune (v, south)

theorem Poised.tuned (a : Poised g) {κ μ : ℝ} {s : Score}
    (h : InTune reading g κ μ s) :
    Tuned g μ (planned s.1 κ μ) (southern s.2 κ μ) := by
  obtain ⟨gap, pos, e⟩ := h
  refine ⟨a, gap.scale κ pos, ?_⟩
  rw [e]
  funext b
  simp [tune, fundamental, planned_κ, planned_ω, planned_b, southern, add_ite, mul_left_comm]

namespace Tuned
variable {μ : ℝ} {v : Rates} {south : ℝ}
    (h : Tuned g μ v south)
include h

theorem rate (b : Bool) :
    rateTest .inner g (shape g .inner) (pole b) = if b then v.κ else south :=
  congrArg Prod.fst (congrFun h.note b)

theorem wind_zero (b : Bool) : wind .inner g (pole b) = 0 := by
  have e := congrArg Prod.fst (congrArg Prod.snd (congrFun h.note b))
  change (display .inner g (pole b)).tail.tail = 0 at e
  simp only [display, face, show len (pole b) = 1 from pole_mem b,
    inv_one, one_smul, X.tail_cons] at e
  funext i
  cases i using Fin.cases
  · exact tangent_pole.mp (soundShape h.toStill _ (pole_ne b)).turns.tan
  · exact congrFun e _

end Tuned

abbrev drift (g : Met) := wind .inner g
abbrev jacD (g : Met) (b : Bool) := fderiv ℝ (drift g) (pole b)
abbrev column (g : Met) (b : Bool) := (initial g b).2.2

theorem wind_reg (h : Still g) (s : Side) {n : X 3} (hn : n ≠ 0) :
    CAt 11 (wind s g) n :=
  ((vista_const h).wind s _ hn _ cv_const).reg

omit [Cut] in
theorem wind_eq (s : Side) {n : X 3} (hn : n ≠ 0) :
    wind s g n = len n • (display s g n).tail := by
  simp [display, wind, face, smul_inv_smul₀ (len_pos.mpr hn).ne']

end

variable [Cut] {g : Met} {b : Bool}

/-! ## Equilibria and Jacobian -/
theorem fixed_of_zero (h : Still g) (s : Side) {n : X 3}
    (hn : n ∈ shell 3) (z : wind s g n = 0) : Fixed g s n := by
  have loc : LocallyLipschitzOn (shell 3) (wind s g) := by
    intro x hx
    obtain ⟨K, t, ht, lip⟩ := ((wind_reg h s (ne_zero_of_mem_shell hx)).of_le
      (by decide)).exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, lip⟩
  obtain ⟨_, lip⟩ := loc.exists_lipschitzOnWith_of_compact (isCompact_shell 3)
  intro t u
  rw [ang_of_mem hn]
  have nx := ne_zero_of_mem_shell hn
  refine congrFun (ODE_solution_unique_univ (t₀ := t)
    (g := fun _ => n) (fun _ => lip)
    (fun v => ⟨track_diff h s t nx v, track_mem h s nx t v⟩)
    ?_ ((track_self h s nx t).trans (ang_of_mem hn))) u
  exact fun v => ⟨z.symm ▸ hasDerivAt_const v n, hn⟩

namespace Tuned
variable {μ : ℝ} {v : Rates} {south : ℝ}
    (h : Tuned g μ v south)
include h

theorem fixed (b : Bool) : Fixed g .inner (pole b) :=
  fixed_of_zero h.toStill _ (pole_mem b) (h.wind_zero b)

/-- Match the reading to the Jacobian (at a tuned pole the distinction
between degree zero and degree one extensions doesn't matter). -/
theorem col_tail (b : Bool) (i : Fin 2) :
    (jacD g b (axis _ i.succ)).tail = column g b i := by
  have a := (display_reg h.toStill .inner (pole_ne b)).differentiableAt (by decide)
  have da := (X.tailL 3).differentiableAt.comp _ a
  have z : (display .inner g (pole b)).tail = 0 := by
    have d := wind_eq (g := g) .inner (pole_ne b)
    rw [h.wind_zero, show len (pole b) = 1 from pole_mem b, one_smul] at d
    exact d.symm
  change DifferentiableAt ℝ (fun y => (display .inner g y).tail) _ at da
  have e : drift g =ᶠ[𝓝 (pole b)] fun y => len y • (display .inner g y).tail :=
    (eventually_ne_nhds (pole_ne b)).mono (fun _ => wind_eq .inner)
  rw [jacD, e.fderiv_eq, fderiv_fun_smul (differentiableAt_len (pole_ne b)) da]
  simp [z, show len (pole b) = 1 from pole_mem b, X.fderiv_tail a]
  rfl

theorem jac_0 (b : Bool) (u : X 3) : jacD g b u 0 = 0 := by
  have e : (fun x => ang x ⬝ᵥ drift g x) =ᶠ[𝓝 (pole b)] (fun _ => (0:ℝ)) := by
    filter_upwards [eventually_ne_nhds (pole_ne b)] with x nx
    exact (soundShape h.toStill _ nx).turns.tan
  have a := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) u
  have d := (wind_reg h.toStill .inner (pole_ne b)).differentiableAt (by decide)
  rw [fderiv_dot (differentiableAt_ang (pole_ne b)) d,
    h.wind_zero, dotProduct_zero, add_zero, fderiv_const_apply, zero_apply] at a
  exact tangent_pole.mp a

omit h [Cut] in
private theorem decomp (w : X 3) (hw : w 0 = 0) :
    w = w.tail 0 • Y + w.tail 1 • Z := by
  funext i; fin_cases i <;>
    simp +decide [Y, Z, hw] <;> rfl

theorem column_y (b : Bool) : column g b 0 = poleSign b • ![v.b 0, 0] :=
  congrFun (congrArg (fun p => p.2.2) (congrFun h.note b)) 0

theorem zdiag (b : Bool) : column g b 1 1 = poleSign b * v.b 1 :=
  congrFun (congrFun (congrArg (fun p => p.2.2) (congrFun h.note b)) 1) 1

theorem col_mix (b : Bool) :
    column g b 1 0 + (poleSign b * v.b 1 - poleSign b * v.b 0) *
        shear (ribbon g b)
      = poleSign b * (-2 * v.ω) * ratio (ribbon g b) := by
  have e : column g b 0 0 = poleSign b * v.b 0 := congrFun (h.column_y b) 0
  rw [← e, ← h.zdiag]
  exact (div_eq_iff (firm h.toStill b).ratio_pos.ne').mp
    (congrFun (congrFun (congrArg (fun p => p.2.2) (congrFun h.note b)) 1) 0)

theorem jac_y (b : Bool) :
    jacD g b Y = (poleSign b * v.b 0) • Y := by
  rw [decomp _ (h.jac_0 b Y), h.col_tail b 0, h.column_y]
  simp

def orth (M : Mat 3) : X 3 := Z - shear M • Y

/-- Upper off-diagonal in the orthogonalized basis. -/
theorem jac_w (b : Bool) :
    jacD g b (orth (ribbon g b)) =
      (poleSign b * (-2 * v.ω) * ratio (ribbon g b)) • Y +
        (poleSign b * v.b 1) • orth (ribbon g b) := by
  rw [orth, map_sub, map_smul, h.jac_y,
    decomp _ (h.jac_0 b Z), h.col_tail b 1, h.zdiag, ← h.col_mix]
  module
def tilt (g : Met) (b : Bool) (v : Rates) :=
  -2 * v.ω / (v.b 1 - v.b 0) * ratio (ribbon g b) - shear (ribbon g b)

theorem tilt_small (b : Bool) : |tilt g b v| < 0.1 := by
  have e : |-2 * v.ω / (v.b 1 - v.b 0)| < 0.002 := by
    rw [abs_div, abs_mul, abs_of_pos (sub_pos.mpr h.split),
      div_lt_iff₀ (sub_pos.mpr h.split)]
    rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h.spin]
  unfold tilt
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos (firm h.toStill b).ratio_pos]
  linarith only [mul_lt_mul_of_pos_right e (firm h.toStill b).ratio_pos,
    h.ratio_lt b, h.shear_lt b]

theorem jac_eig (b : Bool) :
    jacD g b (Z + tilt g b v • Y) =
      (poleSign b * v.b 1) • (Z + tilt g b v • Y) := by
  let c := -2 * v.ω / (v.b 1 - v.b 0)
  have e : -2 * v.ω = c * (v.b 1 - v.b 0) := (div_mul_cancel₀ _ (sub_pos.mpr h.split).ne').symm
  have u : Z + tilt g b v • Y = orth (ribbon g b) + (c * ratio (ribbon g b)) • Y := by
    rw [tilt, orth, sub_smul]
    abel
  rw [u, map_add, map_smul, h.jac_y, h.jac_w, e]
  module

/-! ## Spin

`D Y` and `D W` give a positive orthogonal screen basis (`D` the
section derivative). The skew identity in Stasis then gives exact spin:
read off the skew part of the generator Jacobian in this frame. -/

section
variable (t : ℝ)
local notation "R" => (shape g Side.inner north)
local notation "p" => (Prod.snd (northLift g))
local notation "D" => (span g Side.inner north)
local notation "S" => (ribbon g true)
local notation "G" => (toPair g Side.inner)
local notation "x₀" => (base g Side.inner t north)
local notation "m" => (G x₀)
local notation "K" => (conn G x₀ east)

theorem radius : 0 < R :=
  (by norm_num : (0:ℝ) < 0.24).trans (shape_range h.toStill _ _).1

theorem span_screen (i : Fin 2) :
    D (axis _ i.succ) = R • screen p i := by
  let d := fderiv ℝ (shape g .inner) north (axis _ i.succ)
  have ep : p 0 ≠ 0 := (h.neg.trans (by norm_num)).ne
  have s := span_pole h.toStill (b := true)
    (show axis (X 3) i.succ 0 = 0 by fin_cases i <;> rfl)
  have e := taut h.toStill .inner (pole_ne true) (axis _ i.succ)
  rw [s, X.tail_cons, dotProduct_add, dotProduct_smul, dot_axis,
    dotProduct_smul, dot_stereoPole, poleSign_true, one_mul] at e
  change R * p i.succ + d * p 0 = 0 at e
  have r : d = R * (-p i.succ / p 0) := by field_simp; linarith
  have ax : axis (X 3) i.succ = X.cons 0 (Pi.single i 1) := by
    fin_cases i <;> funext j <;> fin_cases j <;> rfl
  rw [s]
  change X.cons 0 (R • _ + d • pole true) = _
  rw [r, screen, ax]
  simp [← X.cons_smul, pole, stereoPole, ← X.cons_add]

theorem bil (u w : X 3) (hu : u 0 = 0) :
    (m).bil (D u) (D w) = (S).bil u w := by
  rw [span_bil h.toStill _ (pole_ne true), ribbon_bil _ _ _ hu]

theorem temp : Temporal m :=
  (base_good h.toStill _ (pole_ne true) t).temporal

theorem screenShear :
    (m).bil (screen p 0) (screen p 1) / (m).bil (screen p 0) (screen p 0) = shear S := by
  unfold shear
  rw [← h.bil t _ _ y0, ← h.bil t _ _ y0, h.span_screen 0, h.span_screen 1]
  simp only [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul,
    mul_div_mul_left _ _ h.radius.ne']

local notation "W" => (orth S)

theorem span_orth : D W = R • screenW m p := by
  rw [orth, map_sub, map_smul, h.span_screen 0, h.span_screen 1,
    screenW, h.screenShear, smul_sub, smul_comm R]
theorem screenRatio :
    ratio S = Real.sqrt ((m).bil (screenW m p) (screenW m p) /
      (m).bil (screen p 0) (screen p 0)) := by
  change Real.sqrt ((S).bil W W / _) = _
  simp only [← h.bil t W _ (by simp [orth]),
    ← h.bil t _ _ y0, h.span_orth t, h.span_screen 0, Mat.bil_smul_left,
    Mat.bil_smul_right, smul_eq_mul, mul_div_mul_left _ _ h.radius.ne']

theorem spinSkew :
    (m).bil ((K).mv (D Y)) (D W) =
      - v.ω * ratio S * (m).bil (D Y) (D Y) := by
  have d := skew h.toStill _ t (pole_ne true)
    ((wind_reg h.toStill _ (pole_ne true)).differentiableAt (by decide))
    (h.wind_zero true) Y W
  change 2 * (m).bil ((K).mv (D Y)) (D W) =
    (m).bil (D (jacD g true W)) (D Y) - (m).bil (D (jacD g true Y)) (D W) at d
  have yw : (m).bil (D Y) (D W) = 0 := by
    rw [h.bil t _ _ y0, orth, Mat.bil_sub_right, Mat.bil_smul_right, shear, smul_eq_mul,
      div_mul_cancel₀ _ (firm h.toStill true).yy.ne', sub_self]
  rw [h.jac_w, h.jac_y, poleSign_true] at d
  simp only [map_add, map_smul, Mat.bil_add_left, Mat.bil_smul_left,
    (h.temp t).isMetric.symm.bil (D W), yw, smul_eq_mul] at d
  linear_combination d / 2

local notation "Y₀" => (screen p 0)
local notation "C" => (Mat.mv K Y₀)

theorem spinScreen :
    (m).bil (screenW m p) C = -v.ω * ratio S * (m).bil Y₀ Y₀ := by
  rw [(h.temp t).isMetric.symm.bil]
  apply mul_left_cancel₀ (pow_ne_zero 2 h.radius.ne')
  have d := h.spinSkew t
  rw [h.span_screen 0, h.span_orth t] at d
  simp only [Mat.mv_smul, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul] at d
  linear_combination d

omit h [Cut] in
private theorem cancelSpin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ) :
    -((Real.sqrt b)⁻¹ * (-w * Real.sqrt (b/a) * a)) / Real.sqrt a = w := by
  rw [Real.sqrt_div hb.le]
  field_simp
  rw [Real.sq_sqrt ha.le]

theorem spinRate :
    spin G t (northLift g) = v.ω := by
  refine (spin_fixed h.toStill _ (pole_ne true) (h.fixed true) t).trans ?_
  change -((m).bil (screenZ m p) C) / _ = _
  rw [screenZ, Mat.bil_smul_left, h.spinScreen, h.screenRatio]
  exact cancelSpin (screen_pos (h.temp t) p 0) (screenW_pos (h.temp t) p) _

end

end Tuned

/-! ## Linearized flow -/
section Tracks
variable (h : Still g) (s : Side) (t : ℝ) {n : X 3}
include h

theorem track_linear (hn : n ≠ 0) (u : ℝ) (v : X 3) :
    HasDerivAt (fun z => fderiv ℝ (track g s t z) n v)
      (fderiv ℝ (wind s g) (track g s t u n) (fderiv ℝ (track g s t u) n v)) u := by
  have r : CAt 2 (fun p : ℝ × X 3 => track g s t p.1 p.2) (u, n) := by
    have := Cut.hM
    exact ((h.horizon s).reg_flow_high
      ((h.good.of_le (by norm_cast; omega)).side s)
      (by norm_cast; omega) (by norm_cast; omega) t u hn).right
  have d := (((r.fderiv_snd (l := 1) (by decide)).left.clm_apply
    (contDiffAt_const (c := v))).differentiableAt (by decide)).hasFDerivAt.hasDerivAt
  have nz := ne_zero_of_mem_shell (track_mem h s hn t u)
  have e : (fun x => fderiv ℝ (fun z => track g s t z x) u 1) =ᶠ[𝓝 n]
      (wind s g) ∘ (track g s t u) := by
    filter_upwards [eventually_ne_nhds hn] with x nx
    exact (track_diff h s t nx u).deriv
  rw [fderiv_interchange (track g s t) r, e.fderiv_eq,
    fderiv_comp n ((wind_reg h s nz).differentiableAt (by decide))
      (r.right.differentiableAt (by decide))] at d
  exact d

theorem track_eig (hn : n ∈ shell 3) (f : Fixed g s n) (u : ℝ)
    (v w : X 3) (ev : tanPart n v = w) (c : ℝ)
    (e : fderiv ℝ (wind s g) n w = c • w) :
    fderiv ℝ (track g s t u) n v = Real.exp (c * (u-t)) • w := by
  have nx := ne_zero_of_mem_shell hn
  have eq : track g s t t =ᶠ[𝓝 n] ang := by
    filter_upwards [eventually_ne_nhds nx] with n' hn'
    exact track_self h s hn' t
  suffices (fun u => fderiv ℝ (track g s t u) n v) =
      fun u => Real.exp (c * (u-t)) • w from congrFun this _
  apply ODE_solution_unique_univ (t₀ := t) (s := fun _ => Set.univ)
    (fun _ => (fderiv ℝ (wind s g) n).lipschitzWith.lipschitzOnWith)
  · intro z
    have d := track_linear h s t nx z v
    rw [f, ang_of_mem hn] at d
    exact ⟨d, trivial⟩
  · intro z
    refine ⟨?_, trivial⟩
    rw [map_smul, e, smul_smul]
    simpa using! (((hasDerivAt_id' z).sub_const t).const_mul c).exp.smul_const w
  · rw [eq.fderiv_eq, fderiv_ang_of_mem hn, ev]
    simp

end Tracks

namespace Tuned

variable {μ : ℝ} {v : Rates} {south : ℝ} (h : Tuned g μ v south)
    (b : Bool)
include h

local notation "n" => (pole b)
local notation "a" => (tilt g b v)
local notation "s" => (Side.inner)

theorem y_flow (t u : ℝ) :
    fderiv ℝ (track g s t u) n Y =
      Real.exp (poleSign b * v.b 0 * (u-t)) • Y :=
  track_eig h.toStill s t (pole_mem b) (h.fixed b) u Y Y
    (tanPart_of_dot (by rw [dotProduct_comm, dot_stereoPole, y0, mul_zero])) _ (h.jac_y b)

theorem z_flow (t u : ℝ) :
    fderiv ℝ (track g s t u) n (Z + a • Y) =
      Real.exp (poleSign b * v.b 1 * (u-t)) • (Z + a • Y) := by
  refine track_eig h.toStill s t (pole_mem b) (h.fixed b) u _ _
    (tanPart_of_dot ?_) _ (h.jac_eig b)
  rw [dotProduct_comm, dot_stereoPole]; simp

theorem n_flow (t u : ℝ) : fderiv ℝ (track g s t u) n n = 0 := by
  have e : tanPart n n = 0 := by
    rw [tanPart, dot_of_mem_shell (pole_mem b), one_smul, sub_self]
  rw [track_eig h.toStill s t (pole_mem b) (h.fixed b) u _ _ e 0 (by simp), smul_zero]

theorem flow_bound :
    ∃ C : ℝ, ∀ t u d : ℝ,
      poleSign b * v.b 0 * (u-t) ≤ d →
      poleSign b * v.b 1 * (u-t) ≤ d →
      ‖fderiv ℝ (track g s t u) n‖ ≤ C * Real.exp d := by
  let L (i : Fin 2) : X 3 →L[ℝ] ℝ := .proj i.succ
  let P := (L 0 - a • L 1).smulRight Y
  let Q := (L 1).smulRight (Z + a • Y)
  refine ⟨‖P‖ + ‖Q‖, fun t u d dy dz => ?_⟩
  have span (x : X 3) :
      x = (L 0 x - a * L 1 x) • Y + (L 1 x) • (Z + a • Y) + (n ⬝ᵥ x) • n := by
    have z := decomp (tanPart n x) (tangent_pole.mp (by
      rw [pole_ang]; exact dot_tanPart (pole_mem b) x))
    rw [tanPart, X.tail_sub, X.tail_smul, stereoPole_tail, smul_zero, sub_zero] at z
    rw [← sub_eq_iff_eq_add, z]
    change L 0 x • Y + L 1 x • Z = _
    module
  have e : fderiv ℝ (track g s t u) n =
      Real.exp (poleSign b * v.b 0 * (u-t)) • P +
      Real.exp (poleSign b * v.b 1 * (u-t)) • Q := by
    apply ContinuousLinearMap.ext
    intro x
    nth_rw 1 [span x]
    rw [map_add, map_add, map_smul, map_smul, map_smul, h.n_flow, h.y_flow, h.z_flow]
    rw [smul_zero, add_zero, smul_comm, smul_comm (L 1 x)]
    rfl
  rw [e, mul_comm _ (Real.exp d), mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr dy) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr dz) (norm_nonneg _))

/-! ## Pole rays: rate, growth, hyperbolicity -/
local notation "G" => (toPair g s)
local notation "H" => (roof g s)

@[expose] public def orb (g : Met) (b : Bool) : Orbit :=
  { p := fun t => Ray.flow (toPair g s) 0 0 t (lift g s (pole b))
    κ := rateTest s g (shape g s) (pole b) }

local notation "N" => (orb g b)

public theorem dir (t : ℝ) : Ray.dir ((N).p t) = lift g s n :=
  dflow_fixed h.toStill s (pole_ne b) (h.fixed b) 0 t

theorem axis (t : ℝ) : (N).ang t = n := by
  change StableAttractors.ang (Ray.dir ((N).p t)).1 = n
  rw [h.dir]
  exact ((hor h.toStill s).ang_lift (Set.mem_univ _) (pole_ne b)).trans (pole_ang b)

theorem onPole : (N).On s H := by
  intro t
  rw [h.axis, h.dir, lift_time h.toStill]
  exact ⟨pole_mem b, rfl⟩

theorem red_rate (t u : ℝ) : red G N t u = (if b then v.κ else south) * (u-t) := by
  rw [red, h.dir, factor h.toStill s (pole_ne b) (h.fixed b), h.rate]

public theorem isOrbit : IsOrbit G 1 N where
  sol := Ray.sol_flow.mono (fun t _ => flows h.toStill s (pole_ne b) 0 t)
  shift := by
    have e (t : ℝ) : (N).p t = Ray.dil (Real.exp (-(N).κ * t)) (lift g s n) := by
      have r := factor h.toStill s (pole_ne b) (h.fixed b) 0 t
      have f := flows h.toStill s (pole_ne b) 0 t
      rw [sub_zero, neg_eq_iff_eq_neg, ← neg_mul] at r
      rw [← show rateTest s g (shape g s) n = (N).κ from rfl,
        ← r, Real.exp_log f.factor_pos]
      exact f.flow_eq_dil.trans (by rw [freq h.toStill s (pole_ne b),
        dflow_fixed h.toStill s (pole_ne b) (h.fixed b), mul_one])
    intro t
    rw [e, e, mul_add, add_comm _ (_ * 1), Real.exp_add]
    simp [Ray.dil, mul_smul]

theorem growth : PoleGrowth G H N (2 * μ) := by
  obtain ⟨C, d⟩ := h.flow_bound b
  refine ⟨_, h.hi, C, fun t u => ?_⟩
  rw [h.axis]
  apply d
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_poleSign, one_mul, abs_of_pos h.lo]
    exact mul_le_mul_of_nonneg_right h.split.le (abs_nonneg _)
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_poleSign, one_mul, abs_of_pos (h.lo.trans h.split)]

theorem hyper : HyperPair G 1 H (orb g true) (orb g false) where
  north := h.isOrbit true
  south := h.isOrbit false
  liftN := h.onPole true
  liftS := h.onPole false
  distinct t := by
    rw [h.axis, h.axis]
    intro e
    have := congrFun e 0
    norm_num [pole] at this
  hyperN := by
    obtain ⟨C, d⟩ := h.flow_bound true
    refine ⟨_, neg_neg_of_pos h.lo, C, fun t u le => ?_⟩
    rw [h.axis]
    apply d
    · rw [poleSign_true]; linarith
    · rw [poleSign_true]
      linarith [mul_le_mul_of_nonneg_right h.split.le (sub_nonneg.mpr le)]
  hyperS := by
    obtain ⟨C, d⟩ := h.flow_bound false
    refine ⟨_, neg_neg_of_pos h.lo, C, fun t u le => ?_⟩
    rw [h.axis]
    apply d
    · rw [poleSign_false]; linarith
    · rw [poleSign_false]
      linarith [mul_le_mul_of_nonneg_right h.split.le (sub_nonneg.mpr le)]

theorem lines : ∃ w, Axial G H (orb g true) w v.b := by
  let e : Fin 2 → X 3 := ![Y, Z + tilt g true v • Y]
  refine ⟨(fun i => (e i).tail), ?_, ?_, ?_, ?_, h.split, ?_⟩
  · intro t; rw [h.axis]; rfl
  · intro t
    change ‖(Ray.dir ((orb g true).p t)).1 - focus‖ < _
    rw [h.dir]
    exact h.focused
  · intro i; fin_cases i
    · rfl
    · change 1 + tilt g true v * 0 = 1
      rw [mul_zero, add_zero]
  · intro i j ne
    fin_cases i <;> fin_cases j
    · contradiction
    · change |(0:ℝ)| < _; norm_num
    · change |0 + tilt g true v * 1| < _
      simpa using h.tilt_small true
    · contradiction
  · intro i t u
    have lifts : X.cons 0 (e i).tail = e i := by
      funext j; cases j using Fin.cases
      · fin_cases i <;> simp [e]
      · rfl
    have law : fderiv ℝ (horFlow s G H t u) (pole true) (e i) =
        Real.exp (v.b i * (u - t)) • e i := by
      fin_cases i
      · simpa using! h.y_flow true t u
      · simpa only [poleSign_true, one_mul] using! h.z_flow true t u
    rw [jacobi, h.axis, h.axis, lifts, law]
    simp [slopeCoord, pole]

public theorem settings : PoleSettings G H μ v south (orb g true) (orb g false) where
  hyper := h.hyper
  axisN := h.axis true
  axisS := h.axis false
  neg t := by rw [h.dir]; exact h.neg
  lines := h.lines
  redN := h.red_rate true
  redS := h.red_rate false
  spin t u := by
    rw [h.dir]
    have e z : spin G z (Ray.dflow G t z (lift g s (pole true))) = v.ω := by
      rw [dflow_fixed h.toStill _ (pole_ne true) (h.fixed true)]
      exact h.spinRate z
    rw [spinInc, funext e, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  growthN := h.growth true
  growthS := h.growth false

end Tuned

/-! ## Lyapunov test for north-south dynamics -/

@[expose] public def Away (x : X 3) := ∀ b, x ≠ pole b

/-- Strict Lyapunov condition off poles. -/
@[expose] public def Rise (g : Met) (φ : X 3 → ℝ) :=
  ∀ x ∈ shell 3, Away x →
    0 < fderiv ℝ φ x (drift g x)

namespace Tuned
variable {μ : ℝ} {v : Rates} {south : ℝ} (h : Tuned g μ v south)
    {φ : X 3 → ℝ}
include h
local notation "s" => (Side.inner)

theorem fixed_track (t u : ℝ) (b : Bool) :
    track g s t u (pole b) = pole b :=
  (h.fixed b t u).trans (pole_ang b)

theorem track_away {x : X 3} (mx : x ∈ shell 3) (nx : Away x) (t u : ℝ) :
    Away (track g s t u x) := by
  intro b e
  have nz := ne_zero_of_mem_shell mx
  have a := track_trans h.toStill s nz t u t
  rw [track_self h.toStill s nz, ang_of_mem mx, e, h.fixed_track] at a
  exact nx b a.symm

variable (reg : COn ⊤ φ (shell 3)) (r : Rise g φ) {x : X 3}
include reg r

theorem ascend (mx : x ∈ shell 3) (nx : Away x) (t : ℝ) :
    StrictMono (fun u => φ (track g s t u x)) := by
  have nz := ne_zero_of_mem_shell mx
  apply strictMono_of_deriv_pos
  intro u
  have m := track_mem h.toStill s nz t u
  have a := ((reg _ m).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun z => track g s t z x) u (track_diff h.toStill s t nz _)
  exact lt_of_lt_of_eq (r _ m (h.track_away mx nx _ _)) a.deriv.symm

variable (ord : φ (pole true) < φ (pole false))
include ord

/-- Along any off-axis orbit, backward/forward limit points must be the poles:
neither admits further descent/ascent and the values are strictly ordered. -/
theorem ends (mx : x ∈ shell 3) (nx : Away x) (t : ℝ)
    {a b : ℋ ℝ} (ca : Follows a atBot) (cb : Follows b atTop) :
    Cv (track g s t a x) (pole true) ∧ Cv (track g s t b x) (pole false) := by
  have nz := ne_zero_of_mem_shell mx
  have mem := track_mem h.toStill s nz t
  obtain ⟨y, my, cy⟩ := exists_cv_mem (isCompact_shell 3) (Ev.all (mem a))
  obtain ⟨z, mz, cz⟩ := exists_cv_mem (isCompact_shell 3) (Ev.all (mem b))
  let f u := φ (track g s t u x)
  have asc : StrictMono f := h.ascend reg r mx nx t
  have lo u : φ y ≤ f u := le_of_tendsto (cy.post (reg _ my).continuousAt)
    ((ca.ev (eventually_le_atBot u)).mono fun e => asc.monotone e)
  have hi u : f u ≤ φ z := ge_of_tendsto (cz.post (reg _ mz).continuousAt)
    ((cb.ev (eventually_ge_atTop u)).mono fun e => asc.monotone e)
  have shift {u : ℋ ℝ} {p : X 3} (m : p ∈ shell 3) (c : Cv (track g s t u x) p) (v : ℝ) :
      Cv (f (v+u)) (φ (track g s 0 v p)) := by
    have n := ne_zero_of_mem_shell m
    have d := (hor h.toStill s).reg_flow (good h.toStill s) 0 v n
    refine ((c.post d.right.right.continuousAt).post
      (reg _ (track_mem h.toStill s n 0 v)).continuousAt).congr_ev ?_
    evt []
    have e := (h.periodic_h s u).hor_flow (h.periodic s _) s 0 v
    rw [zero_add] at e
    change track g s u (v+u) = track g s 0 v at e
    change φ (track g s 0 v (track g s t u x)) = φ (track g s t (v+u) x)
    rw [← e, track_trans h.toStill s nz]
  have low : ¬ Away y := by
    intro ny
    have d := h.ascend reg r my ny 0 (show (-1:ℝ) < 0 by norm_num)
    simp only [track_self h.toStill s (ne_zero_of_mem_shell my), ang_of_mem my] at d
    exact d.not_ge (ge_of_tendsto (shift my cy _) (Ev.all (lo _)))
  have high : ¬ Away z := by
    intro nz
    have d := h.ascend reg r mz nz 0 zero_lt_one
    simp only [track_self h.toStill s (ne_zero_of_mem_shell mz), ang_of_mem mz] at d
    exact d.not_ge (le_of_tendsto (shift mz cz _) (Ev.all (hi _)))
  have strict := (lo 0).trans_lt ((asc zero_lt_one).trans_le (hi 1))
  simp only [Away, not_forall, not_not] at low high
  obtain ⟨i, rfl⟩ := low
  obtain ⟨j, rfl⟩ := high
  cases i <;> cases j
  · exact (lt_irrefl _ strict).elim
  · exact (ord.not_gt strict).elim
  · exact ⟨cy, cz⟩
  · exact (lt_irrefl _ strict).elim

public theorem ns :
    NorthSouth (toPair g s) 1 (roof g s) (orb g true) (orb g false) where
  toHyperPair := h.hyper
  emanate t x mx nx := by
    rw [h.axis] at nx
    apply tendsto_of_follows
    intro u cu
    have c : Cv (track g s t u x) (pole true) := by
      by_cases e : x = pole true
      · simp [e, h.fixed_track]
      exact (h.ends reg r ord mx (fun | true => e | false => nx) t cu
        (tendsto_neg_atBot_atTop.comp cu)).1
    simpa [h.axis] using! c.dist (tendsto_const_nhds (x := pole true))
  arrive t x mx nx := by
    rw [h.axis] at nx
    apply tendsto_of_follows
    intro u cu
    have c : Cv (track g s t u x) (pole false) := by
      by_cases e : x = pole false
      · simp [e, h.fixed_track]
      exact (h.ends reg r ord mx (fun | true => nx | false => e) t
        (tendsto_neg_atTop_atBot.comp cu) cu).2
    simpa [h.axis] using! c.dist (tendsto_const_nhds (x := pole false))

end Tuned

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Section
