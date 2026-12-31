module

public import Mathlib.LinearAlgebra.CrossProduct
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.RigNPolygonPitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNBearing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

/-!
# Single teeth

Design the zigzag in a fixed spatial direction (`north`); tune its amplitude
using the first derivative of the sky map. This also gives a reproducible
choice of frame at a vertex. See Nb for the required properties.

* `aim` converts a spatial displacement to a sky point in the reference frame.
* `tooth` is a full tooth: difference in that direction produces unit
  angular difference to first order.
* `roost` snaps the frame to the chosen leg's direction, rolling using
  that same derivative.
* `Bend.Plume.turn` quantifies the bend law: at a vertex the secants of all
  sky directions are those predicted by tooth offsets at leading order.
  Also `gap` between legs (spacetime pairing of the waves) is of order b².
* `Thrum`: well-conditioned dual displacements at a vertex with two
  (`two`) or three (`three`) conditions, costing b⁻². In the former case
  can demand they're spatial.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Branching.Rig.Shop
open SmoothBranching.Extensions SmoothBranching.Rig.Shop.Extensions Stabilization
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Shop

open _root_.Set _root_.Filter _root_.Matrix SmoothBranching.Bichar SmoothBranching.Ultra
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.HasDerivAt.shopCd
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E} {v : E} {g : E → F} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : ContDiffAt ℝ 1 g (f t)) :
    HasDerivAt (fun x => g (f x)) (fderiv ℝ g (f t) v) t :=
  (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hf

/-- A displacement together with spatial momentum in the corresponding direction. -/
structure Throws (G : Mat 4 4) (p w : V 3) : Prop where
  nonzero : p ≠ 0
  along : ∃ r : ℝ, 0 < r ∧ w = r • Bichar.vel G p

def north : V 3 := Pi.single 2 1

/-- Off the north-south axis. -/
def Wide (w : V 3) : Prop := w 0 ≠ 0 ∨ w 1 ≠ 0

lemma Wide.ne {w} (hw : Wide w) : w ≠ 0 := by
  rintro rfl
  rcases hw with h|h <;> exact h rfl

lemma Wide.no {w} (hw : Wide w) {r : ℝ} : north ≠ r • w := by
  intro he
  have h : r ≠ 0 := by
    rintro rfl
    rw [zero_smul] at he
    exact one_ne_zero (congrFun he 2 : (1 : ℝ) = 0)
  have h1 : 0 = r * w 0 := congrFun he 0
  have h2 : 0 = r * w 1 := congrFun he 1
  exact hw.elim (fun a => mul_ne_zero h a h1.symm) (fun a => mul_ne_zero h a h2.symm)

/-! ## Optics -/

/-- A reference frame with given clock (at the origin, to be translated later). -/
def scopeAt (G : Mat 4 4) (T : V 4) : Vertex :=
  ⟨0, lorOrtho G (prependCol T (sliceIncl 3)), √(-bil G T T)⟩

def aim (G : Mat 4 4) (T : V 4) (w : V 3) :=
  (scopeAt G T).view G (puller G w)

def toothD (G : Mat 4 4) (T : V 4) (w : V 3) :=
  fderiv ℝ (fun z : (Mat 4 4 × V 4) × V 3 => aim z.1.1 z.1.2 z.2)
    ((G, T), w) (0, north)

/-- A full tooth, for sky bend b at first order. -/
def tooth (G : Mat 4 4) (T : V 4) (w : V 3) : V 3 :=
  (rad (toothD G T w))⁻¹ • north

structure Scoped (G : Mat 4 4) (T : V 4) : Prop extends Plumb G where
  clock : (Cone.ofSlice G).time T

namespace Scoped

variable {G T} (h : Scoped G T) {w p : V 3}
include h

lemma det : (prependCol T (sliceIncl 3)).det ≠ 0 :=
  h.sliced.good.prepend_det_ne h.sliced.sliceIncl_posDef h.clock

lemma clock_sq : 0 < -bil G T T := neg_pos.mpr h.clock.1

lemma pos : 0 < (scopeAt G T).L := Real.sqrt_pos.mpr h.clock_sq

lemma axis_col : (scopeAt G T).L • (scopeAt G T).E.col 0 = T := by
  unfold scopeAt
  dsimp only
  rw [lorOrtho_col_zero, prependCol_col_zero, timeUnit, smul_inv_smul₀ (Real.sqrt_pos.mpr h.clock_sq).ne']

lemma seat : Seat (fun _ => G) (scopeAt G T) := by
  refine ⟨h.pos, pull_lorOrtho h.sliced.toLorentz h.det h.clock.1, ?_, h.sliced⟩
  exact pos_of_mul_pos_right (by
    change 0 < ((scopeAt G T).L • (scopeAt G T).E.col 0) 0
    rw [h.axis_col]
    exact h.clock.2) h.pos.le

lemma rad_aim (hw : w ≠ 0) : SmoothBranching.rad (aim G T w) = 1 :=
  h.seat.rad_view (h.pull_ne hw)

lemma cd_E : ContDiffAt ℝ 1 (fun z => (scopeAt z.1 z.2).E) (G, T) :=
  (contDiffAt_fst.prodMk (contDiffAt_snd.prependCol contDiffAt_const)).shopAt
    (contDiffAt_lorOrtho h.sliced.toLorentz h.det h.clock.1)

lemma cd (hw : w ≠ 0) :
    ContDiffAt ℝ 1 (fun z => aim z.1.1 z.1.2 z.2) ((G, T), w) :=
  Vertex.contDiffAt_view (x := ((G, T), w)) (g := fun z => z.1.1) (v := fun z => scopeAt z.1.1 z.1.2)
    (p := fun z => puller z.1.1 z.2)
    (h.cd_E.comp (f := Prod.fst) ((G, T), w) contDiffAt_fst) contDiffAt_fst.fst
    ((h.cd_puller hw).comp (f := fun z => (z.1.1, z.2)) ((G, T), w) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    h.seat (h.pull_ne hw)

lemma ctD (hw : w ≠ 0) :
    ContinuousAt (fun z => toothD z.1.1 z.1.2 z.2) ((G, T), w) :=
  ((h.cd hw).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

/-- Inverse in angular variables. -/
def course (G : Mat 4 4) (T : V 4) (n : V 3) :=
  Bichar.vel G (sp ((scopeAt G T).k n))

lemma course_law (hw : w ≠ 0) :
    height G w • course G T (aim G T w) = w := by
  rw [course, aim, ←vel_smul _ _ (h.seat.freq_pos (h.pull_ne hw)), h.seat.sp_k_view (h.pull_ne hw)]
  exact h.vel_pull hw

lemma course_cd {n} (hn : rad n = 1) : ContDiffAt ℝ 1 (course G T) n := by
  have hk : ContDiffAt ℝ 1 (fun y => (scopeAt G T).k y) n :=
    Vertex.contDiffAt_k (v := fun _ => scopeAt G T) contDiffAt_const contDiffAt_id h.seat.det_ne
  exact (contDiffAt_const.prodMk hk.sp).shopAt (cd_vel h.sliced (h.seat.sp_k_ne hn))

lemma path (hw : w ≠ 0) {f : ℝ → V 3} (hf : HasDerivAt f north 0) (he : w = f 0) :
    HasDerivAt (fun t => aim G T (f t)) (toothD G T w) 0 := by
  subst w
  unfold toothD
  exact ((hasDerivAt_const _ (G, T)).prodMk hf).shopCd (h.cd hw)

omit h in
lemma exists_path (w : V 3) :
    ∃ f : ℝ → V 3, HasDerivAt f north 0 ∧ w = f 0 :=
  ⟨fun t => w + t • north,
    by simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const north).const_add w), by simp⟩

lemma orthogonal (hw : w ≠ 0) : aim G T w ⬝ᵥ toothD G T w = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_path w
  have hd := h.path hw hf rfl
  have he := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).unique ((hd.dotProduct hd).congr_of_eventuallyEq (by
    filter_upwards [hf.continuousAt.eventually_ne hw] with t ht
    exact (rad_eq_one.mp (h.rad_aim ht)).symm))
  rw [dotProduct_comm (toothD G T (f 0))] at he
  linarith only [he]

lemma speed_ne (hw : Wide w) : toothD G T w ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_path w
  intro he
  have hd := (h.path hw.ne hf rfl).shopCd (h.course_cd (h.rad_aim hw.ne))
  rw [he, map_zero] at hd
  have hh := ((hasDerivAt_const _ G).prodMk hf).shopCd (h.cd_height hw.ne)
  have hz := hf.unique ((hh.smul hd).congr_of_eventuallyEq (by
    filter_upwards [hf.continuousAt.eventually_ne hw.ne] with t ht
    exact (h.course_law ht).symm))
  rw [smul_zero, zero_add,
      ← inv_smul_smul₀ (h.toPlumb.pos hw.ne).ne' (course G T _), h.course_law hw.ne, smul_smul] at hz
  exact hw.no hz

lemma throws_ne (hp : Throws G p w) : w ≠ 0 := by
  obtain ⟨r, hr, rfl⟩ := hp.along
  exact smul_ne_zero hr.ne' (h.vel_ne hp.nonzero)

lemma view (hp : Throws G p w) : (scopeAt G T).view G p = aim G T w := by
  have hw := h.throws_ne hp
  have he : Bichar.vel G p = Bichar.vel G (puller G w) := by
    obtain ⟨r, hr, e⟩ := hp.along
    have hh : height G w = r := by
      rw [height, e, h.vel_lift hp.nonzero hr, Pi.smul_apply, tang_time, smul_eq_mul, mul_one]
    exact smul_right_injective _ hr.ne' (e.symm.trans (hh ▸ (h.vel_pull hw).symm))
  have hd := (vel_eq_iff h.sliced hp.nonzero (h.pull_ne hw)).mp he
  have eq {p : V 3} (hp : p ≠ 0) :
      (scopeAt G T).view G p = (scopeAt G T).view G (dir p) :=
    (Vertex.view_smul _ _ _ (inv_pos.mpr (rad_pos_iff.mpr hp))).symm
  rw [aim, eq hp.nonzero, hd, ←eq (h.pull_ne hw)]

end Scoped

/-! ## Pointing -/

def spin (n m : V 3) : Mat 3 3 :=
  of fun i j => if j = 0 then n i else if j = 1 then m i else (n ⨯₃ m) i

lemma spin_axis (n m) : spin n m *ᵥ axis = n := by rw [axis, mulVec_single_one]; rfl

def side : V 3 := Pi.single 1 1

lemma spin_side (n m) : spin n m *ᵥ side = m := by rw [side, mulVec_single_one]; rfl

lemma spin_good {n m} (hn : rad n = 1) (hm : rad m = 1) (h : n ⬝ᵥ m = 0) :
    (spin n m)ᵀ * spin n m = 1 := by
  rw [rad_eq_one] at hn hm
  ext i j
  change (spin n m).col i ⬝ᵥ (spin n m).col j = _
  have hs : m ⬝ᵥ n = 0 := (dotProduct_comm ..).trans h
  fin_cases i <;> fin_cases j
  · exact hn
  · exact h
  · exact dot_self_cross n m
  · exact hs
  · exact hm
  · exact dot_cross_self n m
  · exact (dotProduct_comm ..).trans (dot_self_cross n m)
  · exact (dotProduct_comm ..).trans (dot_cross_self n m)
  · change n ⨯₃ m ⬝ᵥ n ⨯₃ m = 1
    rw [cross_dot_cross, hn, hm, h, hs, mul_one, mul_zero, sub_zero]

lemma continuous_spin : Continuous (fun z : V 3 × V 3 => spin z.1 z.2) := by
  have hc : Continuous (fun z : V 3 × V 3 => z.1 ⨯₃ z.2) := by
    let L : V 3 →ₗ[ℝ] V 3 →L[ℝ] V 3 :=
      LinearMap.toContinuousLinearMap.toLinearMap.comp crossProduct
    exact L.toContinuousLinearMap.continuous₂
  refine continuous_matrix fun i j => ?_
  fin_cases j
  · exact (continuous_apply i).comp continuous_fst
  · exact (continuous_apply i).comp continuous_snd
  · exact (continuous_apply i).comp hc

def roll (G : Mat 4 4) (T : V 4) (s : ℝ) (w : V 3) :=
  spin (aim G T w) (s • dir (toothD G T w))

/-- Frame chosen at an axis incidence, `s` being a sign. -/
def roost (G : Mat 4 4) (T : V 4) (s : ℝ) (w : V 3) :=
  (scopeAt G T).turn (roll G T s w)

namespace Scoped

variable {G T} (h : Scoped G T) {w p : V 3} {s : ℝ}
include h

lemma roll_good (hw : Wide w) (hs : |s|=1) : (roll G T s w)ᵀ * roll G T s w = 1 := by
  apply spin_good (h.rad_aim hw.ne)
  · rw [rad_smul, rad_dir (h.speed_ne hw), hs, mul_one]
  · rw [dir, dotProduct_smul, dotProduct_smul, h.orthogonal hw.ne, smul_zero, smul_zero]

lemma good (hw : Wide w) (hs : |s|=1) : Seat (fun _ => G) (roost G T s w) :=
  h.seat.turn (h.roll_good hw hs)

lemma col : (roost G T s w).L • (roost G T s w).E.col 0 = T := by
  rw [roost, Vertex.turn_col]
  exact h.axis_col

lemma points (hp : Throws G p w) (hw : Wide w) (hs : |s|=1) :
    (roost G T s w).view G p = axis :=
  Vertex.view_turn_eq (h.roll_good hw hs) ((spin_axis ..).trans (h.view hp).symm)

variable {I : Type} {l : Filter I}
  {G' : I → Mat 4 4} {T' : I → V 4} {w' : I → V 3} {s' : I → ℝ}

omit h in
@[elab_without_expected_type]
lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Filter.Tendsto.shopMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {x : I → A} {a : A} {f : A → B} (hx : Tendsto x l (𝓝 a)) (hf : ContinuousAt f a) :
    Tendsto (fun i => f (x i)) l (𝓝 (f a)) := hf.tendsto.comp hx

lemma tendsto_roll (hg : Tendsto G' l (𝓝 G)) (ht : Tendsto T' l (𝓝 T))
    (hs : Tendsto s' l (𝓝 s)) (hw' : Tendsto w' l (𝓝 w)) (hw : Wide w) :
    Tendsto (fun i => roll (G' i) (T' i) (s' i) (w' i)) l (𝓝 (roll G T s w)) := by
  have hz := (hg.prodMk_nhds ht).prodMk_nhds hw'
  have ha := hz.shopMap (h.cd hw.ne).continuousAt
  have hd := hz.shopMap (h.ctD hw.ne)
  have hd' := hd.shopMap (differentiableAt_dir (h.speed_ne hw)).continuousAt
  unfold roll
  exact (ha.prodMk_nhds (hs.smul hd')).shopMap continuous_spin.continuousAt

lemma tendsto_scope (hg : Tendsto G' l (𝓝 G)) (ht : Tendsto T' l (𝓝 T)) :
    Tendsto (fun i => scopeAt (G' i) (T' i)) l (𝓝 (scopeAt G T)) :=
  Vertex.tendsto_mk tendsto_const_nhds ((hg.prodMk_nhds ht).shopMap h.cd_E.continuousAt)
    (hg.bil ht ht).neg.sqrt

lemma tendsto_roost (hg : Tendsto G' l (𝓝 G)) (ht : Tendsto T' l (𝓝 T))
    (hs : Tendsto s' l (𝓝 s)) (hw' : Tendsto w' l (𝓝 w)) (hw : Wide w) :
    Tendsto (fun i => roost (G' i) (T' i) (s' i) (w' i)) l (𝓝 (roost G T s w)) := by
  have hv := h.tendsto_scope hg ht
  have hb := (h.tendsto_roll hg ht hs hw' hw).shopMap
    (Vertex.contDiff_block (k := 1)).continuous.continuousAt
  have hl := Vertex.tendsto_L hv
  exact Vertex.tendsto_mk tendsto_const_nhds ((Vertex.tendsto_E hv).matrix_mul hb) hl

end Scoped

/-! ## Duals -/

def lifted (G : Mat 4 4) (x : V 4) := -(G⁻¹ *ᵥ x)

def bracket (G : Mat 4 4) (x y : V 4) := x ⬝ᵥ lifted G y

lemma bracket_comm {G} (h : Sliced G) (x y) : bracket G x y = bracket G y x := by
  simp only [bracket, lifted, dotProduct_neg]
  exact congrArg Neg.neg (h.inv.bil_comm x y)

lemma wedge {G : Mat 4 4} {v} (h : Seat (fun _ => G) v) {p q : V 3}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    bracket G (wav G p) (wav G q) =
    (rad (v.view G p - v.view G q) ^ 2) * (v.freq G p * v.freq G q / 2) := by
  rw [bracket, lifted, ←h.k_view hq, mulVec_smul, h.raise_k, smul_neg, neg_neg, dotProduct_smul,
    ←transpose_mulVec_dot, h.transpose_wav hp, smul_dotProduct, dot_tx, sp_tx, tx_zero, neg_dotProduct,
    rad_sq, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  rw [rad_eq_one.mp (h.rad_view hp), rad_eq_one.mp (h.rad_view hq), dotProduct_comm (v.view G q) (v.view G p),
    smul_eq_mul, smul_eq_mul]
  ring

def wedge3 (G : Mat 4 4) (x y z : V 4) : ℝ :=
  bracket G x y * (2 * bracket G x z * bracket G y z - bracket G x y * bracket G z z)

/-- Dual to the first covector in the triple. -/
def key3 (G : Mat 4 4) (x y z : V 4) : V 4 :=
  (wedge3 G x y z)⁻¹ • (
    (bracket G x z * bracket G y z - bracket G x y * bracket G z z) • lifted G y
    + (bracket G x y * bracket G y z) • lifted G z
    - (bracket G y z ^ 2) • lifted G x)

lemma key_law {G} (h : Sliced G) {x y z}
    (hx : bracket G x x = 0) (hy : bracket G y y = 0) (he : wedge3 G x y z ≠ 0) :
    x ⬝ᵥ key3 G x y z = 1 ∧ y ⬝ᵥ key3 G x y z = 0 ∧ z ⬝ᵥ key3 G x y z = 0 := by
  simp only [key3, dotProduct_smul, dotProduct_sub, dotProduct_add, smul_eq_mul, ← bracket.eq_def]
  rw [hx, hy, bracket_comm h y x, bracket_comm h z x, bracket_comm h z y]
  refine ⟨?_, ?_, ?_⟩
  · rw [inv_mul_eq_iff_eq_mul₀ he, wedge3]
    ring
  · apply mul_eq_zero_of_right; ring
  · apply mul_eq_zero_of_right; ring

/-- Quantitative duality conclusion. -/
structure Pluck (G : Hy (Mat 4 4)) (d : Hy ℝ) (x y z : Hy (V 4)) : Prop where
  law : Ev (
    x ⬝ᵥ key3 G x y z = 1 ∧ y ⬝ᵥ key3 G x y z = 0 ∧ z ⬝ᵥ key3 G x y z = 0)
  size : ‖key3 G x y z‖ ≲ d⁻¹

/-- Dual conditioning input. -/
structure Thrum (G : Hy (Mat 4 4)) (x : Hy (V 4)) : Prop where
  sliced : Ev (Sliced G)
  null : Ev (bracket G x x = 0)
  size : ‖lifted G x‖ ≲ 1
  time : bracket G x Shop.up ≐ 1
  up_size : ‖lifted G Shop.up‖ ≲ 1
  up_time : bracket G Shop.up Shop.up ≲ 1

namespace Thrum

variable {G : Hy (Mat 4 4)} {d e : Hy ℝ} {x y z : Hy (V 4)}

lemma pluck (hx : Thrum G x) (hy : Thrum G y) (hz : ‖lifted G z‖ ≲ 1)
    (hxy : bracket G x y ≐ d) (hxz : bracket G x z ≐ e) (hyz : bracket G y z ≐ e)
    (hzz : bracket G x y * bracket G z z ≺ e^2)
    (hd : Ev (d ≠ 0)) (he : d ≲ e) : Pluck G d x y z := by
  have hw : wedge3 G x y z ≐ d * e^2 := by
    unfold wedge3
    ugrow [hxy, hxz, hyz, hzz]
  have hw' : Ev (wedge3 G x y z ≠ 0) := by ugrow [hd, he, hw]
  constructor
  · filter_upwards [hx.sliced, hx.null, hy.null, hw'] with i hs h1 h2 h3 using key_law hs h1 h2 h3
  unfold key3
  vgrow [hw, hd, he, hxy, hxz, hyz, hzz, hx.size, hy.size, hz]

lemma two (hx : Thrum G x) (hy : Thrum G y) (hxy : bracket G x y ≐ d)
    (hd : Ev (d ≠ 0)) (he : d ≺ 1) : Pluck G d x y Shop.up :=
  pluck hx hy hx.up_size hxy hx.time hy.time (by ugrow [he, hxy, hx.up_time]) hd (by ugrow [he])

lemma three (hx : Thrum G x) (hy : Thrum G y) (hz : Thrum G z)
    (hxy : bracket G x y ≐ d) (hxz : bracket G x z ≐ d) (hyz : bracket G y z ≐ d)
    (hd : Ev (d ≠ 0)) : Pluck G d x y z :=
  pluck hx hy hz.size hxy hxz hyz (by ugrow [hd, hz.null]) hd Bound.rfl

end Thrum

/-! ## First-order differences -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In the order "one minus two". -/
def Sec (b : Hy ℝ) (x y : Hy E) (v : E) : Prop :=
  b⁻¹ • (x - y) ↝ₛ v

namespace Sec

variable {b : Hy ℝ} {x y z : Hy E} {v w : E}

lemma near (h : Sec b x y v) : b⁻¹ • (x - y) ↝ₛ v := h

lemma of_eq (h : Ev (x = y)) : Sec b x y 0 := by
  apply (Near.const 0).congr
  filter_upwards [h] with i hi
  rw [hi, sub_self, smul_zero]

lemma refl (x : Hy E) : Sec b x x 0 := of_eq (.of_forall rfl)

lemma like {x' y' : Hy E} (h : Sec b x y v) (he : Ev (x - y = x' - y')) : Sec b x' y' v := by
  apply h.near.congr
  filter_upwards [he] with i hi
  rw [hi]

lemma symm (h : Sec b x y v) : Sec b y x (-v) :=
  h.near.neg.congr (.of_forall (by intro; rw [←smul_neg, neg_sub]))

lemma trans (h : Sec b x y v) (g : Sec b y z w) : Sec b x z (v + w) :=
  (h.near.add g.near).congr (.of_forall (by intro; rw [← smul_add, sub_add_sub_cancel]))

lemma diff (h : Sec b x y v) (g : Sec b z y w) : Sec b x z (v - w) := by
  rw [sub_eq_add_neg]
  exact h.trans g.symm

lemma paste (h : Sec b x y v) (g : Sec b z x 0) : Sec b z y v := by
  simpa only [zero_add] using g.trans h

lemma right (h : Sec b x y v) (g : Sec b y z 0) : Sec b x z v := by
  simpa only [add_zero] using h.trans g

lemma add {x' y' : Hy E} (h : Sec b x y v) (g : Sec b x' y' w) :
    Sec b (x + x') (y + y') (v + w) :=
  (h.near.add g.near).congr (.of_forall (by intro; rw [← smul_add, add_sub_add_comm x x']))

lemma little (h : ‖x - y‖ ≺ b) : Sec b x y 0 :=
  near0.mpr (by vgrow [h])

lemma small {d} (h : y ≋[d] x) (hd : d ≺ b) : Sec b x y 0 :=
  little (h.symm.est.trans_strict hd)

lemma close (h : Sec b x y v) (hb : Ev (b ≠ 0)) : x ≋[b] y := by
  have g := h.near.shB
  simp only [norm_smul] at g
  unfold Close
  ugrow [g, hb]

lemma shadow (h : Sec b x y v) (hb : Ev (b ≠ 0)) (ht : b ≺ 1) (hy : y ↝ₛ w) : x ↝ₛ w :=
  (h.close hb).symm.near hy ht

lemma via (hb : Ev (b ≠ 0)) (hz : z ↝ₛ v) (he : Ev (x - y = b • z)) : Sec b x y v := by
  apply hz.congr
  filter_upwards [hb, he] with i hi g
  rw [g, inv_smul_smul₀ hi]

lemma nudge (hb : Ev (b ≠ 0)) (hz : z ↝ₛ v) :
    Sec b (y + b • z) y v :=
  via hb hz (.of_forall (add_sub_cancel_left ..))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma prod {x' y' : Hy F} {v' : F} (h : Sec b x y v) (g : Sec b x' y' v') :
    Sec b (x, x') (y, y') (v, v') :=
  h.near.prodMk g.near

@[elab_without_expected_type]
lemma cd {f : E → F} (h : Sec b x y v) (hx : x ↝ₛ w) (hy : y ↝ₛ w) (hf : ContDiffAt ℝ 1 f w) :
    Sec b (f x) (f y) (fderiv ℝ f w v) :=
  hf.tendsCAt.tendsto_smul_sub hy.tendsto hx.tendsto h.near.tendsto

end Sec
end

/-! ## Bend calculation -/

lemma Wide.ev {w : Hy (V 3)} {v} (h : Wide v) (hw : w ↝ₛ v) : Ev (Wide w) := by
  rcases h with h|h
  · exact ((hw.apply 0).ev_ne (.const 0) h).mono (fun e => Or.inl e)
  · exact ((hw.apply 1).ev_ne (.const 0) h).mono (fun e => Or.inr e)

lemma Scoped.tooth_near {G T} (h : Scoped G T)
    {g : Hy (Mat 4 4)} {t : Hy (V 4)} {W : Hy (V 3)} {v}
    (hg : g ↝ₛ G) (ht : t ↝ₛ T) (hW : W ↝ₛ v) (hv : Wide v) :
    tooth g t W ↝ₛ tooth G T v :=
  ((((hg.prodMk ht).prodMk hW).map_nhds (h.ctD hv.ne) |>.map_nhds
      continuous_rad.continuousAt).inv (rad_eq_zero.not.mpr (h.speed_ne hv))).smul (.const north)

/-- Common limiting data: metric, clock, and intended spatial direction `W`. -/
structure Bend (b : Hy ℝ) (g : Hy (Mat 4 4)) (t : Hy (V 4)) (W : Hy (V 3)) where
  G : Mat 4 4
  T : V 4
  v : V 3
  field : g ↝ₛ G
  clock : t ↝ₛ T
  course : W ↝ₛ v
  ok : Scoped G T
  wide : Wide v
  live : Ev (Scoped g t)
  nz : Ev (b ≠ 0)
  tiny : b ≺ 1

namespace Bend

variable {b : Hy ℝ} {g : Hy (Mat 4 4)} {t : Hy (V 4)} {W : Hy (V 3)}

structure Plume (k : Bend b g t W) (p w : Hy (V 3)) (c : ℝ) : Prop where
  size : ‖p‖ ≐ 1
  throws : Ev (Throws g p w)
  offset : Sec b w W (c • tooth k.G k.T k.v)

namespace Plume

variable {k : Bend b g t W} {p w q z : Hy (V 3)} {c d : ℝ}
  (h : k.Plume p w c)
include h

lemma near : w ↝ₛ k.v :=
  h.offset.shadow k.nz k.tiny k.course

lemma wide : Ev (Wide w) := k.wide.ev h.near

lemma freq : (scopeAt g t).freq g p ≐ 1 := by
  obtain ⟨a, ha, hn⟩ := near_app h.size
  exact Near.shA (Vertex.tendsto_freq (k.ok.tendsto_scope k.field k.clock)
    k.field ha k.ok.sliced hn) (k.ok.seat.freq_pos hn).ne'

lemma sec (j : k.Plume q z d) :
    Sec b ((scopeAt g t).view g p) ((scopeAt g t).view g q)
      ((c - d) • dir (toothD k.G k.T k.v)) := by
  have s := (Sec.refl (g, t)).prod (h.offset.diff j.offset)
  rw [←sub_smul, tooth, show ∀ a r : ℝ,
    ((0 : (Mat 4 4 × V 4)), a • r • north) = a • r • ((0 : (Mat 4 4 × V 4)), north) from by
      intros; rw [smul_smul, smul_smul]; exact Prod.ext (smul_zero _).symm rfl] at s
  have he := s.cd ((k.field.prodMk k.clock).prodMk h.near)
    ((k.field.prodMk k.clock).prodMk j.near) (k.ok.cd k.wide.ne)
  rw [map_smul, map_smul] at he
  apply he.like
  filter_upwards [k.live, h.throws, j.throws] with i hk hi hj using congrArg₂ (·-·)
    (hk.view hi).symm (hk.view hj).symm

lemma gap (j : k.Plume q z d) (hne : c ≠ d) :
    bracket g (wav g p) (wav g q) ≐ b^2 := by
  have hr := ((h.sec j).near.map_nhds continuous_rad.continuousAt).shA (rad_eq_zero.not.mpr
    (smul_ne_zero (sub_ne_zero.mpr hne) (dir_eq_zero.not.mpr (k.ok.speed_ne k.wide))))
  simp only [rad_smul] at hr
  have he : Ev (bracket g (wav g p) (wav g q) =
    (rad ((scopeAt g t).view g p - (scopeAt g t).view g q)^2 *
      ((scopeAt g t).freq g p * (scopeAt g t).freq g q / 2))) := by
    filter_upwards [k.live, h.throws, j.throws] with i hk hi hj using wedge hk.seat hi.nonzero hj.nonzero
  ugrow [hr, h.freq, j.freq, he, k.nz]

lemma turn {w' : Hy (V 3)} {s : Hy ℝ} {r : ℝ} (j : k.Plume q z d)
    (hw : w' ↝ₛ k.v) (hs : s ↝ₛ r) (hr : |r|=1) :
    Sec b ((roost g t s w').view g p) ((roost g t s w').view g q)
      ((c - d) • r • side) := by
  have hm : (roll g t s w')ᵀ ↝ₛ (roll k.G k.T r k.v)ᵀ :=
    (k.ok.tendsto_roll k.field k.clock hs hw k.wide).matrix_transpose
  have hv : dir (toothD k.G k.T k.v) = r • (roll k.G k.T r k.v *ᵥ side) := by
    rw [roll, spin_side, smul_smul, ←sq, ←sq_abs, hr, one_pow, one_smul]
  have h0 := (h.sec j).near
  rw [hv] at h0
  have he := hm.tendsto.matrix_mulVec h0.tendsto
  rw [mulVec_smul, mulVec_smul, mulVec_mulVec, k.ok.roll_good k.wide hr, one_mulVec] at he
  unfold Sec roost
  simp only [Vertex.view_turn, ←mulVec_sub, ←mulVec_smul]
  exact he

end Plume
end Bend

/-! ## In a chamber -/

section
variable [Console] [Tuned] {θ b d : Hy ℝ} {x y : Hy (V 4)} {t : ℝ}

lemma hub_scoped (t) : Scoped (hub t) (erect (hub t)) := by
  refine ⟨plumb t, ?_, (plumb t).erect_pos⟩
  rw [(plumb t).erect_unit]; exact neg_neg_of_pos zero_lt_one

lemma Central.scoped (hx : Central x) (hθ : θ ↝ₛ 0) : Ev (Scoped (M θ x) (Z θ x)) := by
  obtain ⟨t, ht⟩ := hx.here
  have hn := ht.z hθ
  have hg : bil (M θ x) (Z θ x) (Z θ x) ↝ₛ -1 := by
    nth_rw 1 [← (plumb t).erect_unit]
    exact (ht.m_look hθ).tendsto.bil hn hn
  filter_upwards [hx.plumb_at hθ, (hn.apply 0).ev_pos (plumb t).erect_pos,
    hg.ev_lt (.const 0) (neg_neg_of_pos zero_lt_one)] with i hi ha hb using ⟨hi, hb, ha⟩

def Here.bend (hx : Here x t) (hθ : θ ↝ₛ 0)
    {W : Hy (V 3)} {v} (hW : W ↝ₛ v) (hv : Wide v) (hn : Ev (b ≠ 0)) (hb : b ≺ 1) :
    Bend b (M θ x) (Z θ x) W :=
  ⟨_, _, _, hx.m_look hθ, hx.z hθ, hW, hub_scoped t, hv, hx.center.scoped hθ, hn, hb⟩

lemma Central.thrum (hx : Central x) (hθ : θ ↝ₛ 0) {p : Hy (V 3)} (hp : ‖p‖ ≐ 1) :
    Thrum (M θ x) (wav (M θ x) p) := by
  obtain ⟨t, ht⟩ := hx.here
  obtain ⟨q, hq, hn⟩ := near_app hp
  have hmg := ht.m_look hθ
  have hk := (hmg.prodMk hq).map_nhds (cd_wav (n := 1) (plumb t).sliced hn).continuousAt
  have lift {a} {v : Hy (V 4)} (ha : v ↝ₛ a) : lifted (M θ x) v ↝ₛ lifted (hub t) a :=
    ((hmg.tendsto.matrix_inv (plumb t).sliced.det_ne).matrix_mulVec ha).neg
  have vert {a} {v : Hy (V 4)} (ha : v ↝ₛ a) :
      bracket (M θ x) v Shop.up ↝ₛ bracket (hub t) a Shop.up :=
    ha.tendsto.dotProduct (lift (.const Shop.up))
  have hs := (hx.plumb_at hθ).mono (fun h => h.sliced)
  refine ⟨hs, ?_, (lift hk).shB, (vert hk).shA ?_, (lift (.const Shop.up)).shB, (vert (.const Shop.up)).shR⟩
  · filter_upwards [hs, hq.ev_ne (.const 0) hn] with i hi hp
    rw [bracket, lifted, raise_wav hi hp, dotProduct_neg, dotProduct_smul, wav_tang hi hp, smul_zero, neg_zero]
  · rw [bracket_comm (plumb t).sliced, bracket, Shop.up, single_one_dotProduct,
      lifted, raise_wav (plumb t).sliced hn, Pi.neg_apply, Pi.smul_apply, tang_time, smul_eq_mul, mul_one]
    exact (neg_pos.mpr (aff_neg (plumb t).sliced hn)).ne'
end

def Stroke.tip (s : Stroke) : Half → V 4
  | .future => s.i
  | .past => s.j

def Stroke.note (s : Stroke) (h : Half) := sp (s.tip h)

def Stroke.swipe (s : Stroke) (G : Mat 4 4) (h : Half) :=
  s.r • Bichar.vel G (s.note h)

lemma Close.tip {s t : Hy Stroke} {d} (h : s ≋[d] t) (i : Hy Half) :
    s.tip i ≋[d] t.tip i := by
  have hs : Ev (i=.future) ∨ Ev (i=.past) :=
    ev_or.mp (.of_forall (by intro; cases i <;> simp))
  rcases hs with hs|hs
  · apply h.snd.fst.like
    filter_upwards [hs] with j e
    rw [e]; rfl
  · apply h.snd.snd.like
    filter_upwards [hs] with j e
    rw [e]; rfl

lemma ice_note (G v i) : (ice G v).note i = puller G v := by
  cases i <;> exact sp_wav ..

variable [Console] [Tuned] {θ d : Hy ℝ} {x : Hy (V 4)} {v : Hy (V 3)}

/-- Tangent on a leg vs intended displacement. -/
lemma Ticket.swipe (k : Ticket θ x d v) {z : Hy (V 4)} (hz : x ≋[d] z) (h : Hy Half) :
    ‖(sail (M θ) x d v).note h‖ ≐ 1 ∧
    v ≋[d] (sail (M θ) x d v).swipe (M θ z) h := by
  obtain ⟨tt, hx⟩ := k.center.here
  obtain ⟨a, ha, hn⟩ := near_app k.weight
  have hg := hx.m_look k.tune
  have hp := (hg.prodMk ha).map_nhds ((plumb tt).cd_puller (n := 1) hn).continuousAt
  have hr := (hg.prodMk ha).map_nhds ((plumb tt).cd_height (n := 1) hn).continuousAt
  have hn' := (plumb tt).pull_ne hn
  have hc := k.center.m_close k.tune k.short.sh0 hz .rfl
  have hc' : puller (M θ x) v ≋[d] (sail (M θ) x d v).note h :=
    (Close.of_eq (.of_forall (ice_note _ _ h).symm)).trans (k.frozen.symm.tip h).spV
  refine ⟨(hc'.near hp k.short.sh0).shS hn', ?_⟩
  have hclose : (height (M θ x) v, M θ x, puller (M θ x) v) ≋[d]
      ((sail (M θ) x d v).r, M θ z, (sail (M θ) x d v).note h) :=
    k.frozen.symm.fst.pair (hc.pair hc')
  have hf := hr.prodMk (hg.prodMk hp)
  have hd : ContDiffAt ℝ 1 (fun y => y.1 • Bichar.vel y.2.1 y.2.2)
      (height (hub tt) a, hub tt, puller (hub tt) a) :=
    contDiffAt_fst.smul (contDiffAt_snd.shopAt (cd_vel (plumb tt).sliced hn'))
  exact (hclose.cd hf (hclose.near hf k.short.sh0) hd).congr
    (by filter_upwards [k.center.plumb_at k.tune, ha.ev_ne (.const 0) hn] with j p q using p.vel_pull q)
    (.of_forall rfl)

end Branching.Rig.Shop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
