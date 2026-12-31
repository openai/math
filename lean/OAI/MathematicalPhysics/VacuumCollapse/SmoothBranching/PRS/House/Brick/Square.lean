module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Make
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Dose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Weather
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Valve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Snow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick.Oven.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCollared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.CameraFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardHouseTiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeLp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Auxiliary stabilization

We prove `Valve` and the main Brick result.

* First, in Cartesian variables, we give an estimate for displacement-level
  sensing, a split criterion for shutting off negligible errors and
  the gauge wave conversion (without actuator).
* Then we tune the slots. At a station we install the operators,
  using both chamber and Cartesian variables.
* Finally we assemble.
-/

/-!
# Displacement-level sensing

Even when applying an actuator to linearized gauge error (a
first-order operator), the output can be paid for by displacement
of the metric variation. The sensor tests have adjoints supported
in a single slab's footprint. On this footprint we can control *one*
jet of the background thanks to the weight condition. There is no
second jet required in the adjoint; the principal symbol of the
gauge error is zeroth order in background derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow

section

open _root_.Set _root_.Filter MeasureTheory Cyl EAlg WJ Ultra Ultra.Budget
open Render (VField rj1)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "T" => Ten ℝ
local notation "I" => Fin 4
local notation "X4" => V 4
local notation "M" => Mat 4 4

namespace Acoustics

/-! ## Sensor footprints -/

def ear (B : Box) (p : ℕ) : Set X4 :=
  {y | y 0 ∈ Icc 0 (shift p) ∧ rad (sp y) ∈ Icc (2 * B.δ) 0.115}

def room (p : ℕ) : Set X4 :=
  {y | y 0 ∈ Icc 0 (shift p) ∧ rad (sp y) ≤ 0.130}

lemma ear_room (B : Box) (p : ℕ) : ear B p ⊆ room p :=
  fun _ h => ⟨h.1, h.2.2.trans (by norm_num)⟩

lemma compact_room (p : ℕ) : IsCompact (room p) :=
  (Storm.compact_cell _).of_isClosed_subset
    ((isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_le (continuous_rad.comp continuous_sp) continuous_const))
    fun y h => ⟨h.1, mem_closedBall_zero_iff.mpr
      ((norm_le_rad _).trans (h.2.trans (by norm_num)))⟩

lemma ear_closed (B : Box) (p : ℕ) : IsClosed (ear B p) :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter
    (isClosed_Icc.preimage (continuous_rad.comp continuous_sp))

/-! ## Chamber formulas -/

local notation:max "frame " b:arg => lensX (putAt b)

def panel (b : Bool) (y : X4) : Mat 4 4 := (frame b y)⁻¹

lemma panel_cd (b : Bool) : ContDiff ℝ ∞ (panel b) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (contDiff_outX b).contDiffAt.matrix_inv (outX_det b y)

lemma room_pd (b : Bool) (i : I) {f : Fabric} (hf : IsCd 1 f) (y : X4) :
    pd i (f ∘ putAt b) y = ∑ j, frame b y j i • (rj1 f (putAt b y)).2 j := by
  have hn := putAt_ne b y
  rw [pd_comp ((hf.contDiffAt hn).differentiableAt one_ne_zero)
    ((contDiff_putAt b).differentiable (by decide) y)]
  rw [fderiv_apply_eq_sum_pd]
  apply Finset.sum_congr rfl
  intro j _
  rw [lensX, Matrix.smul_apply, jacmat_apply, smul_eq_mul, Render.rj1_eq]
  dsimp only [rpd]
  rw [smul_smul, mul_comm (rad _)⁻¹, mul_assoc, inv_mul_cancel₀ (rad_pos_iff.mpr hn).ne', mul_one]

lemma hall_pd (b : Bool) (j : I) {f : Fabric} (hf : IsCd 1 f) (y : X4) :
    ∑ i, panel b y i j • pd i (f ∘ putAt b) y = (rj1 f (putAt b y)).2 j := by
  have c : frame b y * panel b y = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (outX_det b y))
  simp only [room_pd b _ hf, Finset.smul_sum, smul_smul, mul_comm (panel b y _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, c]
  simp [Matrix.one_apply]

/-! ## Coefficients of adjoint -/

def needle (i : I) (A : M) : T →L[ℝ] Jet1 T :=
  ContinuousLinearMap.prod 0
    (ContinuousLinearMap.pi fun j => A i j • ContinuousLinearMap.id ℝ T)

lemma needle_cd (i : I) : ContDiff ℝ ∞ (needle i) := by
  let f : M →ₗ[ℝ] (T →L[ℝ] Jet1 T) :=
    { toFun := needle i
      map_add' := fun A B => ContinuousLinearMap.ext fun x =>
        Prod.ext (zero_add (0:T)).symm (funext fun j => add_smul (A i j) (B i j) x)
      map_smul' := fun r A => ContinuousLinearMap.ext fun x =>
        Prod.ext (smul_zero r).symm (funext fun j => (smul_smul r (A i j) x).symm) }
  exact f.toContinuousLinearMap.contDiff

def rod (d : X4 × Jet1 T) := fderiv ℝ (gaugeFiber d.1) d.2

lemma rod_cd (d : X4 × Jet1 T) (h : (mat d.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ rod d := by
  exact fderiv_gaugeFiber_cd contDiffAt_fst contDiffAt_snd h

lemma rod_head (d : X4 × Jet1 T) (h : (mat d.2.1).det ≠ 0)
    (v : I → T) :
    rod d (0, v) = rod (0, d.2.1, 0) (0, v) := by
  exact (fderiv_gaugeFiber d.1 h v).trans
    (fderiv_gaugeFiber 0 (g := (d.2.1, 0)) h v).symm

def bottom (q : X4 × X4 × Jet1 T) : T →L[ℝ] ℝ :=
  dotProductB q.1 ∘L rod q.2 ∘L ContinuousLinearMap.inl ℝ _ _

def top (i : I) (q : X4 × T × M) : T →L[ℝ] ℝ :=
  dotProductB q.1 ∘L rod (0, q.2.1, 0) ∘L needle i q.2.2

lemma bottom_cd (q : X4 × X4 × Jet1 T) (h : (mat q.2.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ bottom q := by
  unfold bottom
  apply ContDiffAt.clm_comp
  · exact (dotProductB (n := I)).contDiff.contDiffAt.comp _ contDiffAt_fst
  exact ((rod_cd _ h).comp _ contDiffAt_snd).clm_comp contDiffAt_const

lemma top_cd (i : I) (q : X4 × T × M) (h : (mat q.2.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (top i) q := by
  unfold top
  apply ContDiffAt.clm_comp
  · exact (dotProductB (n := I)).contDiff.contDiffAt.comp _ contDiffAt_fst
  apply ContDiffAt.clm_comp
  · exact (rod_cd (0,q.2.1,0) h).comp (f := fun q => (0,q.2.1,0)) q
      (contDiffAt_const.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const))
  exact (needle_cd i).contDiffAt.comp _ contDiffAt_snd.snd

section

variable (b : Bool) (τ d : VField) (g : Fabric)

def headData (y : X4) := (τ y, g (putAt b y), panel b y)
def tailData (y : X4) := (τ y, d (putAt b y), rj1 g (putAt b y))
def principal (i : I) := top i ∘ headData b τ g
def lower := bottom ∘ tailData b τ d g

def density (y : X4) : T →L[ℝ] ℝ :=
  lower b τ d g y - ∑ i, pd i (principal b τ g i) y

lemma principal_zero (i : I) {y} (h : τ y = 0) : principal b τ g i y = 0 := by
  simp [principal, top, headData, h]

lemma density_zero (y) (h : τ =ᶠ[𝓝 y] 0) : density b τ d g y = 0 := by
  have l : lower b τ d g y = 0 := by simp [lower, tailData, bottom, h.self_of_nhds]
  have s (i : I) : pd i (principal b τ g i) y = 0 := by
    have e : principal b τ g i =ᶠ[𝓝 y] 0 :=
      h.mono fun _ hz => principal_zero _ _ _ _ hz
    simp [pd, e.fderiv_eq]
  simp [density, l, s]

end

structure Read (B : Box) (p : ℕ) (τ d : VField) (g : Fabric) : Prop where
  test : B.Tester p τ
  damp : IsCd 0 d
  metric : IsCd 1 g
  good : Good g
  echo : Echo p g
  echoD : Echo p d

lemma room_cd (b : Bool) {f : Fabric} (hf : IsCd 1 f) : ContDiff ℝ 1 (f ∘ putAt b) :=
  contDiff_iff_contDiffAt.mpr fun y => (hf.contDiffAt (putAt_ne b y)).comp y
    ((contDiff_putAt b).contDiffAt.of_le (by decide))

lemma lin_cont {d : VField} {g f : Fabric} (hd : IsCd 0 d) (hg : IsCd 1 g)
    (h : Good g) (hf : IsCd 1 f) {x : X4} (hx : x ≠ 0) :
    ContinuousAt (lin d g f) x := by
  exact ((lin_isCd h hd hg hf).contDiffAt hx).continuousAt

namespace Read

variable {B : Box} {p : ℕ} {τ d : VField} {g : Fabric}
    (h : Read B p τ d g) (b : Bool)
include h

lemma det (y) : (mat (g (putAt b y))).det ≠ 0 :=
  Render.det_ne_of_good h.good (putAt_ne b y)

lemma head_cd : ContDiff ℝ 1 (headData b τ g) :=
  (h.test.1.of_le (by decide)).prodMk
    ((room_cd b h.metric).prodMk ((panel_cd b).of_le (by decide)))

lemma principal_cd (i : I) : ContDiff ℝ 1 (principal b τ g i) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    ((top_cd i (headData b τ g y) (h.det b y)).of_le (by decide)).comp y
      (h.head_cd b).contDiffAt

lemma zero {y} (hy : y ∉ ear B p) : density b τ d g y = 0 := by
  apply density_zero
  filter_upwards [(ear_closed B p).isOpen_compl.mem_nhds hy] with z hz
  exact not_not.mp fun ne => hz (h.test.2 ne)

lemma split {f : Fabric} (hf : IsCd 1 f) (y : X4) :
    τ y ⬝ᵥ lin d g f (putAt b y) =
      lower b τ d g y (f (putAt b y)) +
        ∑ i, principal b τ g i y (pd i (f ∘ putAt b) y) := by
  let x := putAt b y
  let w i := needle i (panel b y) (pd i (f ∘ putAt b) y)
  have jet : rj1 f x = (f x, 0) + ∑ i, w i := by
    apply Prod.ext
    · rw [Prod.fst_add, Prod.fst_sum]
      exact (by simp : f x = f x + ∑ _ : I, (0:T))
    funext j
    rw [Prod.snd_add, Prod.snd_sum, zero_add, Finset.sum_apply]
    exact (hall_pd b j hf y).symm
  rw [lin, puncture_eq _ (putAt_ne b y)]
  change dotProductB (τ y) (rod (d x, rj1 g x) (rj1 f x)) = _
  rw [jet, map_add, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (dotProductB (τ y)) (rod_head (d x, rj1 g x) (h.det b y) (w i).2)

lemma compact {u : X4 → ℝ} (hz : ∀ y, τ y = 0 → u y = 0) : HasCompactSupport u :=
  .of_support_subset_isCompact (compact_room p) fun _ hy =>
    ear_room B p (h.test.2 (fun e => hy (hz _ e)))

lemma ibp {f : Fabric} (hf : IsCd 1 f) :
    (∫ y, τ y ⬝ᵥ lin d g f (putAt b y)) =
      ∫ y, density b τ d g y (f (putAt b y)) := by
  let w i y := principal b τ g i y ((f ∘ putAt b) y)
  have eqn y : density b τ d g y (f (putAt b y)) =
      τ y ⬝ᵥ lin d g f (putAt b y) - ∑ i, pd i (w i) y := by
    rw [h.split b hf, density, sub_apply, sum_apply]
    simp only [w, fun i => pd_clm_apply (i := i)
      ((h.principal_cd b i).differentiable one_ne_zero y)
      ((room_cd b hf).differentiable one_ne_zero y), Finset.sum_add_distrib]
    rw [add_sub_add_right_eq_sub]
    rfl
  have L : Continuous (fun y => lin d g f (putAt b y)) :=
    continuous_iff_continuousAt.mpr fun y =>
      (lin_cont h.damp h.metric h.good hf (putAt_ne b y)).comp
        (contDiff_putAt b).continuous.continuousAt
  have l := (h.test.1.continuous.dotProduct L).integrable_of_hasCompactSupport (μ := volume)
    (h.compact (fun y e => by rw [e, zero_dotProduct]))
  have wc i : HasCompactSupport (w i) := h.compact fun y e => by
    unfold w
    rw [principal_zero b τ g i e, zero_apply]
  have wr i : ContDiff ℝ 1 (w i) := (h.principal_cd b i).clm_apply (room_cd b hf)
  have wi i : Integrable (pd i (w i)) :=
    ((wr i).pd i (m := 0) (by decide)).continuous.integrable_of_hasCompactSupport
      ((wc i).fderiv_apply ℝ _)
  simp only [eqn, integral_sub l (integrable_finsetSum _ (fun i _ => wi i)),
    integral_finsetSum _ (fun i _ => wi i), fun i => Weak.integral_pd (wr i) (wc i) i,
    Finset.sum_const_zero, sub_zero]

omit h in
lemma rotate_lin (j : ℤ) (f : Fabric) :
    lin (recenter j d) (recenter j g) (recenter j f) = recenter j (lin d g f) := by
  exact lin_dilate (r := 2 ^ j) (by positivity) d g f

lemma sheet (m : ℤ) {f : Fabric} (hf : IsCd 1 f) :
    Box.sample p τ (lin d g f) b m =
      ∫ y in room p, density b τ d g y ((recenter (m*p) f) (putAt b y)) := by
  have eqn : lin d g (recenter (m*p) f) = recenter (m*p) (lin d g f) := by
    have ed : recenter (m*p) d = d := funext (h.echoD.int_mul m)
    have eg : recenter (m*p) g = g := funext (h.echo.int_mul m)
    rw [← rotate_lin, ed, eg]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, ← h.ibp b (hf.recenter _), eqn]
  · simp only [Box.sample, ← shift_mul, putAt_dy]
    rfl
  intro y hy
  rw [h.zero b (fun z => hy (ear_room B p z)), zero_apply]

omit h in
lemma face {y : X4} (hy : rad (sp y) ≤ 0.115) (a : Bool)
    (hx : putAt b y ∈ zone a 0.130) : b = a := by
  by_contra e
  have : a = !b := by cases a <;> cases b <;> first | rfl | contradiction
  rw [this, zone_other (by norm_num [mem_Icc])] at hx
  exact not_le.mpr (by norm_num) (hx.trans hy)

variable {f : Fin 2 → Fabric} {z : Circle}

omit h in
lemma drift (ht : Twists p z f)
    (a : Bool) (hs : ∀ i, Function.support (f i) ⊆ zone a 0.130)
    {y : X4} (hy : rad (sp y) ≤ 0.115)
    (m : ℤ) (i) :
    ‖(recenter (m*p) (f i)) (putAt b y)‖ ≤
      ‖f 0 (putAt a y)‖ + ‖f 1 (putAt a y)‖ := by
  rw [ht.int_mul m i, cscale_apply, Finset.sum_apply]
  suffices ‖∑ j, cscaleMat ↑(z ^ m) i j • f j (putAt b y)‖ ≤ ∑ j, ‖f j (putAt a y)‖ by
    simpa only [Fin.sum_univ_two, Pi.smul_apply] using this
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : f j (putAt b y) = 0
  · rw [h, smul_zero, norm_zero]; exact norm_nonneg _
  rw [face b hy a (hs j h), norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((abs_cscaleMat_le ..).trans (Circle.norm_coe _).le)

def volumeRoot (p : ℕ) := Real.sqrt ((volume.restrict (room p)).real univ)

lemma bound (ht : Twists p z f) (hf : ∀ i, IsCd 1 (f i))
    (a : Bool) (hs : ∀ i, Function.support (f i) ⊆ zone a 0.130)
    {A C : ℝ} (ha : ∀ i, displacement p a (f i) ≤ A)
    (hc : 0 ≤ C) (he : ∀ y ∈ ear B p, ‖density b τ d g y‖ ≤ C)
    (m : ℤ) (i) :
    |Box.sample p τ (lin d g (f i)) b m| ≤ volumeRoot p * (C * (A+A)) := by
  let μ := volume.restrict (room p)
  have : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact (compact_room p).measure_lt_top⟩
  have h2 i : Gauge.L2 μ (f i ∘ putAt a) A :=
    (Gauge.ball.lof_integrable_sq
      ((((room_cd a (hf i)).continuous.norm.pow 2).continuousOn).integrableOn_compact
        (compact_room p))).lmono (ha i)
  have pair : Gauge.L2 μ (fun y => ‖f 0 (putAt a y)‖ + ‖f 1 (putAt a y)‖) (A+A) :=
    (h2 0).lpair (h2 1) (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact le_rfl)
  rw [h.sheet b m (hf i), ← Real.norm_eq_abs]
  apply Gauge.ball.lintegral
  apply Gauge.ball.lto1
  refine pair.lscale hc (fun y => ?_)
  by_cases hy : y ∈ ear B p
  · rw [Real.norm_eq_abs (‖_‖ + _), abs_of_nonneg (by positivity)]
    exact ((density b τ d g y).le_opNorm _).trans
      (mul_le_mul (he y hy) (drift b ht a hs hy.2.2 m i) (norm_nonneg _) hc)
  rw [h.zero b hy, zero_apply, norm_zero]; positivity

end Read

/-! ## Cost of the density

After a chain rule the coefficient is continuous in the chamber
point, radial background one-jet, and damping. No derivatives of
the latter show up. We will apply on level-1 halos.
-/

abbrev Sample := V 4 × Jet1 (Ten ℝ) × V 4

def center (b : Bool) (τ : VField) (q : Sample) :=
  (τ q.1, q.2.1.1, panel b q.1)

def slope (b : Bool) (τ : VField) (i : I) (q : Sample) :=
  (pd i τ q.1, ∑ j, frame b q.1 j i • q.2.1.2 j, pd i (panel b) q.1)

def coef (b : Bool) (τ : VField) (q : Sample) : T →L[ℝ] ℝ :=
  bottom (τ q.1, q.2.2, q.2.1) -
    ∑ i, fderiv ℝ (top i) (center b τ q) (slope b τ i q)

lemma Read.coef_eq {B : Box} {p : ℕ} {τ d : VField} {g : Fabric}
    (h : Read B p τ d g) (b : Bool) (y : X4) :
    coef b τ (y, rj1 g (putAt b y), d (putAt b y)) = density b τ d g y := by
  symm
  apply congrArg₂ (· - ·) rfl (Finset.sum_congr rfl ?_)
  intro i _
  rw [principal, pd_comp ((top_cd i (headData b τ g y) (h.det b y)).differentiableAt (by decide))
    ((h.head_cd b).differentiable one_ne_zero y)]
  have da := h.test.1.differentiable (by decide) y
  have db := (room_cd b h.metric).differentiable one_ne_zero y
  have dc := (panel_cd b).differentiable (by decide) y
  have e : pd i (headData b τ g) y =
      (pd i τ y, pd i (fun y => ((g ∘ putAt b) y, panel b y)) y) :=
    pd_prodMk da (db.prodMk dc)
  rw [e, pd_prodMk db dc, room_pd b i h.metric]
  rfl

lemma coef_cont (b : Bool) {τ : VField} (h : ContDiff ℝ ∞ τ)
    (q : Sample) (hq : (mat q.2.1.1).det ≠ 0) : ContinuousAt (coef b τ) q := by
  have cen : Continuous (center b τ) :=
    (h.continuous.comp continuous_fst).prodMk
      (continuous_snd.fst.fst.prodMk ((panel_cd b).continuous.comp continuous_fst))
  have sl (i : I) : Continuous (slope b τ i) := by
    apply ((h.pd i (m := 0) (by decide)).continuous.comp continuous_fst).prodMk
    apply Continuous.prodMk _ (((panel_cd b).pd i (m := 0) (by decide)).continuous.comp continuous_fst)
    apply continuous_finsetSum
    intro j _
    exact (((contDiff_outX b).continuous.matrix_elem j i).comp continuous_fst).smul
      ((continuous_apply j).comp continuous_snd.fst.snd)
  unfold coef
  apply ContinuousAt.sub
  · exact (bottom_cd (τ q.1, q.2.2, q.2.1) hq).continuousAt.comp
      (f := fun w : Sample => (τ w.1, w.2.2, w.2.1))
      (((h.continuous.comp continuous_fst).prodMk
        (continuous_snd.snd.prodMk continuous_snd.fst)).continuousAt)
  apply tendsto_finsetSum
  intro i _
  have t := top_cd i (center b τ q) hq
  exact ((t.fderiv_right (m := 0) (by decide)).continuousAt.comp cen.continuousAt).clm_apply
    (sl i).continuousAt

/-- Sufficient first-jet control at actuator footprints. -/
structure Smoke (B : Hy Box) (p : Hy ℕ) (d : Hy VField) (g : Hy Fabric) : Prop where
  box : Std 1 B
  ticks : Std 1 p
  play : Ev (B.Playing p)
  damp : Ev (IsCd 0 d)
  metric : Ev (IsCd 1 g)
  good : Ev (Good g)
  echo : Ev (Echo p g)
  echoD : Ev (Echo p d)
  halo (b : Bool) (y : Hy (V 4)) :
    Ev (y ∈ ear B p) →
    ∃ q : Hy Sample, Ev ((mat q.2.1.1).det ≠ 0) ∧
      NearStd 1 q (y, rj1 g (putAt b y), d (putAt b y))

namespace Smoke

variable {B : Hy Box} {p : Hy ℕ} {d : Hy VField} {g : Hy Fabric}
    (h : Smoke B p d g)
include h

lemma cost (b : Bool) {τ : Hy VField} (st : Std 1 τ) (r : Ev (Read B p τ d g))
    (y : Hy X4) (hy : Ev (y ∈ ear B p)) :
    ‖density b τ d g y‖ ≲[level 1] 1 := by
  obtain ⟨_, nd, nh⟩ := h.halo b y hy
  have c := nh.map (st.map (coef b)) (filter_all _ => coef_cont b (¡r).test.1 _ ¡nd)
  exact (c.congr (r.mono (fun r => r.coef_eq b y))).bound_norm

lemma hush [Sense] : Hush p d g B := by
  intro a z f A ht hf hs ha k i
  have e : Ev (∀ i, IsCd 1 (f i)) := hf.mono (fun hf i => (hf i).of_le (by decide))
  refine Sense.listen h.ticks h.box h.play le_rfl ?_ ?_ k
  · exact filter_all _ => fun b _ hx =>
      let ⟨_, _, ex⟩ := hx
      (lin_cont ¡h.damp ¡h.metric ¡h.good ((¡e) i) (ex ▸ putAt_ne b _)).continuousWithinAt
  intro b m τ st test
  have r : Ev (Read B p τ d g) := filter_all _ =>
    ⟨¡test, ¡h.damp, ¡h.metric, ¡h.good, ¡h.echo, ¡h.echoD⟩
  obtain ⟨C, hc, hp, he⟩ := (level 1).uniform (fun y => y ∈ ear B p)
    (fun y => ‖density b τ d g y‖) (fun _ => 1) (h.cost b st r)
  simp only [abs_norm, abs_one, mul_one] at he
  have hle : Ev (|Box.sample p τ (lin d g (f i)) b m| ≤ Read.volumeRoot p * (C*(A+A))) :=
    filter_all _ => (¡r).bound b ¡ht ¡e a ¡hs ¡ha (¡hp).le ¡he m i
  ugrow [hle, (level 1).bound_one.mpr hc, (h.ticks.map Read.volumeRoot).level_bound]

end Smoke

end Acoustics

open Acoustics in
/-- At a shocked station, a displacement-level estimate. -/
theorem hush [WeatherAPI] [Sense] {D : Desk} (hw : D.RawOK)
    {B : Hy Box} (st : Std 1 B) (p : Ev (B.Playing D.p))
    {G : Hy Fabric} {R : Bool → Hy (X4 → ℝ)}
    (hs : D.GustLow G R) (hc : Cuff B R) : Hush D.p D.d G B := by
  have h := hw.report
  apply Smoke.hush
  refine ⟨st, hw.p_std, p, hw.cd_d.mono (fun e => e.of_le (by decide)),
    hs.cd, (h.warm_gust hs).good, hs.echo, hw.echo_d, ?_⟩
  intro b y hy
  have ey := hy.mono (fun e => ear_room _ _ e)
  obtain ⟨z, ez, nh⟩ := NearStd.of_compact (hw.p_std.map room)
    (filter_all _ => compact_room _) ey
  have vf {u : Hy X4} (e : Ev (u ∈ room D.p)) : Desk.fieldOfView u :=
    e.mono fun e => e.2.trans (by norm_num)
  have v := h.view_of_near (vf ey) (vf ez) nh
  refine ⟨(z, rj1 D.raw (putAt b z), D.dRaw (putAt b z)), ?_,
    nh.prod (.prod ((v.rj1 b).of_close ?_) ?_)⟩
  · exact filter_all _ => Render.det_ne_of_good ¡hw.good_raw (putAt_ne _ _)
  · exact h.rj1_raw hs b (vf ey) (hc b y (hy.mono fun e => e.2))
  apply ((nh.map_const (contDiff_putAt b).continuous).map hw.dRaw_std ?_).of_close
  · change ‖(D.d - D.dRaw) (putAt b y)‖ ≺[level 1] 1
    exact Tiny.strict_one ((hw.d_near 0).tiny_eval _)
  · exact (hw.cd_dRaw 0).mono fun e => (e.contDiffAt (putAt_ne _ _)).continuousAt

/-!
# Splitting off a half for the negligible estimate

Here the main chamber hypothesis `Half` is that there is no gauge-error
solution modulo negligible with one-sided support (we use a pair of
fields so it matches conventions in Splice). By Splice we can force
support, up to negligible error; since the actuator does preserve
support of this type and the two open halves are disjoint, on each
side we now have a solution modulo negligible. Here we use that the
actuator estimates preserve the costs of interest and we can control
the differential parts by film estimates despite the shocks.
-/

open Render (divert)

/-- The Cartesian constraint operator including actuator, on gauge errors. -/
def test (B : Box) (d : VField) (g : Fabric) (c : VField) : VField :=
  divert g (B.addCut d g c)

def Half (D : Desk) (B : Hy Box) (G : Hy Fabric) : Prop :=
  ∀ (b : Bool) (c : Hy (Fin 2 → VField)), Ev (Twists D.p 1 c) →
    (∀ i : Fin 2, CdPoly D.K (c i)) →
    Ev (∀ i, Function.support (c i) ⊆ zone b 0.130) →
    (∀ i : Fin 2, CdNegl D.K (test B D.d G (c i))) →
      ∀ i : Fin 2, CdNegl D.K (c i)

section
variable {B : Box} {p : ℕ} {b : Bool} {c d : VField} {g : Fabric}

lemma test_support (h : B.Playing p) {r : ℝ} (hr : r ∈ Icc 0.115 0.130)
    (hs : Function.support c ⊆ zone b r) :
    Function.support (test B d g c) ⊆ zone b r := by
  intro x ex
  by_contra hx
  apply ex
  by_cases hn : x = 0
  · subst x; exact Render.divert_at_zero ..
  have s : B.addCut d g c =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_diff_zone b r).mem_nhds ⟨hn,hx⟩] with y hy
    have e : c =ᶠ[𝓝 y] 0 := by
      filter_upwards [(isOpen_diff_zone b r).mem_nhds hy] with z hz
      exact not_not.mp fun n => hz.2 (hs n)
    have a : B.act c y = 0 := not_not.mp fun n => hy.2 (h.region hr hs n)
    rw [Box.addCut, Pi.add_apply, cut_congr .rfl .rfl e, (cut_linear d g).zero, a, add_zero]
  rw [test, Render.divert_congr .rfl s, (Render.divert_linear g).zero]
  rfl

lemma test_add {u v : VField}
    (eu : IsCd 1 u) (ev : IsCd 1 v)
    (au : IsCd 1 (B.addCut d g u)) (av : IsCd 1 (B.addCut d g v)) :
    test B d g (u + v) = test B d g u + test B d g v := by
  rw [test, test, test, ← (Render.divert_linear g).add au av]
  unfold Box.addCut
  rw [(cut_linear d g).add eu ev, map_add, add_add_add_comm]

/-- A continuous field supported on one side lives strictly off the rim,
as far as nonzero values are concerned. -/
lemma strict_support {r : ℝ} (hr : 0 < r) (hc : IsCd 0 c)
    (hs : Function.support c ⊆ zone b r) {y} (hy : c (putAt b y) ≠ 0) :
    rad (sp y) < r := by
  have m : Tendsto (fun t : ℝ => putAt b (t • y)) (𝓝[>] 1) (𝓝 (putAt b y)) := by
    simpa [Function.comp_def] using (((contDiff_putAt b).continuous.comp
      (continuous_id.smul continuous_const)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, e⟩ := (eventually_mem_nhdsWithin.and (m.eventually
    ((hc.contDiffAt (putAt_ne _ _)).continuousAt.eventually_ne hy))).exists
  have ht : 1 < t := ht
  have hp := zero_lt_one.trans ht
  have v := putAt_mem_zone.mp (hs e)
  rw [sp_smul, rad_smul, abs_of_pos hp] at v
  exact (mul_lt_mul_iff_right₀ hp).mp (v.trans_lt (lt_mul_of_one_lt_left hr ht))

lemma split_cost {u v : VField}
    (eu : IsCd 0 u)
    (hu : Function.support u ⊆ zone b 0.125)
    (hv : Function.support v ⊆ zone (!b) 0.125) (x) :
    ‖u x‖ ≤ ‖(u + v) x‖ := by
  by_cases h : u x = 0
  · rw [h, norm_zero]; positivity
  obtain ⟨y, _, rfl⟩ := hu h
  have e : v (putAt b y) = 0 := by
    by_contra n
    have q := (zone_other (by norm_num [mem_Icc])).mp (hv n)
    exact ((strict_support (by norm_num) eu hu h).trans_le (by norm_num)).not_ge q
  rw [Pi.add_apply, e, add_zero]

end

section

structure Wrap (D : Desk) (B : Hy Box) (G : Hy Fabric) : Prop where
  raw : D.RawOK
  std : Std 1 B
  play : Ev (B.Playing D.p)
  self : D.Fade (poly 0 D.K) G G

namespace Wrap

variable [Sense] {D : Desk} {B : Hy Box} {G : Hy Fabric}
    {u v : Hy VField} (h : Wrap D B G)
include h

lemma cost (c : CdPoly D.K u) : CdPoly D.K (B.addCut D.d G u) :=
  CdPoly.add (h.self.left.cut h.self.left.d c)
    (fun j => Sense.price h.raw.p_std h.std h.play h.self.left.level (c 0) j)

lemma test_cost (c : CdPoly D.K u) : CdPoly D.K (test B D.d G u) :=
  h.self.left.divert (h.cost c)

lemma diff (c : CdPoly D.K u) (n : CdNegl D.K (v - u)) :
    CdNegl D.K (test B D.d G v - test B D.d G u) := by
  have t := h.self.cut h.self.left.d (CdNegl.refl D.K D.d) c n
  have z : CdNegl D.K (B.act v - B.act u) :=
    fun j => (Sense.price_little h.raw.p_std h.std h.play h.self.left.level (n 0) j).congr
      (.of_forall (map_sub _ v u))
  exact h.self.divert (h.cost c)
    ((CdNegl.add t z).congr (.of_forall (add_sub_add_comm ..).symm))

lemma plus (cu : CdPoly D.K u) (cv : CdPoly D.K v) :
    Ev (test B D.d G (u + v) = test B D.d G u + test B D.d G v) :=
  filter_all _ => test_add ¡(cu.isCd 1) ¡(cv.isCd 1) ¡((h.cost cu).isCd 1)
    ¡((h.cost cv).isCd 1)

lemma split_test {b : Bool} (cu : CdPoly D.K u) (cv : CdPoly D.K v)
    (su : Ev (Function.support u ⊆ zone b 0.125))
    (sv : Ev (Function.support v ⊆ zone (!b) 0.125))
    (ne : CdNegl D.K (test B D.d G (u+v))) :
    CdNegl D.K (test B D.d G u) := by
  have c := h.test_cost cu
  apply c.negl
  intro x n
  apply (ne.congr (h.plus cu cv)).eval x
  apply n.trans (.of_le (.of_forall (norm_nonneg _)) _)
  have r : (0.125 : ℝ) ∈ Icc 0.115 0.130 := by norm_num [mem_Icc]
  exact filter_all _ => split_cost ¡(c.isCd 0)
    (test_support ¡h.play r ¡su) (test_support ¡h.play r ¡sv) x

lemma shut [Splice] (s : Half D B G) : Shut D.K D.p D.d G B := by
  intro c ec pc rc nc
  have tw : Ev (Twists D.p 1 (fun _ => c)) := by
    filter_upwards [ec] with _ e
    intro i
    have f : recenter D.p c = c := funext e
    rw [f, cscale_apply]
    fin_cases i <;> simp [cscaleMat, Fin.sum_univ_two]
  obtain ⟨L, R, lt, rt, ls, rs, lp, rp, z⟩ :=
    Splice.split h.raw.huge D.p 1 false 0.125 (.inl rfl) _ tw (fun _ => pc) (fun _ => rc)
  rw [show (0.125 : ℝ)^2 / 0.125 = 0.125 by norm_num] at rs
  simp only [sub_sub] at z
  change CdNegl D.K (test B D.d G c) at nc
  have ne (i : Fin 2) : CdNegl D.K (test B D.d G (L i + R i)) :=
    ((h.diff pc (z i).symm).add nc).congr (.of_forall (sub_add_cancel ..))
  have mono := fun b => zone_mono b (by norm_num : (0.125 : ℝ) ≤ 0.130)
  have ln := s false L lt lp (ls.mono fun e i => (e i).trans (mono _)) fun i =>
    h.split_test (lp i) (rp i) (ls.mono fun e => e i) (rs.mono fun e => e i) (ne i)
  have rn := s true R rt rp (rs.mono fun e i => (e i).trans (mono _)) fun i =>
    h.split_test (rp i) (lp i) (rs.mono fun e => e i) (ls.mono fun e => e i)
      ((ne i).congr (.of_forall (congrArg _ (add_comm ..))))
  exact ((z 0).add ((ln 0).add (rn 0))).congr (.of_forall (sub_add_cancel ..))

end Wrap

lemma Half.shut [Sense] [Splice] {D : Desk} {B : Hy Box} {G : Hy Fabric}
    (s : Half D B G) (h : D.Report) (std : Std 1 B) (play : Ev (B.Playing D.p))
    (g : D.Film (poly 0 D.K) G) :
    Shut D.K D.p D.d G B :=
  Wrap.shut ⟨h.rawOK, std, play, h.fade g (CdNegl.refl D.K G)⟩ s

end

/-!
# Gauge wave conversion

The stress side of the gauge constraint equation is converted by a
matrix depending only on the (regularized) frame and the metric
code at the point. Even at shocks this has good zeroth-order
behavior, sufficient to organize also higher-jet costs.
-/

namespace ValveProof

open Boiler
open EAlg.Reduced (normC normC_cd)

variable {b : Bool} {g : Fabric} {y : X4}

def brass (z : M × T) := (normC z.2)⁻¹ * (|z.1.det| • z.1⁻¹)

def instrument (z : M × T) := (brass z, (brass z)⁻¹)

lemma det {z : M × T} (hx : z.1.det ≠ 0) (hu : Reduced.Good z.2) :
    (brass z).det ≠ 0 := by
  rw [brass, Matrix.det_mul, Matrix.det_smul, Matrix.det_nonsing_inv, Matrix.det_nonsing_inv]
  rw [Ring.inverse_eq_inv, Ring.inverse_eq_inv]
  exact mul_ne_zero (inv_ne_zero hu.normC_det)
    (mul_ne_zero (pow_ne_zero _ (abs_ne_zero.mpr hx)) (inv_ne_zero hx))

lemma cd {z : M × T} (hx : z.1.det ≠ 0) (hu : Reduced.Good z.2) :
    ContDiffAt ℝ ∞ instrument z := by
  have a : ContDiffAt ℝ ∞ (fun u : M × T => |u.1.det|) z := by
    simp only [← Real.sqrt_sq_eq_abs]
    exact (contDiffAt_fst.matrix_det.pow 2).sqrt (pow_ne_zero _ hx)
  have h : ContDiffAt ℝ ∞ brass z :=
    ((normC_cd contDiffAt_snd hu).matrix_inv hu.normC_det).matrix_mul
      (a.smul (contDiffAt_fst.matrix_inv hx))
  exact h.prodMk (h.matrix_inv (det hx hu))

def input (b : Bool) (g : Fabric) (y : X4) := (lensX (putAt b) y, outU b g y)

lemma price {D : Desk} (h : D.Report) {G : Hy Fabric} {B : Budget}
    (f : D.Film B G) {y : Hy X4} (hy : Desk.fieldOfView y) (b : Bool) :
    AllJetAt B 1 (instrument ∘ input b G) y := by
  obtain ⟨z,v⟩ := h.view hy
  have nh : NearStd 1 (input b D.raw z) (input b G y) := (v.X b).prod (f.U v b)
  have i : AllJetAt B 1 (input b G) y :=
    ((h.X b hy).mono_budget f.level).prodMk (f.outU b hy)
  refine i.comp_left (AllJetAt.mono_budget (fun k =>
    (nh.nearJet (.const k) (.const instrument) ?_).jet) f.level)
  exact filter_all _ =>
    (cd (z := input b D.raw z) (outX_det b z) (good_outU ((¡h.rawOK.slice_raw) b z ¡v.hz))).of_le
      (WithTop.coe_le_coe.mpr le_top)

variable [CovAPI]

/-- Camera divergence in the acceleration normalization, on arbitrary stresses. -/
lemma transmit (d : VField)
    (hs : Sliced (gout b g y)) (hg : IsCd 1 g)
    {f} (hf : IsCd 1 f) :
    matrixQ b g y *ᵥ divert g f (putAt b y) =
      (normC (outU b g y))⁻¹ *ᵥ
        Reduced.D (calParam b g d y, j1 (outU b g) y) (j1 (lensStress (putAt b) f) y) := by
  have n := putAt_ne b y
  simp only [calParam, out_D hs (hg.contDiffAt n) _ _ _ (hf.contDiffAt n), matrixQ,
    ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]

variable [Reduced.ReducedAPI]

lemma valve {d c} (h : Good g) (hs : outSlice g)
    (hg : IsCd 2 g) (hd : IsCd 1 d) (hc : IsCd 2 c) (hy : rad (sp y) ≤ 0.138) :
    matrixQ b g y *ᵥ divert g (cut d g c) (putAt b y) =
      (Cof b g d y).resid (j2 (lensCov (putAt b) c) y) := by
  have g₁ : IsCd 1 g := hg.of_le (by decide)
  have c₁ : IsCd 1 c := hc.of_le (by decide)
  have n := putAt_ne b y
  have s := hs b y (hy.trans (by norm_num))
  have e : (fun z => Reduced.B (calParam b g d z, outU b g z)
      (j1 (lensCov (putAt b) c) z)) =ᶠ[𝓝 y] lensStress (putAt b) (cut d g c) := by
    have lt : rad (sp y) < 0.139 := hy.trans_lt (by norm_num)
    filter_upwards [((continuous_rad.comp continuous_sp).tendsto y).eventually
      (gt_mem_nhds lt)] with z hz
    exact out_B (hs b z hz.le) (g₁.contDiffAt (putAt_ne _ _)) _ _ _
      (c₁.contDiffAt (putAt_ne _ _))
  have ds := contDiffAt_outS (by decide) (hd.contDiffAt n)
    ((gau_isCd h hd hg).neg.contDiffAt n)
  have dsig : ContDiffAt ℝ 1 sigma y := contDiff_sigma.contDiffAt.of_le (by decide)
  have du := contDiffAt_outU (by decide) s (g₁.contDiffAt n)
  have dc := contDiffAt_outCov (by decide) (hc.contDiffAt n)
  rw [transmit d s g₁ (cut_isCd h hd g₁ hc), ← j1_congr e,
    Reduced.DB (p := calParam b g d) .rfl ds dsig du (good_outU s) dc,
    inv_mv (good_outU s).normC_det, Cof_apply b g d (hy.trans (by norm_num))]

public theorem buildValve [WeatherAPI] : Valve where
  Q_det h := det (z := input ..) (outX_det _ _) (good_outU h)
  Q_cd {k b g y} hk h hg := by
    have i : ContDiffAt ℝ k (input b g) y :=
      ((contDiff_outX b).contDiffAt.of_le hk).prodMk (contDiffAt_outU hk h hg)
    have c := cd (z := input b g y) (outX_det b y) (good_outU h)
    exact ((c.of_le hk).comp y i).fst
  Q_shift b _ _ h y := by simp only [matrixQ, outU_echo b h, outX_shift]
  Q_all h l n e b _ hy := by
    have c := price h.report (h.report.film (h.report.warm n) l e) hy b
    exact ⟨c.fst, c.snd⟩
  map h hs hg hd hc _ _ hy := valve h hs hg hd hc hy

end ValveProof
end

/-!
# Selecting and fortifying auxiliary actuators

The `Square` condition on a box is the existence of two slots passing the
stability test. We achieve it by ordinary tuning; near prepared input,
the same box works via openness of the test.

At a station where this condition holds at the level-one anchor, we choose
witnesses there. We set up for Roof at the exact raw metric and at the
shocked metrics. For these changes of metric the slot comparison requires
the weight-floor condition on the sender footprint, in addition to the
background Station hypotheses. The Roof solves/estimates apply to
constraint fields with one-sided support by exact equation matching.
-/

section

open _root_.Set _root_.Filter Cyl Ultra Storm Boiler EAlg WJ
open Render (VField)
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev duct (b : Bool) (g : Fabric) (d : VField) :=
  Ground.curry (Cof b g d)

abbrev tee (w : Wall) (b : Bool) (g : Fabric) :=
  (w.slot b).dose (glass b g)

def Dry (p : ℕ) (g : Fabric) (d : VField) (b : Bool) (l : Slot) : Prop :=
  freeze false 0.13 (shift p) (duct b g d) (l.dose (glass b g)) 0

structure SquareAt (p : ℕ) (g : Fabric) (d : VField) (B : Box) (w : Wall) : Prop where
  ok : w.OK p
  box : B = w.box p
  dry (b : Bool) : Dry p g d b (w.slot b)

def Square (p : ℕ) (g : Fabric) (d : VField) (B : Box) : Prop :=
  ∃ w, SquareAt p g d B w

section
variable {p k : ℕ} {b : Bool} {g : Fabric} {d : VField} {β : ℝ} {l : Slot}

lemma sound [PanAPI] {j : ℕ}
    (h : Sample ((j : ℕ∞ω) + 2) p g d) (b : Bool) :
    Sound j (shift p) (glass b g) :=
  pan_sound (PanAPI.pan b (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ _)) h) (by simp)

lemma bay_sound [PanAPI] (hk : 400000 ≤ k) (h : BayL k p g d β) (b : Bool) :
    Sound base (shift p) (glass b g) := by
  have h' := (h.mono ((by decide : base + 2 ≤ 400000).trans hk)).sample
  rw [Nat.cast_add, Nat.cast_ofNat] at h'
  exact sound h' b

lemma Sound.low {P : ℝ} {u : Ground (Ten ℝ)} (h : Sound base P u) : Sound 0 P u :=
  ⟨⟨h.profile.cd.of_le (by decide), h.profile.per⟩, h.good, h.time⟩

lemma firm (hp : 0 < shift p) (hl : l.OK (shift p)) (hu : Sound base (shift p) (glass b g)) :
    (l.dose (glass b g)).Firm 0.13 (shift p) :=
  ⟨hl.dose_nice hp hu, (hl.dose_held _).mono
    (fun _ hy => ⟨hy.1.trans (by norm_num), notMem_empty _⟩)⟩

/-! ## Persistence over prepared data -/

private lemma jnear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Hy (V 4 → E)}
    (hf : Ev (ContDiff ℝ 1 f)) (hg : Ev (ContDiff ℝ 1 g)) (hn : NearJet 1 f g)
    {ε : ℝ} (he : 0 < ε) :
    Ev (∀ t x, ‖(Ground.curry g).j1 t x - (Ground.curry f).j1 t x‖ ≤ ε) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
  filter_upwards [hf, hg, (hn (tx t x)).lt_mul he] with _ hf hg h
  simp only [Ground.j1, Ground.uncurry_curry]
  rw [abs_one, mul_one] at h
  rw [← dist_eq_norm]
  exact (dist_j1_le hg.contDiffAt hf.contDiffAt le_rfl).trans
    ((le_abs_self _).trans h.le)

private theorem Dry.persist [PanAPI] [ShelterAPI] (hk : 400000 ≤ k)
    (h : BayL k p g d β) (hl : l.OK (shift p)) (hd : Dry p g d b l)
    {g' : Hy Fabric} {d' : Hy VField} (h' : Ev (BayL k p g' d' β))
    (hg : (cdGauge 3).Tendsto (@g') uf g)
    (ht : (cdGauge 3).Tendsto (@d') uf d) :
    Ev (Dry p g' d' b l) := by
  have c := h.prepared b
  have hp := zero_lt_one.trans_le c.coast.period
  have s := bay_sound hk h b
  have s' := h'.mono fun e => bay_sound hk e b
  obtain ⟨ε, he, w⟩ := ShelterAPI.safe c.coast (firm hp hl s)
    (c.cold _ (by norm_num [mem_Icc])) (c.cold _ (by norm_num [mem_Icc])) hd
  have lo := (h.mono ((by decide : 3 ≤ 400000).trans hk)).sample
  have pan := PanAPI.pan b (by decide : (1 : ℕ∞ω) ≤ ∞) lo
  obtain ⟨pan', u, -, n, -⟩ := PanAPI.tends (k := 1) lo
    (h'.mono fun e => e.echo) (h'.mono fun e => e.echoD) hg ht b
  have j := jnear (.of_forall pan.c.cd) (pan'.mono fun e => e.c.cd) n he
  have sw := switch_glass (n := 0) (.const _) (.const _) (.const _)
    (.of_forall hp) (.of_forall hl) (.of_forall (Sound.low s)) (s'.mono (fun e => Sound.low e))
    (by decide : 1 ≤ 1 + 2)
    (fun y => by rw [Budget.level_zero, Budget.strict_base]; exact u y)
  obtain ⟨η, hn, -, hc⟩ := sw.close
  filter_upwards [h', s', j, hc, hn.strict.lt_mul he] with _ h' s' j hc e
  rw [abs_one, mul_one] at e
  have le := (le_abs_self _).trans e.le
  exact w (h'.prepared b).coast (firm hp hl s') j
    ⟨hc.count, fun i t x => (hc.sensor i t x).trans le, fun i t x => (hc.sender i t x).trans le⟩

theorem Square.persist [PanAPI] [ShelterAPI] (hk : 400000 ≤ k)
    (h : BayL k p g d β) {B : Box} (hs : Square p g d B) :
    ∃ ε > 0, ∀ {g' d'}, BayL k p g' d' β →
      cdGauge k (g' - g) ε → cdGauge k (d' - d) ε → Square p g' d' B := by
  obtain ⟨w, s⟩ := hs
  refine Eventually.exists (Eventually.and (eventually_mem_nhdsWithin
    (s := Ioi (0 : ℝ)) (a := 0)) (eventually_iff_near.mpr (fun ε he => ?_)))
  refine ev_forall.mpr fun g' => ev_forall.mpr fun d' => ?_
  rw [ev_imp, ev_imp, ev_imp]
  intro h' hg hd
  have e {η : ℝ} (hp : 0 < η) : Ev (ε ≤ η) := he.ev (nhdsWithin_le_nhds (ge_mem_nhds hp))
  have lo := (by decide : 3 ≤ 400000).trans hk
  have dry : Ev (∀ b, Dry p g' d' b (w.slot b)) :=
    eventually_all.mpr fun b => (s.dry b).persist hk h (s.ok.slot b) h'
      (fun _ hp => filter_all _ => (CdBall.lower ¡hg lo).mono ¡(e hp))
      (fun _ hp => filter_all _ => (CdBall.lower ¡hd lo).mono ¡(e hp))
  exact dry.mono fun q => ⟨w, s.ok, s.box, q⟩

/-! ## Achieving a square -/

variable [PanAPI]

theorem slot [FloorAPI] [Coord.KillingAPI] [Weak.API]
    (hk : 400000 ≤ k) (h : BayL k p g d β) (hs : Vacuum.Shields g) (b : Bool) :
    ∃ l : Slot, l.OK (shift p) ∧ Dry p g d b l := by
  have u := bay_sound hk h b
  have c := h.prepared b
  have lit := u.lit (by decide) c.coast.period hs fun _ r =>
    mat_phys_outU (h.slice _ _ (r.trans (by norm_num)))
  have t := u.play (by decide) lit (zero_lt_one.trans_le c.coast.period)
  obtain ⟨d', m, j, e, v, fr⟩ := FloorAPI.play c.coast
    (c.cold 1 (by norm_num [mem_Icc]))
    (c.cold 32 (by norm_num [mem_Icc]))
    (c.cold 40 (by norm_num [mem_Icc]))
    (by norm_num) (by norm_num) c.flux (finite_singleton _) t u.profile_slots
  obtain ⟨l, o, rfl⟩ := exists_slot m.nice j e v
  exact ⟨l, o, fr⟩

theorem Square.craft [FloorAPI] [Coord.KillingAPI] [Weak.API] [ShelterAPI]
    (hk : 400000 ≤ k) (h : BayL k p g d β) (hs : Vacuum.Shields g) :
    ∃ (B : Box) (ε : ℝ), 0 < B.δ ∧ 0 < ε ∧ Square p g d B ∧
      ∀ {g' d'}, BayL k p g' d' β →
        cdGauge k (g' - g) ε → cdGauge k (d' - d) ε → Square p g' d' B := by
  choose l o y using slot hk h hs
  obtain ⟨δ, m⟩ := Wall.exists_ok ((by decide : 0 < 2).trans_le h.ticks) l o
  have sq : Square p g d (Wall.box ⟨δ, l⟩ p) := ⟨_, m, rfl, y⟩
  obtain ⟨_, he, t⟩ := sq.persist hk h
  exact ⟨_, _, m.pos, he, sq, t⟩

end

/-! ## At a station -/

/-- Ordinary regularity data for translating between gauge-field and
torus problems. -/
structure Crew (p : ℕ) (B : Box) (w : Wall) (g : Fabric) (d : VField) : Prop
    extends Sample 500000 p g d where
  ok : w.OK p
  box : B = w.box p
  firm (b : Bool) : (tee w b g).Firm 0.13 (shift p)
  coast (b : Bool) : Coast false 0.13 (shift p) (duct b g d)
  flux (b : Bool) : Ha.Efflux (mach (duct b g d) .off).g (-1) (Icc 0.115 0.13)

structure Post (D : Desk) (B : Hy Box) (w : Hy Wall) : Prop where
  report : D.Report
  pantry : Pantry D
  winter : Winter D
  square : Ev (SquareAt D.p D.raw D.dRaw B w)
  std : Std 1 B
  wall : Std 1 w

local notation "Weights" => Bool → Hy (V 4 → ℝ)

section

variable {D : Desk} {B : Hy Box} {w : Hy Wall} {G : Hy Fabric} {R : Weights}

lemma Post.raw (h : Post D B w) : D.RawOK := h.report.rawOK

lemma post [WeatherAPI] [PlateAPI] [SnowAPI]
    (h : D.RawOK) (s : D.Stock) (st : Std 1 B)
    (sq : Ev (Square D.p D.raw D.dRaw B)) : ∃ w : Hy Wall, Post D B w := by
  obtain ⟨w, sw, hw⟩ := (((h.p_std.map₂ h.raw_std SquareAt).app h.dRaw_std).app st).ev_exists.mp sq
  exact ⟨w, h.report, PlateAPI.pantry h, SnowAPI.winter h s, hw, st, sw⟩

lemma Post.span (h : Post D B w) : Ev (0 < D.P) :=
  h.square.mono fun e => e.ok.span

lemma Post.period (h : Post D B w) : Std 1 D.P := h.raw.p_std.map (fun p => shift p)

lemma Post.dose (h : Post D B w) (b : Bool) : Ev ((w.slot b).OK D.P) :=
  h.square.mono fun e => e.ok.slot b

lemma Post.sound_raw (h : Post D B w) (b : Bool) : Ev (Sound base D.P (glass b D.raw)) :=
  (h.pantry.raw.pan b base).mono fun e => pan_sound e (by simp)

structure Armed (D : Desk) (B : Hy Box) (w : Hy Wall) (G : Hy Fabric) (R : Weights) : Prop
    extends Post D B w where
  sealed : Sealed D R G
  weight : D.WeightOK R
  sample : Ev (Sample 500000 D.p G D.d)
  sound (b : Bool) : Ev (Sound base D.P (glass b G))
  switch (b : Bool) : Switch 1 D.P (w.slot b) (glass b D.raw) (glass b G)

lemma broad : (0.13 : ℝ) ∈ Icc 0.115 0.13 := by norm_num [mem_Icc]

lemma Armed.crew (h : Armed D B w G R) : Ev (Crew D.p B w G D.d) := by
  have s := eventually_all.mpr h.sound
  have c := eventually_all.mpr (fun b => (h.sealed.c b).coast broad)
  have f := eventually_all.mpr (fun b => (h.sealed.c b).flux)
  exact filter_all _ => ⟨¡h.sample, (¡h.square).ok, (¡h.square).box,
    fun b => firm ¡h.span ((¡h.square).ok.slot b) ((¡s) b), ¡c, ¡f⟩

lemma Post.sample (h : Post D B w) (hw : D.Warm G)
    (he : Ev (Echo D.p G)) (hg : Ev (IsCd 500000 G)) :
    Ev (Sample 500000 D.p G D.d) :=
  filter_all _ => ⟨⟨¡h.raw.two_le_p, ¡he, ¡hw.good, ¡hw.slice⟩,
    ¡h.raw.echo_d, ¡hg, (¡h.raw.cd_d).of_le (by decide)⟩

lemma Post.exact (h : Post D B w) : Armed D B w D.exact (fun _ => 1) := by
  have e (b : Bool) : Ev (Sound base D.P (glass b D.exact)) :=
    (h.pantry.exact.pan b base).mono fun v => pan_sound v (by simp)
  refine ⟨h, h.winter.exact_sealed, h.winter.one,
    h.sample h.report.exact.toWarm h.raw.echo_exact (h.raw.cd_exact 500000), e, ?_⟩
  intro b
  exact switch_glass h.period (h.wall.map fun w => w.slot b) h.raw.raw_std h.span (h.dose b)
    ((h.sound_raw b).mono fun v => Sound.low v) ((e b).mono fun v => Sound.low v)
    le_rfl (h.pantry.exact_near.u b |>.jets 1)

lemma Post.gust [PanAPI] (h : Post D B w)
    (wg : D.WeightOK R) (gust : D.GustLow G R) (hc : Cuff B R)
    (hg : Ev (IsCd 500000 G)) : Armed D B w G R := by
  have s := h.sample (h.report.warm_gust gust) gust.echo hg
  have e (b : Bool) : Ev (Sound base D.P (glass b G)) :=
    s.mono fun v => sound (d := D.d) ⟨v.toSurface, v.echoD,
      v.cd.of_le (by decide), v.cdD.of_le (by decide)⟩ b
  refine ⟨h, h.winter.low wg gust hg, wg, s, e, fun b =>
    ⟨h.period, h.wall.map fun w => w.slot b, h.raw.raw_std.map (glass b), h.span,
      h.dose b, (h.sound_raw b).mono fun v => Sound.low v, (e b).mono fun v => Sound.low v, ?_⟩⟩
  intro i y hy
  have f : Ev (y ∈ belt B.δ) := by
    filter_upwards [hy, h.square] with _ hy a
    rw [a.box]
    exact (a.ok.gap b).stress i hy.2
  have r := h.report.j1_outU_raw gust b
    (f.mono fun v => v.2.trans (by norm_num)) (hc b y f)
  intro bad
  apply r
  refine bad.trans (.of_le (.of_forall dist_nonneg) ?_)
  filter_upwards [f] with _ f
  have q := f.2.trans (by norm_num : (0.115 : ℝ) ≤ 0.1385)
  rw [j1_congr (glass_near q), j1_congr (glass_near q), dist_eq_norm]

lemma radius_eq : (0.130 : ℝ) = 0.13 := by norm_num

lemma Armed.harbor (h : Armed D B w G R) (b : Bool) :
    Harbor 1 D.K false 0.13 D.P (duct b D.raw D.dRaw) (duct b G D.d) (R b) :=
  ⟨h.raw.huge, .const _, h.period, h.raw.raw_std.map₂ h.raw.dRaw_std (duct b),
    (h.winter.raw.c b).coast broad, ((h.sealed.c b).coast broad).mono fun v => v.toSea,
    h.weight.weight b, h.sealed.across b⟩

lemma Armed.wire (h : Armed D B w G R) (b : Bool) :
    Wire 1 0.13 D.P (tee w b D.raw) (tee w b G) := by
  obtain ⟨_, v, -, c⟩ := (h.switch b).close
  exact ⟨h.wall.map₂ h.raw.raw_std (fun w => tee w b),
    filter_all _ => firm ¡h.span ¡(h.dose b) ¡(h.sound_raw b),
    h.crew.mono fun e => e.firm b, _, v, c⟩

/-! ### Higher costs at the exact raw metric -/

lemma Post.tee_nice (h : Post D B w) (b : Bool) (j : ℕ) :
    Ev ((tee w b D.exact).Nice D.P j) :=
  filter_all _ => (¡(h.dose b)).dose_nice ¡h.span
    (pan_sound ¡(h.pantry.exact.pan b j) (by simp))

lemma Post.tee_price (h : Post D B w) (b : Bool) (j : ℕ) (i : Hy ℕ) :
    (tee w b D.exact).sender i ≲g[Budget.level 1, Ground.Iso j univ] 1 :=
  GBound.iso_univ_of_jet fun y =>
    (h.exact.switch b).price i y
      (fun z k => ((h.pantry.exact.u b).iso (k+1)).iso_univ_jet z) j

lemma Armed.rig (h : Armed D B w G R) (b : Bool) :
    Rig 1 D.K false 0.13 D.P (duct b D.raw D.dRaw) (duct b G D.d) (R b)
      (tee w b D.raw) (tee w b G) 0 :=
  ⟨h.harbor b, h.wire b, .const _, .of_forall le_rfl, h.square.mono (fun e => e.dry b),
    (h.winter.raw.c b).ice broad 1, (h.winter.raw.c b).ice broad 32⟩

lemma Post.fort (h : Post D B w) (b : Bool) :
    Fort 1 D.K 0.13 D.P (duct b D.raw D.dRaw) (duct b D.exact D.d) 1
      (tee w b D.raw) (tee w b D.exact) 0 :=
  ⟨h.exact.rig b, fun j _ => (h.winter.raw.c b).ice broad j,
    fun j _ => (h.winter.exact.c b).ice broad j, h.tee_nice b⟩

end

/-!
# Matching the two formats

Through radius .13 we use fields vanishing past that radius. We embed
a pair of real fields in a complex torus field by acting with a matrix
and then packing its components as real and imaginary parts. We give
the condition and its formal properties first, then explicit recipes
and cost control.
-/

open scoped _root_.Matrix

local notation "I" => Fin 4
local notation "Carts" => Fin 2 → VField
local notation "Voice" => Ground (Fin 4 → ℂ)
local notation "Map4" => V 4 → Mat 4 4

def frame (b : Bool) (y : V 4) : Mat 4 4 := (lensX (putAt b) y)ᵀ

def Inside (b : Bool) (r : ℝ) (c : Carts) : Prop :=
  ∀ i, Function.support (c i) ⊆ zone b r

def ear : Fin 2 → ℂ := ![1, -Complex.I]

def pack (v : Fin 2 → V 4) : I → ℂ :=
  fuse (v 0, v 1)

lemma project_pack (v : Fin 2 → V 4) (i) : project (ear i) (pack v) = v i := by
  funext j
  change (ear i * Complex.mk (v 0 j) (v 1 j)).re = _
  fin_cases i <;> simp [ear]

lemma pack_project (v : I → ℂ) : pack (fun i => project (ear i) v) = v :=
  fuse_project v

lemma pack_ext {v w : I → ℂ} (h : ∀ i, project (ear i) v = project (ear i) w) : v = w := by
  rw [← pack_project v, ← pack_project w]
  exact congrArg _ (funext h)

structure Match (b : Bool) (T : Map4) (c : Carts) (u : Voice) : Prop where
  inside : Inside b 0.13 c
  per : u.Per univ
  ball : InBall 0.13 u
  eq (i : Fin 2) {y : V 4} : rad (sp y) ≤ 0.13 →
    project (ear i) (u.uncurry y) = T y *ᵥ c i (putAt b y)

def Full (T : Map4) : Prop :=
  ∀ y, rad (sp y) ≤ 0.13 → (T y).det ≠ 0

section
variable {b : Bool} {T : Map4} {c d : Carts} {u v : Voice}

lemma Inside.mono {r s : ℝ} (h : Inside b r c) (e : r ≤ s) : Inside b s c :=
  fun i => (h i).trans (zone_mono b e)

lemma Match.zero : Match b T 0 0 :=
  ⟨fun _ => by simp, fun _ _ _ _ => rfl, .zero, fun i _ _ => by
    simp [Ground.uncurry]⟩

lemma Match.left (hc : Match b T c u) (hd : Match b T d u) (f : Full T) : c = d := by
  funext i x
  by_cases hx : x ∈ zone b 0.13
  · obtain ⟨y,hy,rfl⟩ := hx
    exact mv_inj (f y hy) ((hc.eq i hy).symm.trans (hd.eq i hy))
  have c0 : c i x = 0 := not_not.mp fun n => hx (hc.inside i n)
  have d0 : d i x = 0 := not_not.mp fun n => hx (hd.inside i n)
  rw [c0, d0]

lemma Match.right (hc : Match b T c u) (hd : Match b T c v) : u = v := by
  funext t x
  obtain ⟨k, -, e⟩ := Ha.torRad_cube x
  rcases le_or_gt (Ha.torRad x) 0.13 with h | h
  · rw [← hc.per t (mem_univ _) x k, ← hd.per t (mem_univ _) x k]
    have r : rad (sp (tx t (x + Micro.grid k))) ≤ 0.13 := by rw [sp_tx, ← e]; exact h
    exact pack_ext fun i => by
      simpa using (hc.eq i r).trans (hd.eq i r).symm
  rw [hc.ball _ _ (Ha.mem_outer.mpr h), hd.ball _ _ (Ha.mem_outer.mpr h)]

lemma fall {r : ℝ} (h : InBall r u) {y} (hy : r < rad (sp y))
    (he : rad (sp y) ≤ 1/2) : u.uncurry y = 0 :=
  h _ _ (Ha.mem_outer.mpr (by rw [Ha.torRad_eq (Ha.mem_cube_of_rad he)]; exact hy))

lemma Match.shrink (h : Match b T c u) (f : Full T)
    {r : ℝ} (e : InBall r u) : Inside b r c := by
  intro i x hx
  obtain ⟨y, hy, rfl⟩ := h.inside i hx
  rw [putAt_mem_zone]
  by_contra! l
  apply hx
  apply mv_inj (f y hy)
  rw [← h.eq i hy, fall e l (hy.trans (by norm_num)), Matrix.mulVec_zero, map_zero]

lemma Match.pack (h : Match b T c u) {y} (hy : rad (sp y) ≤ 0.13) :
    u.uncurry y = pack (fun i => T y *ᵥ c i (putAt b y)) := by
  simp only [← h.eq _ hy, pack_project]

lemma Match.germ (h : Match b (frame b) c u) {y} (hy : rad (sp y) ≤ 0.13) (i : Fin 2) :
    (pairing u (ear i)).uncurry =ᶠ[𝓝 y] lensCov (putAt b) (c i) := by
  have s : rad (sp y) < 1/2 := hy.trans_lt (by norm_num)
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds s)] with z hz
  rcases le_or_gt (rad (sp z)) 0.13 with e | e
  · exact h.eq i e
  change project _ (u.uncurry z) = _
  have g : c i (putAt b z) = 0 :=
    not_not.mp fun n => e.not_ge (putAt_mem_zone.mp (h.inside i n))
  rw [fall h.ball e hz, map_zero, lensCov, g, Matrix.mulVec_zero]

end

/-! ## Installing the operator -/

lemma site : Site where
  vista b p := ⟨(contDiff_putAt b).continuous, (putAt_dy b · p), contDiff_outX b,
    fun _ _ => outX_shift ..⟩
  ne := putAt_ne
  read := getAt_putAt
  get b y := contDiffAt_getAt (putAt_mem b y)
  platen_cd b := contDiff_iff_contDiffAt.mpr fun y =>
    (stressMat_cd (contDiff_outX b).contDiffAt (outX_det b y)).matrix_inv
      (stressMat_det (outX_det b y))
  stress_det b y := stressMat_det (outX_det b y)
  apart {b a} n := by
    have : a = !b := by cases a <;> cases b <;> first | rfl | contradiction
    rw [this, disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ e
    rw [zone_other (by norm_num [mem_Icc])] at e
    exact not_le.mpr (by norm_num) (e.trans hy)
  in_nhds h := zone_nhds h (by norm_num)
  out_nhds hx h := mem_of_superset ((isOpen_diff_zone _ _).mem_nhds ⟨hx,h⟩) (fun _ e => e.2)
  dy_zone _ := dy_mem_zone

lemma project_real (i : Fin 2) (a : Fin 2 → ℝ) (v : V 4) :
    project (ear i) (Complex.mk (a 0) (a 1) • (Complex.ofReal ∘ v)) = a i • v := by
  funext j
  fin_cases i <;> simp [ear, project_apply]

lemma stress_sum (s : Finset ℕ) (a : ℕ → ℝ) (v : ℕ → Fabric)
    (h : ∀ n, ContDiff ℝ ∞ (v n)) (y) :
    j1 (∑ n ∈ s, a n • v n) y = ∑ n ∈ s, a n • j1 (v n) y := by
  simp only [← j1_smul]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [Prod.fst_sum, j1]
  rw [Prod.snd_sum, Finset.sum_apply]
  exact pd_sum (fun n _ => ((h n).differentiable (by decide) y).const_smul (a n))

open Render (divert)

def pipe (p : ℕ) (w : Wall) (b : Bool) (g : Fabric) (d : VField) (u : Voice) :=
  op (duct b g d) ((tee w b g).toDelay (shift p)) u

namespace Crew

variable {p : ℕ} {w : Wall} {B : Box} {g : Fabric} {d : VField}
    {b : Bool} {c : Carts} {u : Voice} {y : V 4} (h : Crew p B w g d)
include h

lemma play : B.Playing p := h.box.symm ▸ h.ok.playing site

lemma metric : IsCd 1 g := h.cd.of_le (by decide)

lemma glue : IsCd 1 d := h.cdD.of_le (by decide)

lemma act_cd (v : VField) : IsCd 1 (B.act v) := (h.play.smooth v).of_le (by decide)

lemma read (e : Match b (frame b) c u) (r : ∀ i, IsCd 2 (c i)) (m : ℤ) (n : ℕ) :
    (tee w b g).reading (shift p) u m n =
      Complex.mk (w.level p b (c 0) m n) (w.level p b (c 1) m n) := by
  refine h.ok.reading site rfl ?_ u ?_ m n
  · rintro i _ ⟨_, _, rfl⟩
    exact ((r i).contDiffAt (putAt_ne _ _)).continuousAt.continuousWithinAt
  intro y hy j
  exact congrFun (e.pack (hy.trans (by norm_num))) j

lemma tap [CovAPI] (e : Match b (frame b) c u) (r : ∀ i, IsCd 2 (c i))
    (hy : rad (sp y) ≤ 0.13) (i : Fin 2) :
    project (ear i) (((tee w b g).act (shift p) u).uncurry y) =
      matrixQ b g y *ᵥ divert g (B.act (c i)) (putAt b y) := by
  have s := h.slice b y (hy.trans (by norm_num))
  rw [ValveProof.transmit d s h.metric (h.act_cd _)]
  rw [h.box, j1_congr (h.ok.lens_act site (by rwa [radius_eq])),
    stress_sum _ _ _ (fun n => ((h.ok.slot b).spark n).profile.cd), map_sum, Matrix.mulVec_sum,
    Ground.uncurry, FIR.act, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [h.read e r, project_real i (fun i => w.level p b (c i) (Ha.slabNo (shift p) (y 0)) n),
    map_smul, Matrix.mulVec_smul, ← signal_disk _ _ (hy.trans (by norm_num))]
  rfl

lemma whistle [Valve] (e : Match b (frame b) c u) (r : ∀ i, IsCd 2 (c i))
    (s : u.Class 2 univ) (hy : rad (sp y) ≤ 0.13) (i : Fin 2) :
    project (ear i) ((wcC (duct b g d) u).uncurry y) =
      matrixQ b g y *ᵥ divert g (cut d g (c i)) (putAt b y) := by
  rw [Valve.map h.good h.slice (h.cd.of_le (by decide)) h.glue (r i) b (hy.trans (by norm_num)),
    Ground.uncurry, wcC, project_resid, ← j2_pairing s _ (mem_univ _), Ground.j2,
    duct, Ground.curry, Ground.j1, tx_sp, ← j2_congr (e.germ hy i)]
  rfl

lemma flow [FloorAPI] (s : u.Class 2 univ) (b : Bool) :
    pipe p w b g d u = wcC (duct b g d) u + (tee w b g).act (shift p) u :=
  FloorAPI.op_eq _ (h.firm b).nice_one h.ok.span s

lemma link [CovAPI] [FloorAPI] [Valve] (e : Match b (frame b) c u)
    (r : ∀ i, IsCd 2 (c i)) (s : u.Class 2 univ) :
    Match b (matrixQ b g) (fun i => test B d g (c i)) (pipe p w b g d u) := by
  rw [h.flow s]
  constructor
  · exact fun i => test_support h.play (by norm_num [mem_Icc]) (e.inside i)
  · intro t ht x k
    exact congrArg₂ (· + ·) (per_wcC (h.coast b).per e.per t ht x k)
      ((FloorAPI.profile (h.firm b).nice h.ok.span u).per t x k)
  · exact (e.ball.wcC _).add (FloorAPI.in_ball (h.firm b) u)
  intro i y hy
  have s₁ := cut_isCd h.good h.glue h.metric (r i)
  rw [test, Box.addCut, (Render.divert_linear g).add s₁ (h.act_cd _),
    Pi.add_apply, Matrix.mulVec_add, ← h.whistle e r s hy i, ← h.tap e r hy i, ← map_add]
  rfl

lemma clear [FloorAPI] {r : ℝ} (hr : r ∈ Icc 0.120 0.13)
    (s : u.Class 2 univ) (per : u.Per univ) (ball : InBall 0.13 u)
    (m : Match b (matrixQ b g) c (pipe p w b g d u))
    (reg : ∀ i, IsCd 0 (c i)) (inside : Inside b r c) :
    InBall r u := by
  have firm : (tee w b g).Firm 0.115 (shift p) :=
    ⟨(h.firm b).nice, ((h.ok.slot b).dose_held _).mono
      (fun _ v => ⟨v.1, notMem_empty _⟩)⟩
  have lo := hr.1
  refine FloorAPI.clear (h.coast b) (le_trans (by norm_num) lo) hr.2 ?_ s per ball ?_
  · have i : Icc r 0.13 ⊆ Icc 0.115 0.13 :=
      Icc_subset_Icc (le_trans (by norm_num) lo) le_rfl
    exact ⟨fun z e => (h.flux b).sliced z (i e), fun z e => (h.flux b).temporal z (i e)⟩
  intro t x hx
  have e : pipe p w b g d u t x = 0 := by
    have hy : rad (sp (tx t x)) ∈ Icc r 0.13 := by rwa [sp_tx]
    refine pack_ext fun i => ?_
    have z : c i (putAt b (tx t x)) = 0 :=
      not_not.mp fun n => (strict_support ((by norm_num : (0:ℝ) < 0.120).trans_le lo)
        (reg i) (inside i) n).not_ge hy.1
    simpa only [Ground.uncurry_tx, z, Matrix.mulVec_zero, map_zero] using m.eq i hy.2
  have lt : x ∈ Ha.outer 0.115 := by
    rw [Ha.mem_outer, Ha.torRad_eq (Ha.mem_cube_of_rad (hx.2.trans (by norm_num)))]
    exact lt_of_lt_of_le (by norm_num) (lo.trans hx.1)
  simpa only [h.flow s b, Pi.add_apply, FloorAPI.in_ball firm u t x lt, add_zero] using e

end Crew

/-! ## Two recipes and their costs -/

def stamp (b : Bool) (T : Map4) (c : VField) : VField :=
  fun x => thread b T x *ᵥ c x

def store (b : Bool) (T : Map4) (c : Carts) : Voice :=
  spin (fun i => sector b (stamp b T (c i)))

def inverse (T : Map4) : Map4 := fun y => (T y)⁻¹

def load (b : Bool) (T : Map4) (u : Voice) : Carts :=
  fun i => stamp b (inverse T) (sleeve b (spin.symm u i))

def Repeat (p : ℕ) (T : Map4) : Prop := ∀ y, T (y + tx (shift p) 0) = T y

section
variable {b : Bool} {p : ℕ} {z : Circle} {T : Map4} {c : Carts} {u : Voice}

lemma Inside.stamp {r} (h : Inside b r c) (T : Map4) :
    Inside b r (fun i => stamp b T (c i)) := by
  intro i x hx; exact h i fun n => hx (by simp [Brick.stamp, n])

lemma stamp_twist (h : Repeat p T) (tw : Twists p z c) (b : Bool) :
    Twists p z (fun i => stamp b T (c i)) := by
  have e := thread_echo b (u := T) (fun y _ => h y)
  exact tw.post (fun x => (mulVecB (thread b T x)).toLinearMap) (fun x => by simp only [e x])

lemma store_twist (h : Repeat p T) (tw : Twists p z c) (b : Bool) :
    Twist (shift p) z (store b T c) :=
  sector_twist b (stamp_twist h tw b)

lemma project_store (b : Bool) (T : Map4) (c : Carts) (i t x) :
    project (ear i) (store b T c t x) = sector b (stamp b T (c i)) t x :=
  project_pack (fun j => sector b (stamp b T (c j)) t x) _

lemma Inside.store (h : Inside b 0.13 c) (T : Map4) : Match b T c (store b T c) where
  inside := h
  per t _ x k := pack_ext fun i => by
    rw [project_store, project_store]
    exact sector_per b _ t (mem_univ _) x k
  ball t x hx := pack_ext fun i => by
    rw [project_store, sector_inBall (h.stamp T i) t x hx, map_zero]
  eq i {y} hy := by
    rw [Ground.uncurry, project_store]
    change (sector b _).uncurry y = _
    rw [(sector_ev b _ (hy.trans_lt (by norm_num))).self_of_nhds, Function.comp_apply,
      Brick.stamp, thread_apply b _ (hy.trans (by norm_num))]

lemma unspin (u : Voice) (i t x) : spin.symm u i t x = project (ear i) (u t x) := by
  funext j
  fin_cases i <;> simp [ear, spin_symm_apply, project_apply]

lemma load_twists (h : Repeat p T) (tw : Twist (shift p) z u) (b : Bool) :
    Twists p z (load b T u) :=
  stamp_twist (fun y => congrArg Inv.inv (h y)) (sleeve_twists b tw) b

lemma Full.load (f : Full T) (b : Bool) (per : u.Per univ) (ball : InBall 0.13 u) :
    Match b T (load b T u) u where
  per := per
  ball := ball
  inside := Inside.stamp (fun i => sleeve_support b
    (fun t x hx => by rw [unspin, ball t x hx, map_zero])) _
  eq i {y} hy := by
    rw [Brick.load, stamp, thread_apply _ _ (hy.trans (by norm_num)),
      inverse, mv_inv (f y hy), sleeve_apply b _ (hy.trans (by norm_num)),
      Ground.uncurry, Ground.uncurry, unspin]

lemma store_class {k : ℕ}
    (hT : ∀ y, rad (sp y) ≤ 0.1385 → ContDiffAt ℝ k T y)
    (hc : ∀ i, IsCd k (c i)) (b : Bool) :
    (store b T c).Class k univ := by
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have s (i : Fin 2) : IsCd k (stamp b T (c i)) :=
    (IsCd.thread hk b hT).bilinear mulVecB (hc i)
  have cd := fuse.contDiff.comp (((s 0).sector hk b).prodMk ((s 1).sector hk b))
  intro t _ x
  exact cd.contDiffAt

end

open Ground (Iso)

def Cost (B : Budget) (T : Hy (V 4 → Mat 4 4)) : Prop :=
  ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.1385) → AllJetAt B 1 T y

section

variable {B : Budget} {R : Hy ℝ → Hy ℝ → Prop}
    {T : Hy (V 4 → Mat 4 4)} {k : ℕ} {a : Hy ℝ}

lemma Cost.stamp {c : Hy VField} (h : Cost B T) (hc : c ≲g[B, cdGauge k] a) (b : Bool) :
    stamp b T c ≲g[B, cdGauge k] a := by
  obtain ⟨s, hs, es⟩ := hc
  obtain ⟨r, hr, er⟩ := GBound.thread b (fun y hy => (h y hy) k)
  exact ⟨‖mulVecB (m := I) (n := I)‖ * (2 ^ k * r * s),
    filter_all _ => CdBall.bilinear (mulVecB (m := I) (n := I)) ¡hr ¡hs, by ugrow [er, es]⟩

variable [GRel R B]

lemma Cost.store {c : Hy (Fin 2 → VField)} (h : Cost B T)
    (hc : ∀ i : Fin 2, GBound R (cdGauge k) (c i) a) (b : Bool) :
    GBound R (Iso k univ) (store b T c) a := by
  have v : EvValid (cdGauge (n := 4) (E := V 4) k) := .of_forall (cdGauge_valid _)
  obtain ⟨r, hr, e⟩ := (v.prod_iff v (z := (c 0, c 1))).mpr ⟨hc 0, hc 1⟩
  have h0 := h.stamp (.of_ball (hr.mono fun g => g.1)) b
  have h1 := h.stamp (.of_ball (hr.mono fun g => g.2)) b
  exact (GBound.iso_univ_of_jet
    (fun y => ((h0.sector b y).prodMk (h1.sector b y)).map fuse)).trans_rel e

lemma Cost.load {u : Hy (Ground (Fin 4 → ℂ))} (h : Cost B (inverse T))
    (hu : GBound R (Iso (k+1) univ) u a) (b : Bool) (i : Fin 2) :
    GBound R (cdGauge k) (load b T u i) a := by
  obtain ⟨r, hr, e⟩ := hu
  refine (h.stamp (GBound.sleeve b (fun y => ?_)) b).trans_rel e
  have j := ((GBound.of_ball (b := B) hr).iso_univ_jet y).map (project (ear i))
  exact j.congr (.of_forall (Eventually.of_forall fun z => unspin u i _ _))

end

open Ultra.Budget

lemma frame_full (b : Bool) : Full (frame b) :=
  fun y _ => by simpa [frame] using outX_det b y

lemma frame_repeat (p : ℕ) (b : Bool) : Repeat p (frame b) :=
  fun y => by simp only [frame, outX_shift]

lemma in_view {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.1385)) : Desk.fieldOfView y :=
  hy.mono fun e => e.trans (by norm_num)

lemma frame_cost {D : Desk} (h : D.Report) {B : Budget} (l : level 1 ≤ B) (b : Bool) :
    Cost B (frame b) ∧ Cost B (inverse (frame b)) := by
  let L := (Matrix.transposeLinearEquiv I I ℝ ℝ).toLinearMap.toContinuousLinearMap
  refine ⟨fun _ e => ((h.X b (in_view e)).map L).mono_budget l, fun _ e => ?_⟩
  rw [show inverse (frame b) = fun y => L ((lensX (putAt b) y)⁻¹) from
    funext fun _ => (Matrix.transpose_nonsing_inv _).symm]
  exact ((h.Xinv b (in_view e)).map L).mono_budget l

lemma Q_cost [Valve] {D : Desk} {G : Hy Fabric} {B : Budget}
    (h : D.RawOK) (f : D.Film B G) (b : Bool) : Cost B (matrixQ b G) :=
  fun _ e => (Valve.Q_all h f.level f.near f.cost b (in_view e)).1

lemma Crew.Q_full [Valve] {p : ℕ} {B : Box} {w : Wall} {g : Fabric} {d : VField}
    (h : Crew p B w g d) (b : Bool) : Full (matrixQ b g) :=
  fun y e => Valve.Q_det (h.slice b y (e.trans (by norm_num)))

/-- Twisted Iso bounds on one slab suffice. -/
lemma burst {u : Voice} {z : Circle} {P A : ℝ} (hp : 0 < P) {k : ℕ}
    (c : u.Class k univ) (tw : Twist P z u) (h : Iso k (Icc 0 P) u A) :
    Iso k univ u A := by
  obtain ⟨a, jet⟩ := (Ground.Iso_jnorm_iff (.Icc hp) (c.mono <| subset_univ _)).mp h
  refine (Ground.Iso_jnorm_iff .univ c).mpr ⟨a, fun x _ => ?_⟩
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico hp (x 0) 0
  let d : V 4 := tx (m * P) 0
  have hx : (x + d) 0 ∈ Icc 0 P := by simpa [d] using Ico_subset_Icc_self hm
  let L := (↑(z ^ (-m)) : ℂ) • ContinuousLinearMap.id ℝ (I → ℂ)
  have e : (fun y => u.uncurry (y + -d)) = fun y => L (u.uncurry y) := by
    funext y
    simp only [Ground.uncurry, Pi.add_apply, Pi.neg_apply, d, tx_zero, sp_add, sp_neg, sp_tx,
      neg_zero, add_zero]
    simpa [L] using congrFun (tw.int z.coe_ne_zero (-m) (y 0)) (sp y)
  have j := jnorm_clm_comp_of_le_one L (c.at (z := x + d) (mem_univ _))
    (L.opNorm_le_bound zero_le_one (fun v => by simp [L, norm_smul]))
  rw [← e, jnorm_comp_add_right, add_neg_cancel_right] at j
  exact j.trans (jet _ hx)

/-!
# Application: injectivity

Despite the high frequencies, rigging preserves one-sided injectivity
on every unitary fiber.
-/

variable {D : Desk} {B : Hy Box} {w : Hy Wall} {G : Hy Fabric} {R : Weights}

lemma gain (P : ℝ) (z : Circle) : Real.exp (0 * P) ≤ ‖(z : ℂ)‖ := by simp

section

variable [CovAPI] [Valve] [FloorAPI] [RoofAPI]

lemma Armed.safe (h : Armed D B w G R) :
    Ev (Safe D.p D.d G B) := by
  have hi := eventually_all.mpr (fun b => (h.rig b).inj)
  filter_upwards [h.crew, hi] with _ crew rig
  intro z b c tw reg inside eq
  rw [radius_eq] at inside
  have s := Inside.store inside (frame b)
  have cd : (store b (frame b) c).Class 32 univ :=
    store_class (fun y _ =>
      ((contDiff_outX b).contDiffAt.matrix_transpose).of_le (by decide))
      (fun i => (reg i).of_le (by decide)) b
  have out := crew.link s (fun i => (reg i).of_le (by decide)) (cd.of_le (by decide))
  simp only [test, eq] at out
  have zero := rig b (gain _ z) cd s.per (store_twist (frame_repeat _ b) tw _) s.ball
    (out.right .zero)
  rw [zero] at s
  exact s.left .zero (frame_full b)

end

/-!
# Application: one-sided macro solver

At the exact raw vacuum we solve with support, twist and slow
pricing. We work on the maximal domain; smaller radii allowed
for input are recovered for output by exit uniqueness.
-/

section

local notation "Loss" => Hy ℝ → Hy ℝ → Prop

def Wallet (R : Loss) (u : Hy (Ground (Fin 4 → ℂ))) : Prop :=
  ∀ k : ℕ, GBound R (Iso k univ) u 1

variable {β : Budget} {r : Loss} {u : Hy (Ground (Fin 4 → ℂ))}

lemma Wallet.cd (q : Wallet r u) (k : ℕ) : Ev (u.Class k univ) := by
  obtain ⟨_, h, -⟩ := q (k+1)
  exact h.mono fun g => Ground.Iso_class g isOpen_univ

lemma slab {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {P : Hy ℝ} {v : Hy (Ground E)}
    (q : GBound r (Iso k univ) v 1) : GBound r (Iso k (Icc 0 P)) v 1 :=
  q.map (.of_forall fun _ c => Ground.Iso_mono c (subset_univ _))

lemma expand {P : Hy ℝ} {z : Hy Circle} (hp : Ev (0 < P)) {k : ℕ}
    (pl : Player 0.13 P z u)
    (q : GBound r (Iso k (Icc 0 P)) u 1) : GBound r (Iso k univ) u 1 :=
  q.map (filter_all _ => fun _ => burst ¡hp ¡(pl.cd k) ¡pl.twist)

lemma Wallet.store {p : Hy ℕ} {b : Bool} {T : Hy (V 4 → Mat 4 4)}
    {c : Hy (Fin 2 → VField)} {z : Hy Circle}
    (q : Wallet r (store b T c)) (rep : Ev (Repeat p T))
    (tw : Ev (Twists p z c)) (ins : Ev (Inside b 0.13 c)) :
    Player 0.13 (shift p) z (store b T c) :=
  ⟨q.cd, ins.mono (fun i => (i.store T).per),
    filter_all _ => store_twist ¡rep ¡tw b, ins.mono (fun i => (i.store T).ball)⟩

lemma Post.rate (h : Post D B w) : subpow 1 D.K ≤ subpow 0 D.K :=
  h.raw.huge.subpow_anti (by decide)

lemma Post.low (h : Post D B w) : level 1 ≤ subpow 0 D.K :=
  le_trans (fun _ ⟨_,st,e⟩ => (subpow 1 D.K).down
    (e.mono fun v => v.trans (le_abs_self _)) (st.subpow_ok _)) h.rate

lemma unit_rate (z : Hy Circle) : ‖(z : ℂ)‖ ≲[β] 1 := by simp; exact .rfl

variable [RoofAPI]

lemma Post.song (h : Post D B w) (b : Bool) {z : Hy Circle}
    (pl : Player 0.13 D.P z u) (q : Wallet (subpow 0 D.K).Bound u) :
    ∃ v : Hy (Ground (Fin 4 → ℂ)), Player 0.13 D.P z v ∧
      Wallet (subpow 0 D.K).Bound v ∧ Ev (pipe D.p w b D.exact D.d v = u) := by
  have fort := h.fort b
  have bill := h.pantry.exact.c b
  obtain ⟨v,pv,e⟩ := fort.solve (.of_forall (gain _ z)) bill.class' pl
  have sends j : Sends (subpow 0 D.K) D.P (tee w b D.exact) j :=
    fun i => slab ((h.tee_price b j i).mono h.low)
  exact ⟨v, pv, fun j => expand h.span pv
    (fort.price (.of_forall (gain _ z)) h.rate (unit_rate z) bill.class'
      (fun k => slab ((bill.iso k).mono h.low)) sends pv pl e j (slab (q _))), e⟩

variable [FloorAPI] [Valve] [CovAPI]

lemma Post.bucket (h : Post D B w) : D.Bucket B := by
  intro z f b r hr tw fee ins
  rw [radius_eq] at hr
  have crew := h.exact.crew
  have q := Q_cost h.raw (h.report.enlarge h.report.exact h.low) b
  have base := (frame_cost h.report h.low b).2
  have s : Ev (Inside b 0.13 f) := ins.mono fun e => Inside.mono e hr.2
  have funds : Wallet (subpow 0 D.K).Bound (store b (matrixQ b D.exact) f) :=
    fun k => q.store (fun i => fee i k) b
  have p := funds.store (crew.mono fun v => Valve.Q_shift b v.echo) tw s
  obtain ⟨u,pl,cash,eq⟩ := h.song b p funds
  let c : Hy (Fin 2 → VField) := load b (frame b) u
  have budget (i : Fin 2) : CdSlow D.K (c i) := fun k => base.load (cash (k+1)) b i
  refine ⟨c, pl.twist.mono (fun e => load_twists (frame_repeat _ b) e b), budget, ?_⟩
  apply ev_and.mp
  have fc := eventually_all.mpr fun i => (fee i 0).tiny_isCd
  have cc := eventually_all.mpr fun i => (budget i 2).tiny_isCd
  filter_upwards [crew, eq, pl.per, pl.ball, pl.cd 2, s, ins, fc, cc] with
    _ crew eq per ball cd s ins fc cc
  have key := (frame_full b).load b per ball
  have image := crew.link key cc cd
  have right := s.store (matrixQ b D.exact)
  rw [← eq] at right
  exact ⟨key.shrink (frame_full b) (crew.clear hr cd per ball right fc ins),
    fun i => congrFun (image.left right (crew.Q_full b)) i⟩

end

/-!
# Application: negligible errors

'Half' uses support on one side. Small residual in Cartesian
gauges gives small wave equation error through the solver window,
and the weighted low stability estimate then returns a small
displacement. To phrase this at full gauge cost, interpolate in
the shape scale; high derivatives may be large to start with, but
none outgrow all polynomials.
-/

open Outward.Exact

section

variable {u f : Hy (Ground (Fin 4 → ℂ))}
    {P : Hy ℝ} {H : Hy (V 4 → ℝ)} {β : Budget}

lemma peel (w : Ev (Weight P H)) (low : ∀ x : Hy (V 4), H x ≲[β] 1)
    (c : Ev (Continuous u.uncurry)) :
    dn (cell P) 1 u.uncurry ≲[β] zn (cell P) H u.uncurry := by
  have h : dn (cell P) 1 u.uncurry ≲[β]
      xn (cell P) H (fun x => (H x)⁻¹ • u.uncurry x) := by
    have e := w.mono fun g => g.cont.inv₀ (fun x => (g.pos x).ne')
    apply dn_compare e (w.mono fun g x => (inv_pos.mpr (g.pos x)).le)
      (filter_all _ => (¡e).smul ¡c)
    intro x _
    change 1 * ‖u.uncurry x‖ ^ 2 ≲[β] (H x)⁻¹ * ‖(H x)⁻¹ • u.uncurry x‖ ^ 2
    simp only [one_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ugrow [low x, w.mono fun g => (g.pos x).ne']
  exact h.trans (.of_le (.of_forall (Real.sqrt_nonneg _)) (.of_forall
    (le_add_of_nonneg_left (Real.sqrt_nonneg _))))

lemma Wallet.cont {r : Hy ℝ → Hy ℝ → Prop} (q : Wallet r u) :
    Ev (Continuous u.uncurry) :=
  (q.cd 0).mono fun e => continuous_iff_continuousAt.mpr fun _ =>
    (e.at (mem_univ _)).continuousAt

lemma recover_dn (fund : Fund β P 1) (w : Ev (Weight P H))
    (low : ∀ x : Hy (V 4), H x ≲[β] 1)
    (cash : Wallet β.Bound u) (bill : Wallet β.Little f)
    (mor : zn (cell P) H u.uncurry ≲[β] dn (cell P) H f.uncurry) :
    dn (cell P) 1 u.uncurry ≺₀[β] 1 := by
  apply GRel.pre ((peel w low cash.cont).trans mor)
  apply dn_of_point (fund.pos.mono (fun h => h.le)) fund.upper low
  intro _ _
  obtain ⟨_,h,q⟩ := bill 0
  exact GRel.pre (.of_le (.of_forall (norm_nonneg _))
    (h.mono fun v => Ground.Iso_eval v (mem_univ _) _)) q

variable [ShapeAPI]

lemma recover_cash (fund : Fund β P 1)
    (pl : Player 0.13 P 1 u) (cash : Wallet β.Bound u)
    (d : dn (cell P) 1 u.uncurry ≺₀[β] 1) : Wallet β.Little u := by
  have hi (k : ℕ) : u ≲g[β, shape P 1 k] 1 :=
    fund.cost.of_iso (slab (cash k)) pl.twist pl.per (pl.cd k)
  have zero := (fund.dn_iff (hi 0).mem).mp d
  intro k
  exact expand (z := 1) fund.pos pl (fund.cost.iso (zero.shape_middle (hi _)) le_rfl)

end

section

local notation "rates " D:arg => poly 0 (Desk.K D)

lemma Armed.fund (h : Armed D B w G R) : Fund (rates D) D.P 1 := by
  have one := h.crew.mono fun v => (v.coast false).period
  refine ⟨⟨h.span, h.period.level_bound.mono (h.low.trans (subpow_le_poly ..)),
    .of_le (.of_forall zero_le_one) one⟩, .of_forall one_ne_zero, ?_, ?_⟩
  all_goals simp; exact .rfl

variable [RoofAPI] [ShapeAPI]

lemma Armed.restore (h : Armed D B w G R) (b : Bool)
    (u f : Hy (Ground (Fin 4 → ℂ)))
    (pl : Player 0.13 D.P 1 u) (cash : Wallet (rates D).Bound u)
    (bill : Wallet (rates D).Little f)
    (eq : Ev (pipe D.p w b G D.d u = f)) : Wallet (rates D).Little u := by
  have m := (h.rig b).mor (.of_forall (gain D.P 1)) (cash.cd 32)
    pl.per pl.twist pl.ball (bill.cd 32) eq
  apply recover_cash h.fund pl cash
  apply recover_dn h.fund (h.weight.weight b) _ cash bill
  · exact m.mono (h.rate.trans (subpow_le_poly ..))
  · exact fun x => (h.weight.bound b x).mono (h.low.trans (subpow_le_poly ..))

variable [FloorAPI] [Valve] [CovAPI]

lemma Armed.half (h : Armed D B w G R) (film : D.Film (rates D) G) : Half D B G := by
  intro b c tw pc inside residual
  rw [radius_eq] at inside
  obtain ⟨base, inv⟩ := frame_cost h.report film.level b
  let f : Hy (Fin 2 → VField) := fun i => test B D.d G (c i)
  have cash : Wallet (rates D).Bound (store b (frame b) c) :=
    fun k => base.store (fun i => pc i k) b
  have bill : Wallet (rates D).Little (store b (matrixQ b G) f) :=
    fun k => (Q_cost h.raw film b).store (fun i => residual i k) b
  have pl := cash.store (.of_forall (frame_repeat _ _)) tw inside
  have m := inside.mono fun s => Inside.store s (frame b)
  have cc := eventually_all.mpr (fun i => (pc i).isCd 2)
  have win := h.restore b _ _ pl cash bill (filter_all _ =>
    let out := (¡h.crew).link ¡m ¡cc ¡(cash.cd 2)
    out.right (out.inside.store _))
  intro i k
  apply (inv.load (win (k+1)) b i).congr
  exact m.mono fun s => congrFun
    (((frame_full b).load b s.per s.ball).left s (frame_full b)) i

end

/-! # Assembly -/

public theorem buildBrick [Sense] [Splice] [Oven.API] [Valve] [CovAPI]
    [WeatherAPI] [PanAPI] [PlateAPI] [SnowAPI]
    [Coord.KillingAPI] [Weak.API]
    [FloorAPI] [ShelterAPI] [RoofAPI] [ShapeAPI] : API where
  rule := by
    refine ⟨Square, fun high bay shields => Square.craft high bay shields, ?_⟩
    intro D B raw stock solver std sq
    obtain ⟨_, h⟩ := post raw stock std sq
    have play := h.exact.crew.mono fun e => e.play
    refine ⟨std, play, Oven.API.media D B raw stock solver std play h.bucket, ?_,
      fun gust _ cuff => hush raw std play gust cuff,
      fun gust wg cuff cd => (h.gust wg gust cuff cd).safe⟩
    intro G R gust wg cuff
    have a := h.gust wg gust.toGustLow cuff (gust.poly.isCd 500000)
    have f := h.report.gust gust
    exact (a.half f).shut h.report std play f

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Brick.ValveProof.buildValve
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.House.Brick.buildBrick

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Brick
