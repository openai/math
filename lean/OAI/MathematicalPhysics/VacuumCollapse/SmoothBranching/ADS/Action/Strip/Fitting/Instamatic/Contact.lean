module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Fitting.Instamatic.Exposure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord

/-!
# The screen comparison through the strip gauge

Continues launch calibration. At each point in the read ring:

* On the cylinder side the screen reading is (to sufficient
  accuracy) reading the time derivative of the metric perturbation.
* On the launch side we see the time derivative through the seed
  launch map. When transmitting the metric comparison we need
  smallness of a map Hessian on the screen, so we use precise
  fitting (the strip supplied the angular second derivative).

Changing frame gives a `sinc` correction, with an orthogonal change
irrelevant to the square. Thus we can compare the two squares.
-/

/-!
# Contact print

Finishes launch calibration.

* `Negative.estimate` compares the two integrands for calibration.
* `Direction.close` compares the integrals.

As in ADS Y the comparison of density factors has a slow error
(relative); by contrast the screen-squares comparison from the
first part yields a much faster absolute error even after paying
for the size of the integration.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Fitting.Instamatic

set_option autoImplicit false
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Auction

open Set Filter
open Ultra Years WGeo Canvas CEFE Align Launch Soft.Geo Front.Plate
open scoped Real Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped Launch.Price
sb_fix_matrix

attribute [local price_def] dew

attribute [local price_def] grain smudge blur grainTime

section
open scoped PolyFamily
/-! ## Vertical derivatives -/

open Matrix

def rise (x : V 4) (t : ℝ) := x + t • up

lemma rise_zero (x : V 4) : rise x 0 = x := by simp [rise]

lemma rise_space (x : V 4) (t : ℝ) : space (rise x t) = space x := by
  funext i
  simp [space, rise, up, vecT_succ]

lemma rise_exp (x : V 4) (t : ℝ) :
    ESU.exp (rise x t) = (x 0 + t, (ESU.exp x).2) := by
  rw [ESU.exp, rise_space]
  simp [rise, up, ESU.exp]

lemma rise_der (x : V 4) : HasDerivAt (rise x) up 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const up).const_add x

section
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma derivative_high {x : V 4} {f : V 4 → E} (hd : DifferentiableAt ℝ f x) :
    HasDerivAt (f ∘ rise x) (fderiv ℝ f x up) 0 :=
  HasFDerivAt.comp_hasDerivAt 0 (by rw [rise_zero]; exact hd.hasFDerivAt) (rise_der x)

lemma rise_time {f : ESU → E} (hf : Cm ESU ∞ f) (x : V 4) :
    HasDerivAt (read f ∘ rise x) (Ederiv 0 f (ESU.exp x)) 0 := by
  have h : HasDerivAt (fun s => f (s, (ESU.exp x).2))
      (Ederiv 0 f (ESU.exp x)) (x 0 + 0) := by
    rw [add_zero]
    exact hasDerivAt_Ederiv ((hf _).of_le (by decide))
  have hc := h.scomp 0 ((hasDerivAt_id' _).const_add (x 0))
  rw [one_smul] at hc
  exact hc.congr_of_eventuallyEq (.of_forall fun t => by simp only [read, Function.comp_apply,
    rise_exp])

lemma linear_deriv [FiniteDimensional ℝ E] {L : E → F} {f : ℝ → E} {v : E}
    (hl : IsLinearMap ℝ L) (hf : HasDerivAt f v 0) :
    HasDerivAt (L ∘ f) (L v) 0 :=
  (hl.mk' _).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf

lemma bilinear_deriv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {L : E → F → G}
    {f : ℝ → E} {v : E} {g : ℝ → F} {w : F}
    (hl : IsBilinearMap ℝ L) (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0) :
    HasDerivAt (fun t => L (f t) (g t)) (L v (g 0) + L (f 0) w) 0 := by
  obtain ⟨Q, rfl⟩ := toContinuous hl
  exact (Q.hasFDerivAt.comp_hasDerivAt 0 hf).clm_apply hg

end

lemma leg_linear : IsLinearMap ℝ legPart := by poly_fam

lemma solder_eq (u : Phase) : u.solder = 1 + legPart u.a := by
  have he : legPart ESU.A₀ = 1 := by
    ext i j
    change ESU.leg j i = _
    simp [ESU.leg, Pi.single_apply, Matrix.one_apply]
  change legPart _ = _
  rw [leg_linear.map_add, he]

lemma var_bilinear : IsBilinearMap ℝ solderVar := by
  constructor <;> intros <;>
    simp only [solderVar, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_add] <;> abel

def polarForm (e d : Mat 4 4) := eᵀ * ESU.eta * d

lemma polar_bilinear : IsBilinearMap ℝ polarForm := by
  constructor <;> intros <;>
    simp only [polarForm, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]

/-- Velocity quantities on the solder and cylinder-frame metric. -/
def solderDot (f : ESU → Phase) (p : ESU) :=
  legPart (Ederiv 0 (Phase.a ∘ f) p)

def speed (f : ESU → Phase) (p : ESU) :=
  solderVar (f p).solder (solderDot f p)

def coat (a : Frm TAlg) :=
  legPart (christ₁ a 0 - action a 0)

lemma coat_linear : IsLinearMap ℝ coat := by
  constructor
  · intro x y
    simp only [coat, christ₁_linear.map_add, action_linear.map_add, Pi.add_apply,
      add_sub_add_comm, leg_linear.map_add]
  · intro c x
    simp only [coat, christ₁_linear.map_smul, action_linear.map_smul, Pi.smul_apply,
      ←smul_sub, leg_linear.map_smul]

def click (v : State) := legPart (v.grad 0)

lemma click_linear : IsLinearMap ℝ click :=
  ⟨fun _ _ => leg_linear.map_add .., fun _ _ => leg_linear.map_smul ..⟩

lemma click_dot (f : ESU → Phase) (p : ESU) :
    solderDot f p = click (graph f p) + coat (f p).a := by
  change legPart _ = legPart (connGrad (Phase.a ∘ f) p 0) + legPart _
  rw [←leg_linear.map_add, grad_eq, Pi.add_apply, Pi.sub_apply]
  congr 1
  change Ed _ p 0 = _ + (christ₁ ((Phase.a ∘ f) p) 0 - action ((Phase.a ∘ f) p) 0)
  abel

section
variable {f g : ESU → Phase}

lemma first_cd (hf : Cm ESU ∞ f) (p : ESU) : CmAt ESU 1 (Phase.a ∘ f) p :=
  (hf p).fst.of_le (by decide)

lemma dot_sub (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (p : ESU) :
    solderDot (f-g) p = solderDot f p - solderDot g p := by
  unfold solderDot
  rw [←leg_linear.map_sub]
  congr 1
  exact frD_sub _ (first_cd hf p) (first_cd hg p) _

lemma solder_deriv (hf : Cm ESU ∞ f) (x : V 4) :
    HasDerivAt (fun t => (f (ESU.exp (rise x t))).solder) (solderDot f (ESU.exp x)) 0 := by
  simp only [solder_eq]
  exact (linear_deriv leg_linear (rise_time (f := Phase.a ∘ f) (fun p => (hf p).fst) x)).const_add 1

lemma speed_deriv (hf : Cm ESU ∞ f) (x : V 4) :
    HasDerivAt (fun t => (f (ESU.exp (rise x t))).metric) (speed f (ESU.exp x)) 0 := by
  have h := bilinear_deriv polar_bilinear (solder_deriv hf x) (solder_deriv hf x)
  rw [rise_zero] at h
  exact h

lemma dot_fst (hf : Cm ESU ∞ f) (p : ESU) :
    solderDot f p = legPart (Ederiv 0 f p).a := by
  suffices Ederiv 0 (Phase.a ∘ f) p = (Ederiv 0 f p).a from congrArg legPart this
  exact (hasDerivAt_Ederiv (first_cd hf p)).unique
    (hasDerivAt_Ederiv ((hf p).of_le (by decide))).fst

lemma speed_difference (hf : Cm ESU ∞ f) (hg : Cm ESU ∞ g) (p : ESU) :
    speed f p - speed g p - solderVar (g p).solder (click (graph (f-g) p)) =
      solderVar (legPart ((f-g) p).a) (solderDot f p) +
        solderVar (g p).solder (coat ((f-g) p).a) := by
  have he : (f p).solder = legPart ((f-g) p).a + (g p).solder := by
    rw [solder_eq, solder_eq, add_left_comm, ←leg_linear.map_add]
    rw [show ((f-g) p).a = (f p).a - (g p).a from rfl, sub_add_cancel]
  have hd : solderVar (g p).solder (solderDot f p) =
      solderVar (g p).solder (solderDot (f-g) p) + solderVar (g p).solder (solderDot g p) := by
    rw [←var_bilinear.add_right, dot_sub hf hg, sub_add_cancel]
  rw [speed, speed, he, var_bilinear.add_left, hd, click_dot (f-g), var_bilinear.add_right]
  abel

end

def Photo.pt (p : Photo) := ESU.exp p.X

section

lemma Shade.dot {b : Budget} {A : Hy ℝ} {f : Hy (ESU → Phase)} {p : Hy ESU}
    (hg : Shade b A (graph f p)) :
    Shade b A (solderDot f p) :=
  ((hg.linear click_linear).add
    (hg.linear (show IsLinearMap ℝ (fun v : State => coat v.vals.a) from
      ⟨fun _ _ => coat_linear.map_add .., fun _ _ => coat_linear.map_smul ..⟩))).eq (click_dot ..)

variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]
variable [Voyage] [Shot]

section
variable [UIdx]

namespace Photo

def solder (p : Photo) := (pump p.pt).solder

/-- Velocity perturbation (metric in cylinder frame). -/
def rawSpeed (p : Photo) := speed (seed control) p.pt - speed pump p.pt

/-- Read the augmented gradient before screen reduction. -/
def velocity (p : Photo) := solderVar p.solder (click (paper (seed control) p.pt))

/-- Screen reading. -/
def reading (p : Photo) := Screen.tf p.solder p.θ p.velocity

def cropSpeed (p : Photo) := scrTF p.θ p.rawSpeed

/-- Screen-speed after change to Cartesian polar frame. -/
def polarSpeed (p : Photo) := scrTF p.θ (pull p.rawSpeed (ESU.expJac p.X))

end Photo

end

-- Fixed assumptions for these internal lemmas.

set_option linter.unusedSectionVars false
variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]

namespace Negative
variable {p : Hy Photo}
variable (h : Negative p)
include h

lemma z_cos : Ev (ESU.z p.pt = Real.cos p.χ) :=
  h.χ_dist.mono fun he => by rw [←he]; exact S3.z_exp _

lemma z_pos : Ev (0 < ESU.z p.pt) := by
  filter_upwards [h.z_cos, h.χ_pos, h.χ_mid] with i he hp hu
  rw [he]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hp, Real.pi_pos],
    by linarith only [hu, Real.pi_pos]⟩

lemma smooth_pump : Ev (Cm ESU ∞ pump) := StageOK.background.mono fun h => h.smooth

lemma initial : Ev (Initial control) :=
  (Basic.valid.and h.play.mem).mono fun z => z.1 _ z.2

lemma book : Ev (Cm ESU ∞ (seed control)) :=
  h.initial.mono fun h => h.book.smooth

lemma soft_tube {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ESU → E)} (hf : Tube span rope m f) :
    Shade strap grain (f p.pt) :=
  Shade.cash (hf p.X h.spanX).val grain_cash

lemma smooth_graph : Shade strap grain (graph (calm control - pump) p.pt) :=
  h.soft_tube h.toDirection.folds.smooth

lemma sharp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (ESU → E)} {d : ℕ} (hf : Band span (slide control) d f) :
    Shade strap (m / p.W ^ d) (f p.pt) := by
  refine Shade.congr (hf.sharp p.t p.θ p.χ
    ((h.time.mono fun ht => snug_span ht).and (h.unit.and
      (h.radius.mono fun hr => roll_collar hr)))).val ?_
  exact h.unit.mono fun hu => by rw [Function.comp_apply, chart_zero _ _ hu, spoke_polar]; rfl

lemma pulse_graph :
    Shade strap p.ε (graph (seed control - calm control) p.pt) :=
  (h.sharp h.toDirection.folds.pulse).mono (by price [rates p])

lemma grain_to_ε : grain ≲[strap] p.ε := by price [grain_low p, strapRope]

lemma perturbation_dot :
    Shade strap p.ε (solderDot (seed control - pump) p.pt) := by
  refine (h.pulse_graph.dot.add (h.smooth_graph.dot.mono h.grain_to_ε)).congr ?_
  filter_upwards [h.initial, h.smooth_pump] with i hi hp
  rw [dot_sub hi.book.smooth hp, dot_sub hi.book.smooth hi.smooth,
    dot_sub hi.smooth hp, sub_add_sub_cancel]

lemma perturbation_leg :
    Shade strap grain (((seed control - pump) p.pt).a) := by
  have ht : Shade strap grain (((seed control - calm control) p.pt).a) :=
    (h.sharp h.toDirection.folds.conn).mono (by price [])
  have hq : Shade strap grain (((calm control - pump) p.pt).a) :=
    h.smooth_graph.linear (show IsLinearMap ℝ (fun v : State => v.vals.a) from
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
  exact ht.link hq

lemma click_fee : Shade strap p.ε (click (paper (seed control) p.pt)) :=
  (h.perturbation_dot.sub
    ((h.perturbation_leg.mono h.grain_to_ε).linear coat_linear)).eq (by
      intro
      rw [paper, click_dot, add_sub_cancel_right])

lemma pump_small (v : List (Fin 4)) :
    Shade .base smudge (Ederivs v pump p.pt) := by
  unfold Shade
  price [show Ev (‖Ederivs v pump p.pt‖ ≤ M ^ (0.483:ℝ)) from
    (StageOK.small v).mono fun z => z _]

lemma leg_lin : IsLinearMap ℝ (fun u : Phase => legPart u.a) :=
  ⟨fun _ _ => leg_linear.map_add .., fun _ _ => leg_linear.map_smul ..⟩

lemma solder_close : Shade .base smudge (p.solder - 1) :=
  ((h.pump_small []).linear h.leg_lin).eq (by
    intro
    rw [Photo.solder, solder_eq, add_sub_cancel_left]
    rfl)

lemma solder_tight : Shade strap smudge (p.solder - 1) :=
  h.solder_close.widen (Budget.base_le _)

lemma solder_cost : Shade strap 1 p.solder :=
  (Shade.const 1).after (h.solder_tight.mono (by price []))

lemma dot_cost : Shade strap 1 (solderDot (seed control) p.pt) := by
  have hp : Shade .base smudge (solderDot pump p.pt) :=
    ((h.pump_small [0]).linear h.leg_lin).congr (h.smooth_pump.mono fun z => dot_fst z _)
  exact ((hp.widen (Budget.base_le strap)).mono (by price [])).after
    ((h.perturbation_dot.mono (by price [ε_cap p, coinStrap])).congr
      ((h.book.and h.smooth_pump).mono fun z => (dot_sub z.1 z.2 _).symm))

lemma velocity_fee : Shade strap p.ε p.velocity :=
  (h.solder_cost.bilinear h.click_fee var_bilinear).mono (by aprice [])

/-- The screen reads metric speed, modulo a tiny lower order perturbation. -/
lemma speed_error : Shade strap grain (p.rawSpeed - p.velocity) := by
  refine ((((h.perturbation_leg.linear leg_linear).bilinear h.dot_cost var_bilinear).mono
    (by aprice [])).add
      ((h.solder_cost.bilinear (h.perturbation_leg.linear coat_linear) var_bilinear).mono
        (by aprice []))).congr ?_
  exact (h.book.and h.smooth_pump).mono fun z => speed_difference z.1 z.2 _

lemma peak : blur * p.ε ≲[strap] p.ε := by price []

lemma speed_fee : Shade strap p.ε p.cropSpeed :=
  h.θ_shade.screen_fee
    (h.velocity_fee.after (h.speed_error.mono h.grain_to_ε))

lemma reading_error : Shade strap (blur*p.ε) (p.reading - p.cropSpeed) := by
  obtain ⟨v, hv⟩ := h.θ_near
  refine ((tf_fee h.velocity_fee h.solder_tight (by price [MSmall]) hv).mono
    (by price [])).link ?_
  exact ((h.θ_shade.screen_fee h.speed_error.swap).mono (by price [absorbs p])).eq
    (screen_sub ..).symm

lemma reading_fee : Shade strap p.ε p.reading :=
  h.speed_fee.after (h.reading_error.mono h.peak)

lemma reading_sq :
    Shade strap (blur * p.ε^2) (scrSq p.reading - scrSq p.cropSpeed) :=
  (h.reading_fee.sq_gap h.speed_fee h.reading_error).mono (by aprice [])

lemma polar_sq :
    Ev (scrSq p.polarSpeed = Real.sinc p.χ ^ 4 * scrSq p.cropSpeed) := by
  filter_upwards [h.χ_dist, h.unit, h.χ_pos] with i h hu hp
  rw [←h]
  exact screen_polar_sq p.X (by
    rw [dir, show rad (space p.X) = p.χ from h, Photo.X, spoke, space_vecT,
      inv_smul_smul₀ hp.ne']) hu _

end Negative
end

/-! ## Transmitting metric data through the gauge -/

lemma change_frame {x : V 4} (hx : ρ x < π) : fr x * ESU.expJac x = 1 := by
  have h := ESU.logJac_expJac (chi_lt hx)
  rw [ESU.log_exp hx] at h
  rw [fr, frJac, Matrix.one_mul]
  exact h

lemma rise_jac (x : V 4) (t : ℝ) : ESU.expJac (rise x t) = ESU.expJac x := by
  rw [ESU.expJac_eq, ESU.expJac_eq, rise_space]

lemma factor_exp (x : V 4) : factor 1 x = ESU.z (ESU.exp x) := by
  rw [factor, one_mul]
  exact (S3.z_exp (space x)).symm

def tint (f : V 4 → V 4) (x : V 4) := factor 1 x * (factor 1 (f x))⁻¹

def foil (f : V 4 → V 4) (θ : V 3) (x : V 4) :=
  tint f x • (jacmat f x * panel θ)

lemma good_tint {f : Canvas.Gauge} {x : V 4} (hf : f.Good x)
    (hz : 0 < ESU.z (ESU.exp x)) :
    tint f.map x = f.scale x := by
  rw [←factor_exp, hf.factor_eq] at hz
  rw [tint, hf.factor_eq, mul_inv_cancel_right₀ (right_ne_zero_of_mul hz.ne')]

lemma good_foil {f : Canvas.Gauge} {x : V 4} (hf : f.Good x) (hz : 0 < ESU.z (ESU.exp x))
    (g : FabricMetric) (θ : V 3) :
    pull (g (f.map x)) (foil f.map θ x) = pull (f.act g x) (panel θ) := by
  rw [foil, good_tint hf hz, pull_smul, pull_mul, Gauge.act, smul_pull]
  rfl

lemma metric_rep [Theory] {g r : FabricMetric} {x : V 4} {I : Set ℝ}
    (hx : x ∈ plate I) (hg : polarChart.Fits g r x) :
    pull (polarChart.rep g (ESU.exp x)).metric (ESU.expJac x) = g x := by
  have he : (polarChart.rep g (ESU.exp x)).metric = pull (g x) (fr x) := by
    rw [fr_eq]
    exact (hg.output.metric (high hx)).trans
      (congrArg (fun y => pull (g y) _) (halfLE hx))
  rw [he, ←pull_mul, change_frame (source hx), pull_one]

lemma pull_linear (P : Mat 4 3) : IsLinearMap ℝ (pull · P) :=
  ⟨fun _ _ => by rw [pull, Matrix.mul_add, Matrix.add_mul]; rfl,
    fun _ _ => smul_pull ..⟩

lemma metric_seam [Request] [Design] [Scene] [Dial] [Fleet] [Seed] [Decks] [Voyage] [UIdx]
    [Wave.Puffer] [Yard] {w : Control} (hw : Strip.Window w) {x : V 4} (hx : ρ x < π)
    (hz : 0 < ESU.z (ESU.exp x)) (ht : x 0 ∈ Icc (time (-1)) (time 6)) (θ : V 3) :
    pull (seed w (ESU.exp x)).metric (ESU.expJac x * panel θ) =
      pull (launch w (read (seam w) x)) (foil (read (seam w)) θ x) := by
  have hj : seamMat w (ESU.exp x) = jacmat (read (seam w)) x * fr x := by
    ext i j
    have he := frame_read ((hw.smooth _).of_le (by decide)) hx j
    rw [←jacmat_mulVec] at he
    exact congr_fun he i
  rw [←smul_inv_smul₀ (pow_ne_zero 2 hz.ne') (seed w (ESU.exp x)).metric,
    hw.metric _ ⟨ht, hz.le⟩ hz, smul_pull, ←pull_mul, hj, Matrix.mul_assoc,
    ←Matrix.mul_assoc (fr x), change_frame hx, Matrix.one_mul, phys,
    smul_pull, smul_smul, foil, pull_smul, tint, mul_pow, inv_pow, factor_exp x]
  rfl

def track (p : Photo) {E : Type} (f : V 4 → E) := f ∘ rise p.X

lemma track_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (p : Photo) {L : E → F} (hl : IsLinearMap ℝ L) {f : V 4 → E} {a : E}
    (h : HasDerivAt (track p f) a 0) :
    HasDerivAt (track p (fun x => L (f x))) (L a) 0 :=
  linear_deriv hl h

lemma start (p : Photo) {E : Type} (f : V 4 → E) : track p f 0 = f p.X :=
  congrArg f (rise_zero _)

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]
variable [Voyage] [Shot]

section
variable [UIdx]
namespace Photo

def actual (p : Photo) := track p (foil κ p.θ)

def aligned (p : Photo) := track p (foil stand.map p.θ)

/-- Perturbed screen metric as seen from the cylinder frame. -/
def cylinder (p : Photo) :=
  track p fun x => pull
    ((seed control (ESU.exp x)).metric - (pump (ESU.exp x)).metric)
    (ESU.expJac p.X * panel p.θ)

/-- Template for this perturbation directly from the launch pulse metric. -/
def template (p : Photo) :=
  track p fun x => pull (pulse (κ x)) (panel p.θ)

/-- Correction due to transporting its screen arguments. -/
def shift (p : Photo) :=
  track p fun x => pull (pulse (κ x)) (foil κ p.θ x) - pull (pulse (κ x)) (panel p.θ)

/-- Correction due to two different gauges on the fill. -/
def drift (p : Photo) :=
  track p fun x => pull (arena.fill (κ x)) (foil κ p.θ x) -
    pull (arena.fill (stand.map x)) (foil stand.map p.θ x)

/-- Correction for alignment. -/
def static (p : Photo) :=
  track p fun x => pull ((ground - Yard.polar Yard.g) x) (panel p.θ)

end Photo
end

-- Fixed assumptions for these internal lemmas.

set_option linter.unusedSectionVars false
variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]

lemma easel_data :
    Ev (∀ x ∈ plate easel, stand.Good x ∧
      pull (pump (ESU.exp x)).metric (ESU.expJac x) = Yard.polar Yard.g x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  have hs : Sample x := hx
  filter_upwards [hx, hs.good, hs.yard_canonical, hs.yard_fit] with i hx hg he hr
  obtain ⟨_, hr⟩ := hr
  rw [he]
  exact ⟨hg, metric_rep hx hr⟩

namespace Negative
variable {p : Hy Photo}
variable (h : Negative p)
include h

lemma local_setup : Ev (∀ᶠ t in 𝓝 0,
    let x := rise p.X t
    x ∈ plate easel ∧ stand.Good x ∧
      pull (pump (ESU.exp x)).metric (ESU.expJac x) = Yard.polar Yard.g x ∧
      0 < ESU.z (ESU.exp x) ∧ x 0 ∈ Icc (time (-1)) (time 6)) := by
  filter_upwards [easel_data, h.time, h.sampleX.mem, h.z_pos] with i hd ht hx hz
  have hc : Tendsto (fun t => rise p.X t 0) (𝓝 0) (𝓝 p.t) := by
    change Tendsto _ _ (𝓝 (p.X 0))
    conv_rhs => rw [←rise_zero p.X]
    exact (continuous_apply _).continuousAt.comp (rise_der p.X).continuousAt
  filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds (snug ht)),
    hc.eventually (isOpen_Ioo.mem_nhds hx.1)] with t ht ht'
  have hr : rise p.X t ∈ plate easel := ⟨ht', by rw [ρ, rise_space]; exact hx.2⟩
  exact ⟨hr, (hd _ hr).1, (hd _ hr).2, by rw [rise_exp]; exact hz, ht.1.le, ht.2.le⟩

lemma template_identity :
    Ev (p.cylinder - p.template =ᶠ[𝓝 0] p.shift + p.drift + p.static) := by
  filter_upwards [h.port, h.local_setup] with i hw hn
  refine hn.mono fun t z => ?_
  obtain ⟨hx, hg, hm, hz, ht⟩ := z
  have he : pull (seed control (ESU.exp (rise p.X t))).metric
      (ESU.expJac (rise p.X t) * panel p.θ) =
        pull (launch control (κ (rise p.X t))) (foil κ p.θ (rise p.X t)) :=
    metric_seam hw (source hx) hz ht p.θ
  simp only [Photo.cylinder, Photo.template, Photo.shift, Photo.drift, Photo.static, track,
    pulse, ground, Function.comp_apply, Pi.add_apply, Pi.sub_apply, sub_pull]
  rw [←rise_jac _ t, he, pull_mul, hm, good_foil hg hz]
  abel

end Negative
end

/-! ## Pricing the angular differential -/

lemma proj_column {θ : V 3} (hu : rad θ = 1) (j : Fin 3) :
    ‖scrProj θ *ᵥ Pi.single j 1‖ ≤ 1 := by
  have ht (i) : |θ i| ≤ 1 := (norm_le_pi_norm θ i).trans ((norm_le_rad θ).trans hu.le)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp [Matrix.mulVec_single, scrProj, Matrix.one_apply]
  have hm : |θ i * θ j| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht i)).trans (ht j)
  change |(if i = j then 1 else 0) - θ i * θ j| ≤ 1
  split
  · subst i
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hm).2],
      by linarith only [mul_self_nonneg (θ j)]⟩
  · simpa using hm

def pick (P : Mat 4 3) : (V 4 →L[ℝ] V 4) →L[ℝ] Mat 4 3 :=
  LinearMap.toContinuousLinearMap {
    toFun L := (matCL 4 4).symm L * P
    map_add' := fun _ _ => by rw [map_add, Matrix.add_mul]
    map_smul' := fun _ _ => by rw [map_smul, Matrix.smul_mul]; rfl }

lemma pick_action (P : Mat 4 3) (L : V 4 →L[ℝ] V 4) (v : V 3) :
    pick P L *ᵥ v = L (P *ᵥ v) := by
  change ((matCL 4 4).symm L * P) *ᵥ v = _
  rw [←mulVec_mulVec]
  exact congrArg (· (P *ᵥ v)) ((matCL 4 4).apply_symm_apply L)

lemma angular_norm {θ : V 3} {L : V 4 →L[ℝ] V 4} {A : ℝ} (hu : rad θ = 1)
    (hA : 0 ≤ A)
    (h : ∀ v : V 3, θ ⬝ᵥ v = 0 → ‖v‖ ≤ 1 → ‖L (vecT 0 v)‖ ≤ A) :
    ‖pick (panel θ) L‖ ≤ A := by
  refine (Matrix.norm_le_iff hA).mpr fun i j => ?_
  have he : ‖pick (panel θ) L *ᵥ Pi.single j 1‖ ≤ A := by
    rw [pick_action, panel_vec]
    exact h _ (screen_transverse hu _) (proj_column hu j)
  simpa [Matrix.mulVec_single] using (norm_le_pi_norm _ i).trans he

def differential (p : Photo) (f : V 4 → V 4) :=
  track p fun x => jacmat f x * panel p.θ

lemma cd_rise (x : V 4) : ContDiff ℝ ∞ (rise x) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

lemma angular_deriv (p : Photo) {f : V 4 → V 4} (hf : ContDiffAt ℝ ∞ f p.X) :
    let f' := fderiv ℝ (fderiv ℝ f) p.X up
    ContDiffAt ℝ ∞ (differential p f) 0 ∧
      HasDerivAt (differential p f) (pick (panel p.θ) f') 0 := by
  let L := pick (panel p.θ)
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) p.X := hf.fderiv_right le_rfl
  exact ⟨L.contDiff.contDiffAt.comp _ ((show ContDiffAt ℝ ∞ _ (rise p.X 0) by rwa [rise_zero])
    |>.comp _ (cd_rise p.X).contDiffAt), L.hasFDerivAt.comp_hasDerivAt _
      (derivative_high (hd.differentiableAt (by decide)))⟩

lemma differential_sub (p : Photo) {f g : V 4 → V 4}
    (hf : ContDiffAt ℝ ∞ f p.X) (hg : ContDiffAt ℝ ∞ g p.X) :
    differential p f - differential p g =ᶠ[𝓝 0] differential p (f-g) := by
  have ht : Tendsto (rise p.X) (𝓝 0) (𝓝 p.X) :=
    by simpa only [rise_zero] using (rise_der p.X).continuousAt.tendsto
  have hk : 1 ≤ (∞ : ℕ∞ω) := by decide
  filter_upwards [ht.eventually ((hf.of_le hk).eventually (by decide)),
    ht.eventually ((hg.of_le hk).eventually (by decide))] with t hf hg
  change pick (panel p.θ) _ - pick (panel p.θ) _ = pick (panel p.θ) (fderiv ℝ (f-g) (rise p.X t))
  rw [fderiv_sub (hf.differentiableAt (by decide)) (hg.differentiableAt (by decide)), map_sub]

lemma factor_cd : ContDiff ℝ ∞ (factor 1) := by
  rw [show factor 1 = read ESU.z from funext factor_exp]
  exact contDiff_iff_contDiffAt.mpr fun _ => cd_read (ESU.cm_z _)

lemma factor_zero : factor 1 0 = 1 := by
  simp [factor]

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]
variable [Voyage] [Shot]

-- Fixed assumptions for these internal lemmas.

set_option linter.unusedSectionVars false
variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]

lemma baseTiny : r0 ≺[.base] 1 := by price []

lemma toll_to_blur (p : Hy Photo) : grain ≲[coin] blur * p.ε := by
  price [absorbs p]

namespace PatchAt
variable {p : Hy Photo} {x : Hy (V 4)} (h : PatchAt p x)
include h

lemma near : Ultra.Near (𝓝 0) x := by
  have hx : Ev (‖x‖ ≤ 2*r0) := by
    filter_upwards [deck_time h.sample.deck, h.annulus] with i hx ha
    refine (pi_norm_le_iff_of_nonneg (by linarith only [r0_pos] : 0 ≤ 2*r0)).mpr fun i => ?_
    cases i using Fin.cases
    · exact hx
    · exact ((norm_le_pi_norm (space x) _).trans (norm_le_rad _)).trans
        (ha.2.trans (by linarith only [r0_pos]))
  exact Shade.near (by unfold Shade; simp only [sub_zero]; price [hx]) baseTiny

lemma factor_i : AllJetAt coin 1 (factor 1)⁻¹ x :=
  .of_near (factor_cd.contDiffAt.inv (by rw [factor_zero]; exact one_ne_zero)) h.near

end PatchAt

namespace Negative
variable {p : Hy Photo}
variable (h : Negative p)
include h

lemma high_fee {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {A : Hy ℝ} (hf : JetAt coin 1 A f p.X) :
    Striplet coin A (track p f) := by
  have hx : Striplet coin 1 (rise p.X) :=
    (Shade.line (dishBound h.sampleX.here)).add
      (Striplet.scale (JetAt.id (.const _)) (Shade.const up).line)
  exact hx.jet.comp_left (hf.congr_point (.of_forall (rise_zero _).symm)) (.const _)

lemma panel_line : Striplet coin 1 (fun _ => panel p.θ) :=
  h.θ_shade.panel_fee.line

lemma differential_twins :
    Striplet coin (blur * p.ε) (differential p κ - differential p stand.map) := by
  refine Striplet.congr ?_ ((h.smooth_map.and h.smooth_A).mono fun z =>
    differential_sub _ z.1.contDiffAt z.2)
  refine Striplet.of_der ?_ ?_ ((h.smooth_map.and h.smooth_A).mono fun z =>
    angular_deriv _ (z.1.contDiffAt.sub z.2))
  · have hv : Shade coin grain (jacmat (κ - stand.map) p.X) :=
      ((JetAt.fderiv (k := 0) h.twins).map (matCL 4 4).symm.toContinuousLinearMap).val
    exact ((hv.mm1 h.panel_line.val).eq (start _ _)).mono (toll_to_blur p)
  · have hv : Ev (‖pick (panel p.θ) (fderiv ℝ (fderiv ℝ (κ-stand.map)) p.X up)‖ ≤
        M ^ (0.2:ℝ) * p.ε) := by
      filter_upwards [h.fitup, h.unit, show Ev (0 ≤ M ^ (0.2:ℝ)*p.ε) by price [rates p]]
        with i h hu hA
      exact angular_norm hu hA h.2.2
    unfold Shade
    price [hv]

lemma differential_align :
    Striplet coin blur (differential p stand.map - (fun _ => panel p.θ)) := by
  have he [UIdx] : (fun _ => panel p.θ) = differential p id := by
    funext
    rw [differential, track, Function.comp_apply, jacmat_id, Matrix.one_mul]
  have hd : Striplet coin dew (track p (jacmat (stand.map - id))) :=
    h.high_fee (h.sampleX.map_fee.fderiv.map (matCL 4 4).symm.toContinuousLinearMap 1)
  refine ((hd.mm h.panel_line).mono (by price [])).congr (h.smooth_A.mono fun hs => ?_)
  rw [he]
  exact differential_sub p hs contDiffAt_id

lemma differential_fix : Striplet coin 1 (differential p stand.map) :=
  h.panel_line.after (h.differential_align.mono (by price []))

lemma center_fee : JetAt coin 1 1 κ p.X :=
  ((h.twins.mono (show grain ≲[coin] 1 by price [])).add (h.sampleX.map_one 1)).congr
    (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))

lemma compose_twins {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Hy (V 4 → E)} (hf : ∀ x : Hy (V 4), PatchAt p x → AllJetAt coin 1 f x) :
    Striplet coin grain (track p (f ∘ κ) - track p (f ∘ stand.map)) :=
  h.high_fee ((h.twins.comp_sub h.center_fee (h.sampleX.map_one 1)
    (fun x hx => hf x (h.tracksZ.toPatchAt.thru h.align hx) 2) (.const _)).mono (by price []))

lemma tint_twins :
    Striplet coin (blur*p.ε) (track p (tint κ) - track p (tint stand.map)) := by
  have hz : Striplet coin 1 (track p (factor 1)) :=
    h.high_fee (AllJetAt.of_near factor_cd.contDiffAt h.here.near 1)
  refine ((hz.shade (h.compose_twins fun _ hx => hx.factor_i)).mono
    (toll_to_blur p)).at_all fun t => ?_
  exact (mul_sub ..).symm

lemma tint_fixed :
    Striplet coin blur (track p (tint stand.map) - fun _ => 1) :=
  ((h.high_fee (h.sampleX.scale_fee 1)).mono (by price [])).congr
    (h.local_setup.mono fun hn => hn.mono fun _ z =>
      congrArg (· - 1) (good_tint z.2.1 z.2.2.2.1))

lemma tint_fee : Striplet coin 1 (track p (tint κ)) :=
  ((Shade.const 1).line.after (h.tint_fixed.mono (by price []))).after
    (h.tint_twins.mono (by price [ε_cap p]))

lemma foil_twins : Striplet coin (blur*p.ε) (p.actual - p.aligned) :=
  ((h.tint_fee.shade h.differential_twins).add
    (h.tint_twins.scale h.differential_fix)).at_all fun t => by
      rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, smul_sub, sub_smul,
        sub_add_sub_cancel]
      rfl

lemma foil_fixed :
    Striplet coin blur (p.aligned - fun _ => panel p.θ) :=
  ((h.tint_fixed.scale h.differential_fix).add h.differential_align).at_all fun t => by
    rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, sub_smul, one_smul,
      sub_add_sub_cancel]
    rfl

lemma aligned_fee : Striplet coin 1 p.aligned :=
  h.panel_line.after (h.foil_fixed.mono (by price []))

lemma foil_move : Striplet coin blur (p.actual - fun _ => panel p.θ) :=
  (h.foil_twins.mono (by price [ε_cap p])).link h.foil_fixed

lemma actual_fee : Striplet coin 1 p.actual :=
  h.panel_line.after (h.foil_move.mono (by price []))

/-! ## Differentiating the transmitted data -/

lemma pulse_jet : JetAt coin 1 p.ε pulse p.Z := by
  have hs := h.tracksZ.toPatchAt.pulse_cd
  refine JetAt.of_hasFDerivAt
    (.of_order_zero (hs.mono fun h => h.fderiv_right (by decide)) h.tracksZ.d_pulse.val)
    (h.tracksZ.toPatchAt.pulse_size.trans (by price [grain_low p])) ?_
  exact hs.mono fun h =>
    (((h.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)).mono
      fun _ hf => (hf.differentiableAt (by decide)).hasFDerivAt)

lemma shift_fee : Striplet coin (blur*p.ε) p.shift := by
  have hp : Striplet coin p.ε (track p (pulse ∘ κ)) :=
    h.high_fee (h.center_fee.comp_left h.pulse_jet (.const _))
  exact (hp.pull_gap h.actual_fee h.panel_line h.foil_move).mono (by aprice [])

lemma drift_fee : Striplet coin (blur*p.ε) p.drift := by
  have hh : Striplet coin 1 (track p (arena.fill ∘ stand.map)) :=
    h.high_fee (h.sampleX.map_one.comp_left h.align.fill_fee 1)
  refine ((((h.compose_twins fun _ hx => hx.fill_fee).mono (toll_to_blur p)).pull_fee
    h.actual_fee).add
      ((hh.pull_gap h.actual_fee h.aligned_fee h.foil_twins).mono (by aprice []))).at_all
        fun t => ?_
  rw [Pi.add_apply, Pi.sub_apply, sub_pull, sub_add_sub_cancel]
  rfl

lemma static_fee : Striplet coin (blur*p.ε) p.static := by
  have hg : Striplet coin grain (track p (ground - Yard.polar Yard.g)) :=
    h.high_fee ((StandsAPI.diff h.sampleX.tube).fitCash grain_cash 1)
  exact (hg.pull_fee h.panel_line).mono (toll_to_blur p)

lemma effect : Striplet coin (blur*p.ε) (p.cylinder - p.template) :=
  ((h.shift_fee.add h.drift_fee).add h.static_fee).congr h.template_identity

lemma cylinder_deriv :
    Ev (HasDerivAt p.cylinder (pull p.rawSpeed (ESU.expJac p.X * panel p.θ)) 0) :=
  (h.book.and h.smooth_pump).mono fun z => track_linear p (pull_linear _)
    ((speed_deriv z.1 p.X).sub (speed_deriv z.2 p.X))

lemma template_deriv :
    Ev (HasDerivAt p.template
      (pull (fderiv ℝ pulse p.Z (fderiv ℝ κ p.X up)) (panel p.θ)) 0) := by
  filter_upwards [h.tracksZ.toPatchAt.pulse_cd, h.smooth_map] with i hp hk
  have hd : HasFDerivAt pulse (fderiv ℝ pulse p.Z) ((κ ∘ rise p.X) 0) := by
    rw [Function.comp_apply, rise_zero]
    exact (hp.differentiableAt (by decide)).hasFDerivAt
  exact track_linear p (pull_linear _) (hd.comp_hasDerivAt _ (derivative_high
    (hk.contDiffAt.differentiableAt (by decide))))

lemma vertical : Shade coin blur (fderiv ℝ κ p.X up - up) :=
  ((Shade.apply (JetAt.fderiv (k := 0) h.move).val
    (.const up)).mono (by price [])).congr
      (h.smooth_map.mono fun hk => by
        rw [fderiv_sub (hk.contDiffAt.differentiableAt (by decide)) differentiableAt_id,
          fderiv_id]
        rfl)

lemma screen_transfer :
    Shade coin (blur*p.ε)
      (pull p.rawSpeed (ESU.expJac p.X * panel p.θ) - pull (raw p.Z) (panel p.θ)) := by
  refine (h.effect.der.congr ((h.cylinder_deriv.and h.template_deriv).mono
    fun z => (z.1.sub z.2).deriv.symm)).link ?_
  exact (((Shade.call h.tracksZ.d_pulse.val h.vertical).mono (by aprice [])).pull_fee
    h.θ_shade.panel_fee).eq (by intro; rw [map_sub, sub_pull, raw_eq])

lemma screen_crop : Shade coin (blur*p.ε) (p.polarSpeed - p.real) :=
  (h.θ_shade.crop_fee h.screen_transfer).eq (by
    intro
    rw [crop_sub, pull_mul, crop_screen, crop_screen]
    rfl)

lemma polar_fee : Shade coin p.ε p.polarSpeed :=
  h.real_fee.after (h.screen_crop.mono (by price []))

/-! ## Squared readings -/

lemma real_sq :
    Shade coin (blur * p.ε^2) (scrSq p.polarSpeed - scrSq p.real) :=
  (h.polar_fee.sq_gap h.real_fee h.screen_crop).mono (by aprice [])

lemma ref_sq :
    Shade coin (grainTime * p.ε^2) (scrSq p.real - scrSq p.ref) :=
  (h.real_fee.sq_gap h.ref_fee h.ref_swap).mono (by aprice [])

lemma calibration_sq :
    Real.sinc p.χ ^ 4 * scrSq p.reading - scrSq p.ref ≲[coin] grainTime * p.ε^2 := by
  have hg : Shade coin (grainTime * p.ε^2)
      (Real.sinc p.χ ^ 4 * scrSq p.reading - scrSq p.ref) := by
    have hq : Shade coin (grainTime * p.ε^2) (scrSq p.reading - scrSq p.cropSpeed) :=
      h.reading_sq.cash (by price [rates p, MSmall, r2Pay])
    have hm : Shade coin (grainTime * p.ε^2)
        (Real.sinc p.χ ^ 4 * scrSq p.reading - scrSq p.polarSpeed) := by
      unfold Shade
      have he : Ev (Real.sinc p.χ ^ 4 * scrSq p.reading - scrSq p.polarSpeed =
          Real.sinc p.χ ^ 4 * (scrSq p.reading - scrSq p.cropSpeed)) :=
        h.polar_sq.mono fun h => by rw [h, mul_sub]
      aprice [he, hq.val, show Ev (|Real.sinc p.χ| ≤ 1) from .of_forall (Real.abs_sinc_le_one _)]
    exact hm.link ((h.real_sq.mono (by price [])).link h.ref_sq)
  aprice [hg.val]

end Negative
end

end

open MeasureTheory

/-! ## Integration principle -/

/-- Error profile with integral at most one on short intervals. -/
def scaleBar (w x : ℝ) := (1 + w⁻¹ / (1 + (x/w)^2)) / 8

lemma scaleBar_cont (w : ℝ) : Continuous (scaleBar w) := by
  unfold scaleBar
  fun_prop (disch := intros; positivity)

def scaleEnd (w x : ℝ) := (x + Real.arctan (x / w)) / 8

lemma scaleBar_deriv (w x : ℝ) : HasDerivAt (scaleEnd w) (scaleBar w x) x := by
  have h : HasDerivAt (fun x => Real.arctan (x/w)) (w⁻¹ / (1 + (x/w)^2)) x := by
    rw [div_eq_mul_inv w⁻¹, mul_comm]
    simpa [one_div] using ((hasDerivAt_id' x).div_const w).arctan
  exact ((hasDerivAt_id' x).add h).div_const 8

lemma scaleBar_integral (w : ℝ) {a b : ℝ} (hl : a ≤ b) (hw : b - a ≤ 1) :
    ∫ u in Icc a b, scaleBar w u ≤ 1 := by
  rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => scaleBar_deriv w x)
      ((scaleBar_cont w).intervalIntegrable _ _)]
  unfold scaleEnd
  linarith only [Real.arctan_lt_pi_div_two (b/w),
    Real.neg_pi_div_two_lt_arctan (a/w), hw, Real.pi_le_four]

/-- Integrating the error without charging high peak values throughout. -/
lemma compare_integrals {a b w k d : ℝ} (hl : a ≤ b) (hw : b - a ≤ 1) (hd : 0 ≤ d)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b))
    (h : ∀ u ∈ Icc a b, |f u - k * g u| ≤ d * (scaleBar w u + g u)) :
    |(∫ u in Icc a b, f u) - k * (∫ u in Icc a b, g u)| ≤ d * (1 + ∫ u in Icc a b, g u) := by
  have hs : IntegrableOn (scaleBar w) (Icc a b) :=
    (scaleBar_cont w).continuousOn.integrableOn_Icc
  rw [←integral_const_mul, ←integral_sub hf (hg.const_mul k)]
  refine (norm_integral_le_of_norm_le (f := fun u => f u - k * g u)
    ((hs.add hg).const_mul d)
    ((ae_restrict_mem measurableSet_Icc).mono h)).trans ?_
  rw [integral_const_mul, integral_add' hs hg]
  gcongr
  exact scaleBar_integral w hl hw

lemma film_identity (s χ i r w q d : ℝ) (hr : 0 < r) (hs : 0 < s) :
    (2*d)⁻¹ * ((s*χ)^2 * i^2 / w * q) =
      ((χ/r)^2 * i^2 * s⁻¹^2 * w⁻¹/2) * (r^2 * (s^4*q) / d) := by
  field_simp

/-! ## Continuity toolkit -/

lemma triple_cont {E F G H : Type}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    (L : E → F → G → H) {u : ℝ} {a : ℝ → E} {b : ℝ → F} {c : ℝ → G}
    (ha : ContinuousAt a u) (hb : ContinuousAt b u) (hc : ContinuousAt c u)
    (h : ContinuousAt (fun x : E × F × G => L x.1 x.2.1 x.2.2) (a u, b u, c u)) :
    ContinuousAt (fun t => L (a t) (b t) (c t)) u :=
  h.tendsto.comp (ha.prodMk (hb.prodMk hc)).tendsto

lemma sq_cont : Continuous scrSq := by
  unfold scrSq
  fun_prop

lemma scr_lin (θ : V 3) : IsLinearMap ℝ (scrTF θ) := by
  constructor
  · intro a b
    rw [←sub_eq_iff_eq_add, ←screen_sub, add_sub_cancel_right]
  · intro c a
    rw [←crop_screen, smul_pull, crop_smul, crop_screen]

lemma scr_cont (θ : V 3) : Continuous (scrTF θ) :=
  ((scr_lin θ).mk' _).continuous_of_finiteDimensional

lemma solder_cont : Continuous Phase.solder := by
  have h : IsLinearMap ℝ (fun u : Phase => legPart u.a) :=
    ⟨fun _ _ => leg_linear.map_add .., fun _ _ => leg_linear.map_smul ..⟩
  rw [show Phase.solder = _ from funext solder_eq]
  exact continuous_const.add ((h.mk' _).continuous_of_finiteDimensional)

lemma Y_cont (t : ℝ) (θ : V 3) :
    Continuous (fun u : ℝ => tx t ((t-u) • θ)) := by
  have he : (fun u : ℝ => tx t ((t-u) • θ)) = fun u => joinT (t, (t-u) • θ) := by
    funext u
    change _ = vecT t _
    funext i
    cases i using Fin.cases <;> simp [vecT_succ]
  rw [he]
  exact joinT.continuous.comp (continuous_const.prodMk
    ((continuous_const.sub continuous_id).smul continuous_const))

lemma pt_cont (t : ℝ) (θ : V 3) : Continuous (fun χ => (Photo.mk t θ χ).pt) :=
  (ESU.cd_exp (k := ∞)).continuous.comp (joinT.continuous.comp
    (continuous_const.prodMk (continuous_id.smul continuous_const)))

/-! ## Iris -/

section
variable [Request] [Design] [Moment]

lemma iris_cont : Continuous iris := by
  unfold iris
  fun_prop

lemma iris_mem (χ : ℝ) : iris χ ∈ Icc 0 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
   (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
    (Real.smoothTransition.le_one _)⟩

lemma iris_full {χ : ℝ} (hl : 0.9*r0 ≤ χ) (hu : χ ≤ 1.1*r0) : iris χ = 1 := by
  have hlo := (le_div_iff₀ r0_pos).mpr hl
  have nhi := (div_le_iff₀ r0_pos).mpr hu
  rw [iris, Real.smoothTransition.one_of_one_le (by linarith only [hlo]),
    Real.smoothTransition.one_of_one_le (by linarith only [nhi]), mul_one]

lemma iris_out {χ : ℝ} (h : χ ∉ Icc (0.8*r0) (1.2*r0)) : iris χ = 0 := by
  by_cases hl : 0.8*r0 ≤ χ
  · have hu : 1.2 < χ/r0 := (lt_div_iff₀ r0_pos).mpr (lt_of_not_ge fun hu => h ⟨hl, hu⟩)
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by linarith only [hu]))
  · have h' := (div_lt_iff₀ r0_pos).mpr (lt_of_not_ge hl)
    exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by linarith only [h'])) _

end

/-! ## Integrands

We use the shifted optical parameter on both sides;
the seed energy sees the slipped sheet and the launch measurement
uses the clean cone.
-/

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]
variable [Voyage] [Shot]
section
variable [UIdx]

def lo (t : ℝ) (θ : V 3) := lip t θ - 1.2*r0
def hi (t : ℝ) (θ : V 3) := lip t θ - 0.8*r0

def pose (t : ℝ) (θ : V 3) (u : ℝ) : Photo :=
  ⟨t, θ, lip t θ - u⟩

namespace Photo

def leanRadius (p : Photo) := p.t - p.U

def weight (p : Photo) := Screen.weight p.pt.2 p.solder p.θ

def signal (p : Photo) :=
  p.leanRadius ^ 2 * scrSq p.ref / m

def target (p : Photo) :=
  burst.indicator (fun _ => p.signal) p.U

def film (p : Photo) :=
  (2*m)⁻¹ * (Real.sin p.χ ^ 2 * iris p.χ ^ 2 / p.weight * scrSq p.reading)

/-- Geometry-dependent factor in the comparison. -/
def transfer (p : Photo) :=
  (p.χ / p.leanRadius)^2 * iris p.χ ^ 2 * (Real.sinc p.χ)⁻¹ ^ 2 * p.weight⁻¹ / 2

end Photo

end

-- Fixed assumptions for these internal lemmas.

set_option linter.unusedSectionVars false
variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]

/-! ## Density factors -/

namespace Negative
variable {p : Hy Photo}
variable (h : Negative p)
include h

lemma radius_fee : p.χ ≐[.base] r0 := by
  price [h.radius.left, h.radius.right]

lemma z_close : Shade .base r0 (ESU.z p.pt - 1) := by
  have he : Ev (|ESU.z p.pt - 1| ≤ |p.χ|) := h.z_cos.mono fun e => by
    simpa [e] using Real.abs_cos_sub_cos_le p.χ 0
  unfold Shade
  price [he, h.radius_fee]

lemma weight_close :
    Ev (Screen.regular p.solder p.θ ∧ 0 < p.weight) ∧
      p.weight⁻¹ - bias/2 ≲[.base] r0 := by
  obtain ⟨v, hv⟩ := h.θ_near
  obtain ⟨hr, hd⟩ := weight_fee (h.solder_close.mono (by price [])) baseTiny hv h.z_close
  have hd' : ‖p.weight⁻¹ - bias/2‖ ≲[.base] r0 := hd.val
  exact ⟨hr, by aprice [hd']⟩

lemma sinc_low :
    Ev (0 < Real.sinc p.χ) ∧ (Real.sinc p.χ)⁻¹ - 1 ≲[.base] r0 := by
  have hx : Shade .base r0 (p.χ - 0) := by
    unfold Shade
    aprice [h.radius_fee]
  have hn := hx.near baseTiny
  refine ⟨(hn.map_nhds (S3.contDiff_sinc (k := ∞)).continuous.continuousAt).ev_pos (by simp),
    ?_⟩
  have he := (hx.lip (S3.contDiff_sinc.contDiffAt.inv (by simp)) hn (.const 0)).val
  simp only [Pi.inv_apply, Real.sinc_zero, inv_one] at he
  aprice [he]

lemma radius_gap :
    p.leanRadius - p.χ ≲[.base] r0 ^ 2 := by
  have he : Ev (p.leanRadius - p.χ = p.t - lip p.t p.θ) :=
    .of_forall (by intro; unfold Photo.leanRadius Photo.U; ring)
  price [he, h.toDirection.shift, r0Pay, coinStrap, MSmall]

lemma lean_fee : p.leanRadius ≐[.base] r0 := by
  price [h.radius_gap, h.radius_fee, baseTiny]

lemma ratio_fee : p.χ/p.leanRadius - 1 ≲[.base] r0 := by
  have he : Ev (p.χ/p.leanRadius - 1 = -(p.leanRadius - p.χ)/p.leanRadius) :=
    h.launch_radius.mono fun hp => by
      unfold Photo.leanRadius
      rw [neg_sub, sub_div, div_self hp.ne']
  price [he, h.lean_fee, h.radius_gap]

lemma transfer_fee : p.transfer ≲[.base] 1 := by
  unfold Photo.transfer
  have hi : Ev (0 ≤ iris p.χ ∧ iris p.χ ≤ 1) := .of_forall (iris_mem _)
  price [h.ratio_fee, h.sinc_low.2, h.weight_close.2, hi,
    show bias ≲[.base] 1 from .const _]

lemma transfer_close (hb : Ev (p.U ∈ burst)) :
    p.transfer - bias/4 ≲[.base] r0 := by
  have hi : Ev (iris p.χ = 1) := by
    filter_upwards [hb, h.toDirection.radius_close] with i hb ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    unfold Photo.U at hb
    apply iris_full <;> linarith only [hb.1, hb.2, hl, hu, r0_pos]
  let a : Hy ℝ := p.χ/p.leanRadius
  let b : Hy ℝ := (Real.sinc p.χ)⁻¹
  let c : Hy ℝ := p.weight⁻¹
  have he : Ev (p.transfer - bias/4 =
      ((a-1)*(a+1)*b^2*c + (b-1)*(b+1)*c + (c-bias/2))/2) :=
    hi.mono fun hi => by
      rw [Photo.transfer, hi, one_pow, mul_one]
      change a^2*b^2*c/2 - _ = _
      ring
  have ha : a - 1 ≲[.base] r0 := h.ratio_fee
  have hb : b - 1 ≲[.base] r0 := h.sinc_low.2
  have hc : c - bias/2 ≲[.base] r0 := h.weight_close.2
  price [he, ha, hb, hc, show bias ≲[.base] 1 from .const _]

/-! ## Integrand error -/

lemma film_compare : Ev (p.film - p.transfer * p.signal =
    p.transfer * (p.leanRadius ^ 2 *
      (Real.sinc p.χ ^ 4 * scrSq p.reading - scrSq p.ref) / m)) := by
  filter_upwards [h.launch_radius, h.χ_pos, h.sinc_low.1] with i hr hx hs
  have he : Real.sin p.χ = Real.sinc p.χ * p.χ := by
    rw [Real.sinc_of_ne_zero hx.ne', div_mul_cancel₀ _ hx.ne']
  rw [Photo.signal, mul_sub, sub_div, mul_sub, Photo.film, he, Photo.transfer]
  rw [film_identity _ _ _ p.leanRadius _ _ _ hr hs]

lemma film_error :
    p.film - p.transfer * p.signal ≲[coin] grainTime * p.ε^2 / m := by
  price [h.film_compare, h.transfer_fee, h.lean_fee, h.calibration_sq]

lemma far_error (hb : Ev (p.U ∉ burst)) :
    p.signal ≲[coin] grainTime * p.ε^2 / m := by
  unfold Photo.signal
  price [(h.ref_far hb).sq_fee.val, h.lean_fee, grain_low p, r2Pay, strapRope]

lemma signal_error :
    p.signal - p.target ≲[coin] grainTime * p.ε^2 / m := by
  by_cases hb : Ev (p.U ∈ burst)
  · have he : Ev (p.signal - p.target = 0) :=
      hb.mono fun hb => by rw [Photo.target, indicator_of_mem hb, sub_self]
    aprice [he]
  · have he : Ev (p.target = 0) :=
      (ev_not.mpr hb).mono fun hb => indicator_of_notMem hb _
    aprice [he, h.far_error (ev_not.mpr hb)]

lemma target_error :
    (p.transfer - bias/4) * p.target ≲[.base] r0 * p.target := by
  by_cases hb : Ev (p.U ∈ burst)
  · aprice [h.transfer_close hb]
  · have he : Ev (p.target = 0) :=
      (ev_not.mpr hb).mono fun hb => indicator_of_notMem hb _
    aprice [he]

lemma center_error :
    p.film - p.transfer * p.target ≲[coin] grainTime * p.ε^2 / m := by
  have he : Ev (p.film - p.transfer * p.target =
      p.film - p.transfer * p.signal + p.transfer * (p.signal - p.target)) :=
    .of_forall (by intro; rw [mul_sub, sub_add_sub_cancel])
  aprice [he, h.transfer_fee, h.film_error, h.signal_error]

lemma bar_profile : p.ε^2/m ≲[.base] scaleBar m p.U := by
  unfold scaleBar
  price [rates p]

lemma center_tight :
    p.film - p.transfer * p.target ≲[.base] r0 * scaleBar m p.U := by
  price [h.bar_profile, h.center_error, r0Pay, r2Fine]

/-- Actual integrand estimate on the film. -/
lemma estimate : Ev (|p.film - bias/4 * p.target| ≤
    √r0 * (scaleBar m p.U + p.target)) := by
  have hp : Ev (0 < scaleBar m p.U ∧ 0 ≤ p.target) := .of_forall (by
    intro
    constructor
    · have hm := m_pos
      unfold scaleBar
      positivity
    · exact indicator_nonneg
        (fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (scrSq_nonneg _)) m_pos.le) _)
  have he : Ev (p.film - bias/4 * p.target =
      p.film - p.transfer * p.target + (p.transfer - bias/4) * p.target) :=
    .of_forall (by intro; rw [sub_mul, sub_add_sub_cancel])
  price [he, hp, h.center_tight, h.target_error]

end Negative

/-! ## Continuity on the two windows -/

section
variable [UIdx] {t : ℝ} {θ : V 3}

lemma pose_U (u : ℝ) : (pose t θ u).U = u :=
  sub_sub_cancel ..

lemma pose_Y (u : ℝ) :
    (pose t θ u).Y = tx t ((t-u) • θ) := by
  rw [Photo.Y, pose_U]
  rfl

lemma pose_signal (u : ℝ) :
    (pose t θ u).signal =
      (t-u)^2 * scrSq (scrTF θ (raw (tx t ((t-u) • θ)))) / m := by
  rw [Photo.signal, Photo.leanRadius, pose_U, Photo.ref, pose_Y]
  rfl

lemma pose_target :
    Photo.target ∘ pose t θ = burst.indicator (Photo.signal ∘ pose t θ) := by
  funext u
  rw [Function.comp_apply, Photo.target, pose_U]
  by_cases hu : u ∈ burst
  · rw [indicator_of_mem hu, indicator_of_mem hu]
    rfl
  · rw [indicator_of_notMem hu, indicator_of_notMem hu]

lemma raw_cont {x : V 4} (h : ContDiffAt ℝ ∞ pulse x) : ContinuousAt raw x := by
  rw [show raw = _ from funext raw_eq]
  exact (h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const

lemma signal_cont {u : ℝ} (h : ContDiffAt ℝ ∞ pulse (pose t θ u).Y) :
    ContinuousAt (Photo.signal ∘ pose t θ) u := by
  rw [show Photo.signal ∘ pose t θ = _ from funext pose_signal]
  rw [pose_Y] at h
  have ha : ContinuousAt (fun u => scrTF θ (raw (tx t ((t-u) • θ)))) u :=
    (scr_cont θ).continuousAt.tendsto.comp ((raw_cont h).tendsto.comp
      (Y_cont t θ).continuousAt.tendsto)
  exact (((continuousAt_const.sub continuousAt_id).pow 2).mul
    (sq_cont.continuousAt.comp ha)).div_const _

lemma continuous_reading (e : ℝ → Mat 4 4) (v : ℝ → State) {u : ℝ}
    (he : ContinuousAt e u) (hv : ContinuousAt v u) (hr : Screen.regular (e u) θ) :
    ContinuousAt (fun x => Screen.read (e x) θ (v x)) u :=
  triple_cont Screen.read he continuousAt_const hv (Screen.API.read_smooth hr _).continuousAt

lemma continuous_weight (z : ℝ → ℝ) (e : ℝ → Mat 4 4) {u : ℝ}
    (hz : ContinuousAt z u) (he : ContinuousAt e u) (hr : Screen.regular (e u) θ) :
    ContinuousAt (fun x => Screen.weightAt (z x) (e x) θ) u :=
  triple_cont Screen.weightAt hz he continuousAt_const
    (Screen.API.weightAt_smooth hr _).continuousAt

lemma film_cont {u : ℝ}
    (hs : Cm ESU ∞ (seed control)) (hb : Cm ESU ∞ pump)
    (hr : Screen.regular (pose t θ u).solder θ) (hw : 0 < (pose t θ u).weight) :
    ContinuousAt (Photo.film ∘ pose t θ) u := by
  let p := pose t θ
  have hx : ContinuousAt (fun u => (p u).χ) u := continuousAt_const.sub continuousAt_id
  have hc : ContinuousAt (Photo.pt ∘ p) u :=
    (pt_cont t θ).continuousAt.comp hx
  have hz := (ESU.cm_z (k := ∞)).continuous.continuousAt.comp hc
  have he : ContinuousAt (Photo.solder ∘ p) u :=
    solder_cont.continuousAt.comp (hb.continuous.continuousAt.comp hc)
  have hd : ContinuousAt (Photo.weight ∘ p) u :=
    continuous_weight _ _ hz he hr
  have hv : ContinuousAt (paper (seed control) ∘ (Photo.pt ∘ p)) u :=
    (graph_cm (hs.sub hb)).continuous.continuousAt.comp hc
  have hk : ContinuousAt (Photo.reading ∘ p) u :=
    continuous_reading _ _ he hv hr
  exact continuousAt_const.mul (((((Real.continuous_sin.continuousAt.comp hx).pow 2).mul
    ((iris_cont.continuousAt.comp hx).pow 2)).div hd hw.ne').mul
      (sq_cont.continuousAt.comp hk))

end

/-! ## Identifying the integrals -/

section
variable [UIdx] (t : ℝ) (θ : V 3)

lemma endpoints : lo t θ ≤ hi t θ :=
  sub_le_sub_left (by linarith only [r0_pos]) _

lemma burst_fits (h : |lip t θ - r0| ≤ r0 / 100) :
    burst ⊆ Icc (lo t θ) (hi t θ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  unfold lo hi
  exact Icc_subset_Icc (by linarith only [hu, r0_pos]) (by linarith only [hl, r0_pos])

lemma target_integral (h : burst ⊆ Icc (lo t θ) (hi t θ)) :
    ∫ u in Icc (lo t θ) (hi t θ), (pose t θ u).target =
      launchDensity (launch control) arena.fill t θ := by
  change ∫ u in _, (Photo.target ∘ pose t θ) u = _
  have hs : MeasurableSet burst := measurableSet_Icc
  rw [pose_target, setIntegral_indicator hs, inter_eq_self_of_subset_right h,
    launchDensity, intervalIntegral.integral_of_le (by linarith only [r0_pos]),
    ←integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (.of_forall pose_signal)

/-- The integrand except the leading `(2*m)⁻¹`, with cylinder image abstracted. -/
def cellAt (θ : V 3) (χ : ℝ) (q : ESU) :=
  Real.sin χ ^ 2 * iris χ ^ 2 / Screen.weight q.2 (pump q).solder θ *
    scrSq (Screen.read (pump q).solder θ (paper (seed control) q))

lemma film_at (χ : ℝ) :
    (Photo.mk t θ χ).film = (2*m)⁻¹ * cellAt θ χ (Strip.polar t θ χ) := by
  rw [spoke_polar]
  rfl

lemma film_integral :
    ∫ u in Icc (lo t θ) (hi t θ), (pose t θ u).film = rho t θ := by
  let F (χ : ℝ) := (Photo.mk t θ χ).film
  change ∫ u in _, F (lip t θ - u) = _
  have ho : (0.8:ℝ)*r0 ≤ 1.2*r0 := by linarith only [r0_pos]
  have h0 (χ) (hx : χ ∉ roll) : F χ = 0 := by
    rw [show F χ = _ from film_at t θ χ, cellAt, iris_out hx]
    simp
  rw [integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (endpoints ..),
    intervalIntegral.integral_comp_sub_left F, hi, lo, sub_sub_cancel, sub_sub_cancel,
    intervalIntegral.integral_of_le ho, ←integral_Icc_eq_integral_Ioc]
  change ∫ χ in roll, F χ = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0, rho, ←integral_const_mul]
  exact integral_congr_ae (.of_forall (film_at t θ))

end

/-! ## Conclusion -/

namespace Direction
variable {t : Hy ℝ} {θ : Hy (V 3)} (h : Direction t θ)
include h

lemma scan {u : Hy ℝ} (hu : Ev (u ∈ Icc (lo t θ) (hi t θ))) :
    Negative (pose t θ u) :=
  ⟨h, hu.mono fun hx => by
    change lip t θ - u ∈ Icc (0.8*r0) (1.2*r0)
    unfold lo hi at hx
    constructor <;> linarith only [hx.1, hx.2]⟩

lemma film_integrable :
    Ev (IntegrableOn (Photo.film ∘ pose t θ) (Icc (lo t θ) (hi t θ))) := by
  suffices Ev (ContinuousOn (Photo.film ∘ pose t θ) (Icc (lo t θ) (hi t θ))) from
    this.mono fun z => z.integrableOn_Icc
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  have hn := h.scan hu
  filter_upwards [hn.book, hn.smooth_pump, hn.weight_close.1] with i h₁ h₂ hw
  exact (film_cont h₁ h₂ hw.1 hw.2).continuousWithinAt

lemma target_integrable :
    Ev (IntegrableOn (Photo.target ∘ pose t θ) (Icc (lo t θ) (hi t θ))) := by
  suffices Ev (ContinuousOn (Photo.signal ∘ pose t θ) (Icc (lo t θ) (hi t θ))) from
    this.mono fun z => by
      rw [pose_target]
      exact z.integrableOn_Icc.indicator measurableSet_Icc
  refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
  exact (h.scan hu).tracksY.toPatchAt.pulse_cd.mono fun hp =>
    (signal_cont hp).continuousWithinAt

lemma compare :
    Ev (∀ u ∈ Icc (lo t θ) (hi t θ),
      |(pose t θ u).film - bias/4 * (pose t θ u).target| ≤
        √r0 * (scaleBar m u + (pose t θ u).target)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hu =>
    (h.scan hu).estimate.mono fun hi => by rwa [pose_U] at hi

lemma close :
    Ev (|rho t θ - bias/4 * launchDensity (launch control) arena.fill t θ| ≤
      √r0 * (1 + launchDensity (launch control) arena.fill t θ)) := by
  filter_upwards [h.radius_close, h.film_integrable, h.target_integrable,
    h.compare, show Ev (r0 ≤ 1) by price []] with i hr hf hg hc h₀
  have hw : hi t θ - lo t θ ≤ 1 := by unfold lo hi; linarith only [h₀]
  rw [←target_integral _ _ (burst_fits _ _ hr), ←film_integral]
  exact compare_integrals (endpoints _ _) hw (Real.sqrt_nonneg _) hf hg hc

end Direction

end

section
variable [Request] [Design] [Scene] [Dial] [Fleet] [Stage]
  [Wave.Puffer] [Yard] [Decks] [Stands] [Motives]
variable [Arenas] [Seed]

variable [RM.Primitive]
  [Sparse] [StageOK] [Match] [Basic] [Ribbon] [PortAPI] [Fitup]
  [StandsAPI] [ArenaAPI] [DeckBase] [DeckPrice] [LightBase]
  [Theory] [Canvas.EmptyAPI] [Screen.API]

theorem makeCalibration : Calibration where
  close hc := ev_forall.mpr fun _ => ev_imp.mpr fun ht =>
    ev_forall.mpr fun _ => ev_imp.mpr fun hn =>
      Direction.close ⟨hc, ht, hn⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Action.Strip.Fitting.Instamatic.makeCalibration

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Strip.Fitting.Instamatic
