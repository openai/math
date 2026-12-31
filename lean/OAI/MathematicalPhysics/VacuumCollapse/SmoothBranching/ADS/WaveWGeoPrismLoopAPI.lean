module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismGaugeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Socket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Delay.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismPrelude

/-!
# Full-cycle displacement and the action in a prism

A local, two-term optical description suffices for computing displacement
everywhere in phase space — even near glancing and focusing. Use this
to model a full cycle by a vector field, the negative Hamilton field of a
homogeneous action; it has an exact formula in terms of oscillator data.

* Main contract: `WGeo.LoopTheory`. Below it, exact identities such as
  `Prism.action_eq` and `Prism.taut_velocity`.
* The loop in the image metric gives a telescoping formula on a few
  short individual cuts, recovering the radial generator itself.
  Moreover the *whole displacement*, hence velocity, is rigidly
  determined to sufficient precision by moved-vertex cuts.
* In the laboratory situation the prism need only fit in a local time
  window. We get the **actual yard** displacement law from this.

Compare ADS qecho, ysetup. The action is normalized as a second-order
coefficient in amplitude; displacement uses the square of the amplitude.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open WGeo WGeo.Ray Wave Wave.WStable Ultra
open Matrix Set Filter
open scoped Real ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable [SecMetric] [OptNorm]

namespace Wave.WStable.Prism

/-- Second coefficient including tilt. -/
def shifted (p : Prism) : Metric :=
  doubled p.k2 + (2*qOpt/π) • kinetic p.d0 p.ω

def action (p : Prism) : ℝ → Point → ℝ :=
  delay2 (doubled p.k1) p.shifted

def velocity (p : Prism) (t : ℝ) : Point → Space :=
  motion (p.action t)

/-- Wall meeting time, allowing vertex displacement. -/
def cut (p : Prism) (s : Sense) (t : ℝ) (q : S3) (n : S2) : ℝ :=
  arrival (doubled p.image) s t q (S3.polar (π/2) n)

/-- Wall gap, ray leaving the vertex at time t and ray reaching
the vertex at time t+π. -/
def gap (p : Prism) (t : ℝ) (n : S2) : ℝ :=
  p.cut .pos t 1 n - p.cut .neg (t + π) 1 n

variable [Request] [Design] [Moment]

/-- Loop conclusions, in particular bounding even at glancing. -/
structure Loop (p : Prism) : Prop where
  disk : EvenDisk p.image
  per : ∀ x ∈ tube, p.image (x + tx (2*π) 0) = p.image x
  small : ∀ x ∈ tube, jnorm 20 (p.image - bg) x ≤ M ^ (0.49 : ℝ)
  mild : Mild (doubled p.image) (M ^ (0.49 : ℝ))
  scalar : Control p.action (Icc 0.01 100) (M ^ (-0.004 : ℝ))
  speed : Control p.velocity (Icc 0.01 100) (M ^ (-0.004 : ℝ))
  step (t : ℝ) (x : Point) (hx : rad x.2 = 1) :
    ‖pack (flow (doubled p.image) .pos t (t+2*π) x) - pack x -
      p.a^2 • p.velocity t x‖ ≤ M ^ (1.4 : ℝ)
  telescope (t : ℝ) (n : S2) :
    ∃ (y z : S2) (u v : ℝ),
      dist y n ≤ M ^ (0.47 : ℝ) ∧ dist z (-n) ≤ M ^ (0.47 : ℝ) ∧
      |u - 1| ≤ M ^ (0.47 : ℝ) ∧ |v - 1| ≤ M ^ (0.47 : ℝ) ∧
      |u * p.gap t y + v * p.gap (t+π) z - p.a^2 * p.action t (1,n.1)| ≤ M ^ (1.36 : ℝ)

/-- Indistinguishable cut data, including from slightly displaced
vertex locations. -/
def Like (p p' : Prism) (t : ℝ) : Prop :=
  ∀ u ∈ ({t, t+π} : Set ℝ), ∀ v : V 3, rad v ≤ M ^ (0.04 : ℝ) → ∀ n : S2,
    |p.cut .pos u (S3.exp v) n - p'.cut .pos u (S3.exp v) n| ≤ M ^ (1.35 : ℝ) ∧
    |p.cut .neg (u+π) (S3.exp v) n - p'.cut .neg (u+π) (S3.exp v) n| ≤ M ^ (1.35 : ℝ)

end Wave.WStable.Prism

namespace WGeo

class LoopTheory : Prop where
  input {v : GravOsc} (hv : Grav.State v) :
    Delay.Input v (line1 v) (line2 v)
  loop [Request] [Design] [Scene] :
    Ev (∀ p : Prism, p.Ready → p.Loop)
  rigid [Request] [Design] [Scene] :
    Ev (∀ p p' : Prism, p.Ready → p'.Ready → ∀ t : ℝ, p.Like p' t →
      ∀ n : S2, ‖p.a^2 • p.velocity t (1,n.1) - p'.a^2 • p'.velocity t (1,n.1)‖ ≤
        M ^ (1.22 : ℝ))
  yard [Request] [Design] [Scene] [Sparse] [Puffer] [PufferOK]
      [Yard] [YardOK] [YardGate] [YardPrism] :
    Ev (∀ t : ℝ, |t| ≤ Yard.reach → |t+2*π| ≤ Yard.reach →
      ∀ p : Prism, p.Fits Puffer.g (-t) → ∀ x : Point, rad x.2 = 1 →
      ‖pack (turn (flow Yard.sky .pos t (t+2*π) (turn x))) - pack x +
        p.a^2 • p.velocity (-t) x‖ ≤ M ^ (1.23 : ℝ))

end WGeo

/-! ## Exact action -/

section

omit [SecMetric] [OptNorm] in
lemma WGeo.Ray.kinetic_coeff (d : ℝ) (v : V 3) : Coeff (kinetic d v) :=
  ⟨(kinetic_smooth d v).1.of_le (by decide), fun _ _ => rfl⟩

namespace Wave.WStable.Prism

/-- The two coefficients satisfy the delay hypotheses. -/
abbrev Models (p : Prism) : Prop :=
  Delay.Input p.wave p.k1 p.k2

variable (p : Prism)

lemma models [LoopTheory] (hp : Grav.State p.wave) : p.Models :=
  LoopTheory.input hp

variable [Delay.API] (hp : p.Models)
include hp

lemma shifted_coeff : Coeff p.shifted :=
  hp.snd.coeff.add ((kinetic_coeff ..).smul _)

lemma muted : Muted (doubled p.k1) :=
  fun t _ hx => hp.delay1 t hx

lemma action_shift [TaylorTheory] (t u : ℝ) {x : Point} (hx : x.2 ≠ 0) :
    p.action u (flow empty .pos t u x) = p.action t x :=
  delay2_shift hp.fst.coeff (p.shifted_coeff hp) (p.muted hp) _ _ hx

variable [FlowTheory] {x : Point}

lemma action_eq {Z : Delay.Tw} {t : ℝ} (hx : Delay.OnRay Z t x) :
    p.action t x =
      2 * qOpt * (Delay.expect Z p.wave p.wave).re -
      4 * qOpt * (p.d0 * rad x.2 + p.ω ⬝ᵥ spin x) := by
  rw [action, shifted, delay2_add _ hp.snd.coeff ((kinetic_coeff ..).smul _) _ hx.ne,
    delay1_smul, delay1_kinetic _ _ _ hx.ne, hp.delay2 hx]
  field_simp
  ring

lemma action_hom (hx : x.2 ≠ 0) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    p.action t (x.1,r • x.2) = r * p.action t x :=
  delay2_hom hp.fst.coeff _ _ hx hr

variable [TaylorTheory]

lemma action_period (hx : x.2 ≠ 0) : Function.Periodic (p.action · x) (2*π) := by
  intro t
  have e := p.action_shift hp t (t+2*π) hx
  rwa [flow_empty_period .pos _ _ hx, empty_good.flow_self _ _ hx] at e

lemma velocity_period (hx : x.2 ≠ 0) : Function.Periodic (p.velocity · x) (2*π) := by
  intro t
  apply motion_congr
  filter_upwards [valid_open.mem_nhds (pack_valid hx)] with y hy
  exact p.action_period hp hy.2 t

omit [FlowTheory] in
lemma cd_action_time (t : ℝ) {y : Space} (hy : y ∈ valid) :
    ContDiffAt ℝ 1 (p.action t ∘ unpack) y :=
  cd_delay2 hp.fst.coeff (p.shifted_coeff hp) _ hy

lemma cd_action {z : ℝ × Space} (hz : z.2 ∈ valid) :
    ContDiffAt ℝ 1 (fun z => p.action z.1 (unpack z.2)) z := by
  have hd : ContDiffAt ℝ 1 (fun z => liftFlow empty .pos z.1 0 z.2) z :=
    (empty_good.cd_joint .pos z.1 0 hz).comp (f := fun z => (z.1,0,z.2)) z
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
  apply ((p.cd_action_time hp 0
    (empty_good.liftFlow_valid .pos z.1 0 hz.2)).comp z hd).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd (valid_open.mem_nhds hz)] with z (hz : z.2 ∈ valid)
  rw [Function.comp_apply, Function.comp_apply, liftFlow_eq, unpack_pack,
    p.action_shift hp z.1 0 hz.2]

omit [FlowTheory] in
lemma diff_action (t : ℝ) (hx : x.2 ≠ 0) :
    DifferentiableAt ℝ (p.action t ∘ unpack) (pack x) :=
  (p.cd_action_time hp t (pack_valid hx)).differentiableAt one_ne_zero

lemma taut_velocity (t : ℝ) (hx : x.2 ≠ 0) :
    taut (pack x) (p.velocity t x) = -p.action t x :=
  motion_taut (p.diff_action hp t hx) (fun _ => p.action_hom hp hx t)

omit [FlowTheory] in
lemma dtaut_velocity (t : ℝ) (hx : x.2 ≠ 0) (v : Space) :
    dtaut (pack x) (p.velocity t x) v =
      fderiv ℝ (p.action t ∘ unpack) (pack x) v :=
  motion_dtaut (p.diff_action hp t hx) _

lemma velocity_shift (t u : ℝ) (hx : x.2 ≠ 0) :
    p.velocity u (flow empty .pos t u x) =
      fderiv ℝ (liftFlow empty .pos t u) (pack x) (p.velocity t x) :=
  empty_good.motion_flow _ _ _ hx
    (p.diff_action hp u (empty_good.flow_ne _ _ _ hx))
    (fun _ => p.action_shift hp t u)

end Wave.WStable.Prism

end

/-! ## Exact geometry -/

namespace WGeo

omit [SecMetric] [OptNorm]

lemma HalfDisk.of_normal {g : Rep} (h : Delay.Normal g) : HalfDisk g :=
  ⟨h.smooth, h.symm⟩

lemma EvenDisk.of_normal [DoubleTheory] {g : Rep} (h : Delay.Normal g) : EvenDisk g :=
  (HalfDisk.of_normal h).quiet h.quiet

lemma tilt_periodic (d : ℝ) (w : V 3) (t : ℝ) (x : V 4) :
    Collar.shift d w (x + tx t 0) = Collar.shift d w x := by
  have e : Collar.tail (x + tx t 0) = Collar.tail x := by
    change sp _ = sp x
    rw [sp_add, sp_tx, add_zero]
  simp only [Collar.shift, Collar.g, e]

end WGeo

namespace Wave.WStable.Prism

variable {p : Prism} {R : ℝ}

lemma Models.even_dress [DoubleTheory] (hp : p.Models) : EvenDisk p.dress :=
  ((even_tilt ..).add ((EvenDisk.of_normal hp.fst).smul p.a)).add
    ((EvenDisk.of_normal hp.snd).smul _)

lemma Models.dress_periodic (hp : p.Models) (x) (hx : x ∈ tube) :
    p.dress (x + tx (2*π) 0) = p.dress x := by
  simp only [dress, base, Pi.add_apply, Pi.smul_apply, tilt_periodic, hp.fst.per x hx,
    hp.snd.per x hx]

namespace Clear

variable (hp : p.Clear R)
include hp

section
omit [OptNorm]

lemma jac_periodic (x : V 4) : jacmat p.lens (x + tx (2*π) 0) = jacmat p.lens x := by
  have h : fderiv ℝ p.lens (x + tx (2*π) 0) = fderiv ℝ p.lens x := by
    rw [← fderiv_comp_add_right]
    simp only [hp.stepLens, fderiv_add_const]
  simp only [jacmat, pd, h]

lemma lens_side : SideMap p.lens where
  smooth := hp.smoothLens
  wall x hx := by rw [hp.ratio, hx, mul_zero]
  interior x hx := by rw [hp.ratio]; exact mul_pos (hp.posGain _) hx

lemma act_periodic {g : Rep} (hg : ∀ x ∈ tube, g (x + tx (2*π) 0) = g x) :
    ∀ x ∈ tube, p.act g (x + tx (2*π) 0) = p.act g x := by
  intro x hx
  simp only [act, hp.stepGain, hp.jac_periodic, hp.stepLens, hg _ (hp.lens_side.mem hx)]

lemma lens_collar {x : V 4} (hx : defZ x < R⁻¹) : p.lens =ᶠ[𝓝 x] id := by
  filter_upwards [(DiskChart.cd_z (k := ∞)).continuous.continuousAt.eventually
    (gt_mem_nhds hx)] with y hy
  exact (hp.collar y hy.le).1

lemma act_collar (g : Rep) {x : V 4} (hx : defZ x < R⁻¹) : p.act g x = g x := by
  have e := hp.lens_collar hx
  rw [act, e.eq_of_nhds, (hp.collar x hx.le).2, one_pow, inv_one, one_smul]
  simp only [jacmat, pd, e.fderiv_eq]
  change pull _ (jacmat id x) = _
  rw [jacmat_id, DiskChart.pull_one, id]

lemma even_lens (hR : 0 < R) : EvenMap p.lens :=
  hp.lens_side.even_of_collar fun _ hx =>
    hp.lens_collar (hx.trans_lt (inv_pos.mpr hR))

lemma even_gain (hR : 0 < R) : EvenFactor p.gain :=
  EvenFactor.of_gain (hp.even_lens hR) hp.smoothGain hp.posGain
    (fun x _ => by rw [hp.ratio, mul_comm])

lemma even_act [GaugeTheory] (hR : 0 < R) {g : Rep} (hg : EvenDisk g) :
    EvenDisk (p.act g) :=
  hg.pull (hp.even_lens hR) (hp.even_gain hR).sq.inv

end

lemma image_periodic (hm : p.Models) :
    ∀ x ∈ tube, p.image (x + tx (2*π) 0) = p.image x :=
  hp.act_periodic hm.dress_periodic

lemma even_image [DoubleTheory] [GaugeTheory] (hm : p.Models) (hR : 0 < R) :
    EvenDisk p.image :=
  hp.even_act hR hm.even_dress

end Clear

end Wave.WStable.Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
