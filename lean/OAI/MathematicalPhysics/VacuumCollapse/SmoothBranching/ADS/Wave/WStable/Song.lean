module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableLift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineEngineSuccess
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineMainAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampJoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.StampReads
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Gates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Macro.Incident
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOptic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStableTransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Throttle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Beat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Flare
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.DetectAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticTransfer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismWindowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.SeamSteps

/-!
# Staging the unstable-sector concert

This is where we put together much of ADS H-Stable and the window
analysis of X needed by the long reversal. In the pre-diagonal wave
construction:

* Choose sleeving and launch data at the cleared station.
* Compute the instantaneous observation predicted from a local prism.
  This gives a real functional of the entire medium-frequency amplitude
  (represented as a vector, `song`). We **do not** yet estimate its
  discrepancy with a ray test on real metric perturbations.
* Read this functional on the sector energy rows: thanks to how we
  rendered those rows and the optical symbol's arithmetics at zoom,
  this gives an exact lift of the measurements in the zoom field and
  a norm bound on the entire functional.
* Taking a score as in `TransferTheory` and rendering it thus allows
  the detection theorem. Now we have belt tests for the programs of
  predicted observations, robust even to additional errors.
* Carry the concert (this detectability **and** the matching of the
  modes to the predicted measurements), together with the spool,
  Jacobi lamp and all relevant data intact along the diagonal.
  Thus the later analysis in the optical yard gauge can access
  all the information it needs without further work at zoom score level.

After diagonalization the endpoint `Coda.finale` proves that
actual optical observations of the lamp satisfy the visibility
test in the reversal (`ReadOK`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix DiagGate

/-!
## Sleeving at the regular station
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open Screen Lab Echo

variable [Request] [Design] [Block] [Loom] [OptNorm] [SecNorm] [Tidy] [Portal]

omit [Loom] [SecNorm] [Tidy] [Portal] in
lemma amp_reads : Reads amp glow := by
  have h : Reads (mon lumen) M :=
    (Reads.mon _).congr (.of_forall (by intro; rw [stepR_eq]; rfl))
  exact (h.div ((Reads.ofNat 2).mul (Reads.real qOpt)) two_mul_opt_pos.ne').sqrt

theorem keelProof [HubTheory] [Box.MotionTheory] : KeelTheory where
  good h :=
    ⟨amp_reads, h.toLight.even, _, le_rfl, h.free h.base (by unfold Boat.cap; price [])⟩
  speed v := dial_amp v.speed
  metric v := v.regAt_amp _

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.keelProof

variable [Loft] [Vapor] [Through] [Turn] [Wish] [Cleared] [ClearedSuccess]
variable [KeelTheory] [Puffer] [Stamp] [StampJoin] [StampReads]

theorem tracks : Cleared.fabric.Runs := by
  have h := ClearedSuccess.profile.admit _ le_rfl (by rw [Room.hi]; price [])
  change Cleared.boat.fabric.Runs
  refine ⟨KeelTheory.good h.toPort, ?_, ?_, ?_⟩
  · rw [KeelTheory.speed, KeelTheory.metric]
    have e := StampReads.models
    rw [StampJoin.eq] at e
    exact fun _ hx => e (.inl hx.2)
  · rw [KeelTheory.speed]
    exact StampJoin.d0 ▸ StampReads.d0
  · rw [KeelTheory.speed]
    exact StampJoin.omega ▸ StampReads.omega

variable [SecMetric] [LaunchTheory] [PufferOK]

lemma plays : ∃ _ : Signal, SignalOK ∧ LaunchLift := by
  obtain ⟨_, ok, h⟩ := LaunchTheory.emit tracks
  exact ⟨_, ok, tracks, h⟩

@[instance_reducible] def token : Signal := plays.choose

theorem signalToken : letI := token; SignalOK := plays.choose_spec.1
theorem launchToken : letI := token; LaunchLift := plays.choose_spec.2

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.WStable.token SmoothBranching.ADS.Wave.WStable.signalToken SmoothBranching.ADS.Wave.WStable.launchToken

end

@[diag_gate]
theorem SignalOK.gate [SecMetric] [Request] [Design]
    [Blocks] [∀ [Track], Signal] [∀ [Track], Puffer] [∀ [Track], SignalOK] :
    DiagGate (fun [Diag] => @SignalOK _ _ _ _ Signal.diag Puffer.diag) :=
  (DiagGate.transfer SignalOK.echoes).mono fun h =>
    letI := Signal.diag
    letI := Puffer.diag
    ⟨h⟩

/-!
## Song: rendering the instantaneous reading
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open Years Tune Trine WGeo
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
variable [Request] [Design]

namespace Tune
variable [Moment]

/-- vector of a real functional -/
def chord (f : Tune → ℝ) : Tune :=
  WithLp.toLp 2 fun i => ⟨f (one i), f (Complex.I • one i)⟩

/-- Test on real-part amplitudes. -/
structure Probe (f : Tune → ℝ) : Prop where
  add (x y) : f (x+y) = f x + f y
  mul (r : ℝ) (x) : f (r • x) = r * f x
  rev (x) : f (Tune.rev x) = f x

variable {f : Tune → ℝ}

lemma Probe.one (h : Probe f) (i : Cal) (c : ℂ) :
    f (c • Tune.one i) = (conj ((chord f) i) * c).re := by
  have e : c.re • Tune.one i + c.im • Complex.I • Tune.one i = c • Tune.one i := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [← e, h.add, h.mul, h.mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add, mul_comm c.re, mul_comm c.im]
  rfl

lemma Probe.chord (h : Probe f) (x : Tune) :
    (⟪Tune.chord f, x⟫_ℂ).re = f x := by
  let g : Tune →ₗ[ℝ] ℝ := ⟨⟨f, h.add⟩, h.mul⟩
  rw [PiLp.inner_apply, Complex.re_sum]
  conv_rhs => change g x; rw [← sum_one x, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, mul_comm]
  exact (h.one i _).symm

lemma Probe.real (h : Probe f) : Tune.real (Tune.chord f) := by
  let x := Tune.chord f
  have z (y) : (⟪Tune.rev x, y⟫_ℂ).re = f y := by
    rw [← inner_rev_rev y, rev_rev, ← inner_conj_symm, Complex.conj_re, h.chord, h.rev]
  have d : ‖Tune.rev x - x‖ ^ 2 = 0 := by
    rw [← inn_sq, inner_sub_left, Complex.sub_re, z, h.chord, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp d))

/-- Swapping J through a half pairing. -/
lemma half_J (x y : Tune) : half x (-J y) = half (J x) y := by
  rw [half, half, J_inner, inner_neg_right]

end Tune

def nose (n : S2) : Delay.Tw :=
  Classical.epsilon (fun Z => Delay.OnRay Z 0 (1, (-n).1))

lemma nose_ray [Delay.RaysAPI] (n : S2) : Delay.OnRay (nose n) 0 (1, (-n).1) :=
  Classical.epsilon_spec (Delay.exists_onRay 0 (sph.incl_ne_zero (-n)))

lemma nose_cycle [Delay.RaysAPI] (n : S2) (j : ℕ) :
    Delay.OnRay (nose n) (-(2 * π * j)) (1, (-n).1) := by
  refine ⟨(nose_ray n).mom, ?_, (nose_ray n).ne⟩
  rw [(nose_ray n).sync, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show -Complex.I * ((-(2 * π * j) : ℝ) : ℂ) = j * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I]

section
open Pack Delay
variable [Zoom]

lemma chart_center (p : Fin 3 → K) : kChart 0 p = (1, p) := by
  have e : KSph.unstereo true 0 = (1 : KS3) := by
    refine Subtype.ext ?_
    rw [KSph.unstereo_val, smul_zero]
    norm_num [KSph.sign, KSph.factor]
    funext i; fin_cases i <;> rfl
  rw [kChart, e, neg_zero, ← koneQ, kmulQ_one, kone_mulQ, imQ_packQ]

lemma probe_label [KRaysAPI] {n : KS2} {r : Hy S2} (hn : Reads n r) :
    Macro.labelled (Staff.probe n) (1, (-r).1) := by
  obtain ⟨ne_z, erg_z, dir_z⟩ := Macro.mom_spec (-n)
  have v := kValid_loc 0 0 ne_z 0
  have a := kRay_loc 0 0 ne_z 0
  rw [smul_zero, chart_center, erg_z, one_smul, dir_z] at a
  simp only [twLoc, zero_smul] at v a
  refine ⟨v, ?_⟩
  rw [Staff.probe, twBroad, a]
  exact Reads.one.pair hn.ksph_neg.ksph_val

/-- At the central heading probe, instantaneous prediction passes
through zoom. -/
lemma nose_predict [RaysAPI] [KRaysAPI] [OpticTheory] [OpticTransferTheory]
    {n : KS2} {r : Hy S2} {a b : WallOsc} {x y : Hy GravOsc}
    (hn : Reads n r) (ha : SoftZ a) (hb : SoftZ b)
    (hx : RapLift a x) (hy : RapLift b y) :
    Reads (2 * optic a b (Staff.probe n)) (Delay.expect (nose r) x y) := by
  obtain ⟨c, hc⟩ := Macro.incident_of (probe_label hn) (.of_forall (nose_ray r))
  rw [← optic_twPhase ha hb c]
  exact hx.optic hy ha hb hc

end

section
variable [OptNorm] [Moment] [Tempo]

def ratio : ℝ := 4 * qOpt * glow / √sigma

def chime (p : Prism) (n : S2) (x : Tune) : ℝ :=
  ratio * (Delay.expect (nose n) p.wave (core x).1).re

def song (p : Prism) (n : S2) : Tune := Tune.chord (chime p n)

lemma chime_probe [OscAPI] [Delay.SymbolAPI] {p : Prism} (hp : Grav.State p.wave) (n) :
    Probe (chime p n) := by
  have r (x : Tune) : Rapid (core x).1 := (core_state x).1.rapid
  exact {
    add x y := by
      unfold chime
      rw [core_add, Prod.fst_add, Delay.expect_add_right _ hp.rapid (r x) (r y),
        Complex.add_re, mul_add]
    mul c x := by
      unfold chime
      rw [core_mul, Prod.smul_fst, Delay.expect_smul_right _ hp.rapid (r x),
        Complex.conj_ofReal, Complex.re_ofReal_mul, mul_left_comm]
    rev x := by rw [chime, core, re_eq, rev_rev, add_comm, ← re_eq]; rfl
  }

variable [SecMetric]

/-- Data matching a ray-observable Jacobi family to the predicted
instantaneous reading. The real synthesis is in future coordinates. -/
structure Timbral (p : Prism) (g : Rep) (lamp : Loupe) (s : ℝ)
    (B : Tune →ₗ[ℝ] Rep) : Prop where
  fits : p.Fits g (-s)
  caught {x : Tune} (hx : ‖x‖ ≤ 1) : p.Caught (core x).1 (B x) (-s)
  cast (i : Cal) (c : ℂ) : castHue c (lamp.J s i) = aurora (B (c • one i))
  rev (x) : B (Tune.rev x) = B x
  cost (n) : 4 * ‖song p n‖ ≤ cost

variable [Years.Dial]

def refrain (z : Spool) (p : ℝ → Prism) (s : ℝ) (n : S2) : Years.Dial.V :=
  z.L s (-J (song (p s) n))

def Concert (z : Spool) (g : Rep) (lamp : Loupe) (pal : Palette) (v : Current) : Prop :=
  ∃ p : ℝ → Prism,
    (∀ s, Active s → ∃ B, Timbral (p s) g lamp s B) ∧
    Detects v.Step z.A (refrain z p) pal

end

variable [Block] [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI]
variable [SchAPI] [Collar.Theory] [Collar.ShiftAPI] [TT.Theory] [Loom] [Puffer]
variable [PufferOK] [KGeom] [ArcTheory] [Pack.BridgeTheory] [Pack.KIPTheory]
variable [ZoomCalc.TransferTheory] [Pack.OpticTheory] [Pack.OpticTransferTheory]
variable [Delay.KRaysAPI] [Delay.RaysAPI] [Delay.SymbolAPI] [Pace]
variable {f : Fabric} {l : File} {σ : K}

def instant [UIdx] (l : ℝ → Postcard) (s : ℝ) : Prism := (l (-s)).prism

def chorus [UIdx] (l : ℝ → Postcard) (s : ℝ) : Tune →ₗ[ℝ] Rep where
  toFun := (l (-s)).beam (-s)
  map_add' _ _ := Postcard.beam_add ..
  map_smul' _ _ := Postcard.beam_mul ..

structure Tuned (f : Fabric) (l : File) (σ : K) : Prop where
  route : Route f l
  hilbert : (f.staff σ).Hilbert
  speed : Reads σ sigma
  pos : 0 < σ

namespace Tuned
variable (h : Tuned f l σ)
include h

variable {t : K} {s : Hy ℝ} {w : KS2} {n : Hy S2}

lemma rapid (ht : Reads t s) : Ev (Grav.State (instant l s).wave) :=
  (h.route.view ht.neg).ready.mono fun e => e.state

theorem ping (ht : Reads t s) (hn : Reads w n) {x} {v : BTune} (hx : Sings x v) :
    Reads ((f.staff σ).ping t w x) (half (song (instant l s) n) v) := by
  have hx' : Pack.RapLift x (core v).1 :=
    hx.lift.congr (hx.real.mono fun e => by rw [core_eq e])
  have ha : SoftZ ((f.staff σ).wave t) := ⟨_, h.route.toGood.band _⟩
  have b := (nose_predict hn ha hx.soft (h.route.view ht.neg).wave hx').re
  rw [two_mul, KC.add_re, ← two_mul] at b
  have d : Reads (4 * K.real qOpt * (f.staff σ).α / K.sqrt (f.staff σ).σ) ratio :=
    (((Reads.ofNat 4).mul (Reads.real _)).mul h.route.glow).div h.speed.sqrt
      (K.sqrt_pos.mpr h.pos).ne'
  have c := ((Reads.ofNat 2).inv two_ne_zero).mul (d.mul b)
  rw [mul_left_comm, inv_mul_cancel_left₀ two_ne_zero] at c
  exact c.congr ((h.rapid ht).mono fun e => by rw [song, half, (chime_probe e _).chord]; rfl)

variable [Pack.FockTheory]

theorem price (ht : Reads t s) (hn : Reads w n) :
    RPrice Score.rent (song (instant l s) n) := by
  refine .via_test ((h.rapid ht).mono fun e => (chime_probe e _).real) fun v hv => ?_
  obtain ⟨x, hx⟩ := hv.sings
  have e := h.ping ht hn hx
  apply (reads_price (e.congr (.of_forall (half_comm ..)))).mp
  have z := (Price.mon Score.rent).mul (hv.price hx)
  rw [add_zero] at z
  exact z.of_abs_le ((h.hilbert t w hx.pos).trans (le_abs_self _))

theorem costed (ht : Reads t s) : Ev (∀ n, 4 * ‖song (instant l s) n‖ ≤ cost) := by
  refine ev_forall.mpr fun n => ?_
  have k := (RPrice.const (4 : ℝ)).mul (h.price ht (KSph.reads_of n)).norm
  rw [zero_add] at k
  exact k.rent.mono fun e => (le_abs_self _).trans e

variable [Years.Dial] {a : Score Years.Dial.size} {z : Family Spool}

theorem models (hz : a.Rendered (f.staff σ) z) :
    Models (fun x : K × KS2 => a.hit (f.staff σ) x.1 x.2)
      (fun x i => refrain z (instant l) x.1 x.2 i) := by
  intro k _ b hk i
  obtain ⟨v, hv, e⟩ := hz.voice.row i hk.fst
  refine (h.ping hk.fst hk.snd hv.J).congr (.of_forall ?_)
  intro
  change _ = z.L b.1 (-J _) i
  rw [e, half_J, half_comm]

variable [WAction.Theory] [FG.Theory]

theorem timbral (hs : Afloat s) :
    Ev (Timbral (instant l s) Puffer.g (lamp l) s (chorus l s)) := by
  obtain ⟨t, ht⟩ := hs.mod.exists_value
  have u : Ev (∀ x, ‖x‖ ≤ 1 → (instant l s).Caught (core x).1 (chorus l s x) (-s)) :=
    ev_forall'.mpr fun _ => ev_imp.mpr fun hx =>
      (h.route.safe hs.neg).caught ((RPrice.const (1:ℝ)).of_le_real hx)
  filter_upwards [u, h.costed ht, h.route.fits hs.neg] with _ hu hc hf using
    ⟨hf, fun {_} => hu _, fun i c => (l _).cast _ i c,
      fun x => (l _).beam_rev _ x, hc⟩

variable [TuneRead] [Book] [Rudder] [RudderOK] [BeltLaw]

theorem concert (hz : a.Rendered (f.staff σ) z)
    (hs : Detect.Shows (a.hit (f.staff σ)) a.A)
    (hg : Ev (0.8 ≤ g))
    (hm : Ev (M ^ (1.001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.999 : ℝ))) :
    ∃ p : Hy Palette, WellPainted p ∧ Ev (Concert z Puffer.g (lamp l) p Rudder.now) := by
  have e : Ev (∀ u, 0.8 * ‖u‖^2 ≤ ⟪u, z.A u⟫_ℝ) := by
    filter_upwards [hg, hz.pinion.expands hz.good.toRegister hz.growth] with _ hg he u using
      (mul_le_mul_of_nonneg_right hg (sq_nonneg _)).trans (he u)
  obtain ⟨p, hp, hd⟩ := TuneRead.build _ _ z.A (refrain z (instant l)) hs hz.pinion (h.models hz) e hm
  refine ⟨p, hp, ?_⟩
  have k : Ev (∀ s, Active s → Timbral (instant l s) Puffer.g (lamp l) s (chorus l s)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun u => h.timbral (.active u)
  filter_upwards [hd, k] with _ d u using ⟨_, fun s hs => ⟨_, u s hs⟩, d⟩

end Tuned

end

/-!
## A fitted concert
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open Years Tune Trine WGeo
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
variable [Request] [Design]

variable [Book]

structure Banner [Moment] [Tempo] (u : ℝ) : Prop where
  pulse : sigma = breath u
  rate : 0.89 < g ∧ g < 0.954
  size : M ^ (1.001 : ℝ) ≤ sigma ∧ sigma ≤ M ^ (0.999 : ℝ)

structure Ink [Moment] [Years.Dial] (p : Palette) (q : ℝ) (n : ℕ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (p i) ∧ Function.Odd (p i)
  supp : ∀ i y, d ^ (-q) ≤ |y| → p i y = 0
  tame : ∀ i y, |iteratedDeriv n (p i) y| ≤ d ^ (-q)
  vanish : ∀ i, ∫ y, y ^ n * p i y = 0

def finePrint (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)

lemma fine_pos (j) : 0 < finePrint j := by unfold finePrint; positivity

structure Playbill [Moment] [Years.Dial] where
  time : Tempo
  z : Spool
  lamp : Loupe
  pal : Palette

variable [SecMetric] [OptNorm]

structure Works [Moment] [Years.Dial] [Tempo] (z : Spool) (lamp : Loupe) (pal : Palette)
    (g : Rep) (u : ℝ) (v : Current) (j n : ℕ) : Prop where
  banner : Banner u
  fits : z.Fits
  light : lamp.Focuses z (aurora g)
  concert : Concert z g lamp pal v
  ink : Ink pal (finePrint j) n
  size : Years.Dial.size ≤ 100 * book.n

def Playbill.Success [Moment] [Years.Dial] (p : Playbill) :=
  letI := p.time
  Works p.z p.lamp p.pal

class Premiere [Scene] [GaugeUp] [Rudder] [Puffer] : Prop where
  holds : ∃ _ : Years.Dial, ∃ p : ∀ [UIdx], Playbill,
    ∀ j n, Ev (p.Success Puffer.g GaugeUp.u Rudder.now j n)

theorem tempo_size [Scene] [GaugeUp] [GaugeUp.OK] :
    Ev (M * d ^ (2*Bb) ≤ WGeo.pulse ∧ WGeo.pulse ≤ M * d ^ (-(2*Bb))) := by
  have f : 0 < book.factor :=
    div_pos (by price []) (Finset.sum_pos (fun i _ => book_good.m_pos i) Finset.univ_nonempty)
  have t : 0 < target := by norm_num [target]
  unfold WGeo.pulse breath
  price [GaugeUp.OK.bounds, f, t, Real.pi_pos]

variable [Block] [GaugeUp] [GaugeUp.OK]

lemma banner [Years.Dial] {a : Score Years.Dial.size} (ha : a.Register)
    [Pace] (hg : Reads a.gamma g) (hs : Ev (sigma = WGeo.pulse)) :
    Ev (Banner GaugeUp.u) := by
  have lo : K.real 0.89 < a.gamma := lt_of_lt_of_le (by norm_num [map_ofNat]) ha.gamma_range.1
  have hi : a.gamma < K.real 0.954 := ha.gamma_range.2.trans_lt (by norm_num [map_ofNat])
  have sz : Ev (M ^ (1.001 : ℝ) ≤ WGeo.pulse ∧ WGeo.pulse ≤ M ^ (0.999 : ℝ)) := by
    price [tempo_size]
  filter_upwards [hs, (Reads.real _).ev_lt hg lo, hg.ev_lt (Reads.real _) hi, sz] with
    _ e l h s using ⟨e, ⟨l, h⟩, e.symm ▸ s⟩

variable [SecNorm] [Ward.MetricTheory] [OscAPI]
variable [SchAPI] [Collar.Theory] [Collar.ShiftAPI] [TT.Theory] [Loom] [Puffer]
variable [PufferOK] [KGeom] [ArcTheory] [Pack.BridgeTheory] [Pack.KIPTheory]
variable [ZoomCalc.TransferTheory] [Pack.OpticTheory] [Pack.OpticTransferTheory]
variable [Delay.KRaysAPI] [Delay.RaysAPI] [Delay.SymbolAPI]
variable {f : Fabric} {l : File} {σ : K}

variable [Pack.FockTheory] [Pack.ModeTheory] [Pack.RotateTheory] [Pack.InstallTheory]
variable [Pack.QuarticTheory] [TuneRead] [Ward.AlignTheory] [Ward.BulkTheory]
variable [WAction.Theory] [FG.Theory] [PianoTheory] [CombTheory]
variable [IntegrationTheory] [FilterTheory] [Rudder] [RudderOK] [BeltLaw]

theorem debut [Years.Dial] (hf : f.Runs) (hp : 0 < σ) (hs : Reads σ WGeo.pulse)
    (hb : (f.staff σ).Hilbert)
    (size : Years.Dial.size ≤ 100 * book.n)
    {a : Score Years.Dial.size} (ha : a.Good (f.staff σ))
    (hd : Detect.Shows (a.hit (f.staff σ)) a.A) :
    Premiere := by
  let : Pace := ⟨⟨WGeo.pulse, rep a.gamma⟩⟩
  have hg : Reads a.gamma g := .rep _
  obtain ⟨l, hl⟩ := route_exists hf
  have r := (hl.pilot σ).rotor
  obtain ⟨z, -, hz⟩ := Score.render ha hp hs hg (r.turbine (hf.toGood.swift σ))
  have link : Linked l z := fun _ hx =>
    let ⟨_, h⟩ := hx.exists_value
    r.close hz.turbine.toRotor _ h
  have k := banner ha.toRegister hg (.of_forall rfl)
  have u : Tuned f l σ := ⟨hl, hb, hs, hp⟩
  obtain ⟨p, he, hc⟩ := u.concert hz hd
    (k.mono fun h => le_trans (by norm_num) h.rate.1.le) (k.mono (·.size))
  let : Paint := ⟨p⟩
  have : PaintOK := he
  refine ⟨_, ⟨Pace.tempo, z, lamp l, p⟩, fun j n => ?_⟩
  filter_upwards [k, hz.fits, hl.focuses link, hc, PaintOK.smooth, PaintOK.supp _ (fine_pos j),
    PaintOK.tame _ (fine_pos j) n, PaintOK.vanish n] with _ g b q c h t i v using
    ⟨g, b, q, c, ⟨h, t, i, v⟩, size⟩

end

/-!
## Diagonalizing the concert
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open Years Tune Trine WGeo
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
variable [Request] [Design]

variable [Book] [SecMetric] [OptNorm]
namespace Premiere

abbrev Entry [Moment] := (d : Years.Dial) × @Playbill _ _ _ d

def Pass [Moment] (e : Entry) :=
  letI := e.1
  e.2.Success

section
variable [Scene] [GaugeUp] [Rudder] [Puffer]

def Good (e : ∀ [UIdx], Entry) : Prop :=
  ∀ j n, Ev (Pass e Puffer.g GaugeUp.u Rudder.now j n)

theorem ticket [Premiere] : ∃ e, Good e :=
  let ⟨_, _, h⟩ := Premiere.holds
  ⟨⟨_, _⟩, h⟩

lemma lock {f : Hy ℕ} (n : ℕ) (h : Ev (f ≤ n)) : ∃ k : ℕ, Ev (f = k) := by
  induction n with
  | zero => exact ⟨0, h.mono Nat.eq_zero_of_le_zero⟩
  | succ n ih =>
    by_cases b : Ev (f = n+1)
    · exact ⟨_, b⟩
    · exact ih ((h.and (ev_not.mpr b)).mono fun u => Nat.le_of_lt_succ (u.1.lt_of_ne u.2))

lemma straight [UIdx] (k : ℕ) (e : Entry) (h : @Years.Dial.size e.1 = k) :
    ∃ p, e = (⟨⟨k⟩, p⟩ : Entry) := by
  rcases e with ⟨⟨n⟩, p⟩
  change n = k at h
  cases h
  exact ⟨_, rfl⟩

lemma pass_size [UIdx] {e : Entry} (h : Pass e Puffer.g GaugeUp.u Rudder.now 0 0) :
    @Years.Dial.size e.1 ≤ 100 * book.n :=
  letI := e.1
  letI := e.2.time
  h.size

theorem with_ticket {e} (he : Good e) : Premiere := by
  obtain ⟨k, hk⟩ := lock (f:=fun [_] => @Years.Dial.size e.1) _ ((he 0 0).mono pass_size)
  let : Years.Dial := ⟨k⟩
  have [UIdx] : Nonempty Playbill :=
    ⟨⟨⟨0, 0⟩, ⟨0, 0, 0, 0, 0⟩, ⟨0⟩, 0⟩⟩
  obtain ⟨p, hp⟩ := ev_exists'.mp (hk.mono (straight k e))
  exact ⟨_, p, fun j n => ((he j n).and hp).mono fun ⟨h, g⟩ => by rw [g] at h; exact h⟩
end

@[diag_gate]
theorem gate [Blocks] [∀ [Track], GaugeUp] [∀ [Track], Rudder]
    [∀ [Track], Puffer] [∀ [Track], Premiere] :
    DiagGate (fun [Diag] => @Premiere _ _ _ _ _ _ GaugeUp.diag Rudder.diag Puffer.diag) := by
  let e [Track] : ∀ [UIdx], Entry := ticket.choose
  have he [Track] : Good e := ticket.choose_spec
  have k : DiagGate (fun [Diag] => @Good _ _ _ _ _ _ GaugeUp.diag Rudder.diag Puffer.diag
      (takeDiagDep (A := Entry) e)) := by
    unfold Good
    exact .all fun j => .all fun n => DiagGate.transfer (he j n)
  refine k.mono ?_
  intro
  let := GaugeUp.diag
  let := Rudder.diag
  let := Puffer.diag
  exact with_ticket

end Premiere

variable [Scene] [GaugeUp] [Rudder] [Puffer]

class Live [Years.Dial] [Pace] [Paint] [Rack] [Lumen] : Prop where
  concert : Ev (Concert spool Puffer.g loupe palette Rudder.now)

namespace Premiere
variable [Premiere]

@[instance_reducible] def dial : Years.Dial := holds.choose
attribute [local instance] dial

def play : ∀ [UIdx], Playbill := holds.choose_spec.choose

@[instance_reducible] def pace : Pace := ⟨play.time⟩
@[instance_reducible] def paint : Paint := ⟨play.pal⟩
@[instance_reducible] def lumen : Lumen := ⟨play.lamp⟩
@[instance_reducible] def rack : Rack := ⟨play.z⟩

attribute [local instance] pace paint lumen rack

theorem wok (j n) :
    Ev (Works spool loupe palette Puffer.g GaugeUp.u Rudder.now j n) :=
  holds.choose_spec.choose_spec j n

theorem live : Live := ⟨(wok 0 0).mono (·.concert)⟩

theorem view : ViewOK := ⟨(wok 0 0).mono (·.light)⟩

theorem ok : RackOK := ⟨(wok 0 0).mono (·.fits)⟩

theorem beat : Beat := ⟨(wok 0 0).mono (·.banner.pulse)⟩

theorem paceOK [GaugeUp.OK] : PaceOK where
  rate := (wok 0 0).mono (·.banner.rate)
  speed := ⟨_, (tempo_size.and (@Beat.eq _ _ _ _ _ _ beat)).mono fun ⟨h, e⟩ => e.symm ▸ h⟩

lemma ink (q : ℝ) (hq : 0 < q) (n : ℕ) : Ev (Ink palette q n) := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hq
  filter_upwards [(wok j n).mono (·.ink)] with _ h
  have hm := Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
    (neg_le_neg (show finePrint j ≤ q from hj.le))
  exact ⟨h.smooth, fun _ _ hy => h.supp _ _ (hm.trans hy),
    fun _ _ => (h.tame _ _).trans hm, h.vanish⟩

theorem paintOK : PaintOK where
  smooth := (wok 0 0).mono (·.ink.smooth)
  supp q hq := (ink q hq 0).mono (·.supp)
  tame q hq n := (ink q hq n).mono (·.tame)
  vanish n := (wok 0 n).mono (·.ink.vanish)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Wave.WStable.Premiere.dial
  SmoothBranching.ADS.Wave.WStable.Premiere.pace
  SmoothBranching.ADS.Wave.WStable.Premiere.paint
  SmoothBranching.ADS.Wave.WStable.Premiere.lumen
  SmoothBranching.ADS.Wave.WStable.Premiere.rack
  SmoothBranching.ADS.Wave.WStable.Premiere.live
  SmoothBranching.ADS.Wave.WStable.Premiere.view
  SmoothBranching.ADS.Wave.WStable.Premiere.ok
  SmoothBranching.ADS.Wave.WStable.Premiere.beat
  SmoothBranching.ADS.Wave.WStable.Premiere.paceOK
  SmoothBranching.ADS.Wave.WStable.Premiere.paintOK

end Premiere
end

/-!
## Taking the score at the cleared station
-/

section
open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open Years Tune Trine WGeo
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
variable [Request] [Design]

variable [Book]

variable [Block] [OptNorm] [SecMetric] [SecNorm] [Ward.MetricTheory] [OscAPI]
variable [SchAPI] [Collar.Theory] [Collar.ShiftAPI] [TT.Theory] [Loom] [Puffer]
variable [PufferOK] [KGeom] [ArcTheory] [Pack.BridgeTheory] [Pack.KIPTheory]
variable [ZoomCalc.TransferTheory] [Pack.OpticTheory] [Pack.OpticTransferTheory]
variable [Delay.KRaysAPI] [Delay.RaysAPI] [Delay.SymbolAPI]
variable {f : Fabric} {l : File} {σ : K}

variable [Pack.FockTheory] [Pack.ModeTheory] [Pack.RotateTheory] [Pack.InstallTheory]
variable [Pack.QuarticTheory] [TuneRead] [Ward.AlignTheory] [Ward.BulkTheory]
variable [WAction.Theory] [FG.Theory] [PianoTheory] [CombTheory]
variable [IntegrationTheory] [FilterTheory] [Rudder] [RudderOK] [BeltLaw]

open Screen Lab Echo
variable [GaugeUp] [GaugeUp.OK] [Tidy] [Loft] [Vapor] [Cleared] [Throttle]

lemma one_staff (v : Boat) : v.fabric.staff v.staff.σ = v.staff := by
  have wave (t) : v.fabric.wave t = v.staff.wave t := by
    have hv : v.fabric.speed = v.speed.actual := dial_amp _
    rw [Fabric.wave, hv]; rfl
  rw [Fabric.staff, funext wave]
  rfl

lemma positive_duration : Reads Cleared.staff.σ WGeo.pulse ∧ 0 < Cleared.staff.σ := by
  have u : 0 < Cleared.x.u 0 :=
    (mon_pos _).trans_le ((Reads.mon _).le Throttle.read
      (GaugeUp.OK.bounds.mono fun h => by rw [stepR_eq]; exact h.1))
  have m : Reads (mon (s 600)) M :=
    (Reads.mon _).congr (.of_forall (by intro; rw [stepR_eq]; rfl))
  have r : Reads Cleared.staff.σ WGeo.pulse :=
    (((Reads.real _).mul (Reads.real _)).mul m).div ((Reads.real _).mul Throttle.read)
      (mul_ne_zero K.pi_ne_zero u.ne')
  exact ⟨r, (mul_pos (mon_pos _) (mon_pos _)).trans_le ((m.mul (Reads.mon _)).le r
    (tempo_size.mono fun h => by rw [stepR_eq]; exact h.1))⟩

theorem premiere [Signal] [LaunchLift] [TransferTheory] : Premiere := by
  have e : Cleared.fabric.staff Cleared.staff.σ = Cleared.staff := one_staff _
  obtain ⟨n, hn, a, ha, h⟩ := TransferTheory.score
  let : Years.Dial := ⟨n⟩
  exact debut (a:=a) LaunchLift.runs positive_duration.2 positive_duration.1
    (by rw [e]; exact TransferTheory.hilbert) hn (by rw [e]; exact ha) (by rw [e]; exact h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.premiere

end

/-!
## Hearing the concert

Endpoint `Coda.finale`. Prove the optical observations of the lamp
satisfy the visibility test in the reversal. This is the passage
from the instantaneous prediction of `Song` to the observation
hypothesis needed in the reversal (`ReadOK`):

* exact ray history in the yard gauge satisfies the energy,
  direction and rudder-step hypotheses for detection;
* for each window we can indeed use the prism prediction;
* hence the vector of observations follows the song; we do
  this for the entire real functional (`phrase`), then apply
  the listening cutoff;
* integrate the readings against belt weights, apply the discount.
  Eligibility of the history yields a full-rank reading on the
  peg space.

ADS X window test, H-Stable observation. In the past convention
as in `Read`. We work after diagonalization; some other items from
H-Stable are used inside the certificate of `Song`, properly
prepared before diagonalization.
-/

open Ultra ZoomCalc Filter
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise FastInstances.Euclidean
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise Real
sb_fix_matrix

open Years Tune Trine WGeo
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
variable [Request] [Design]

namespace Coda
variable [Scene] [SecMetric] [OptNorm] [Pace] [Years.Dial] [Rack] [Paint]
variable [Yard] [Puffer] [Lumen] [Rudder]

def tick (j : ℕ) : ℝ := 2 * π * j

abbrev blur [UIdx] : ℝ := M ^ (0.72 : ℝ)
abbrev fee [UIdx] : ℝ := M ^ (0.1 : ℝ)
abbrev stop [UIdx] : ℝ := m ^ (-0.91 : ℝ)

structure Cutoffs [UIdx] : Prop where
  pos : 0 < sigma
  ear_le : ear ≤ mid / 2
  low_le : low ≤ ear
  margin : blur ≤ (cost * √sigma)/2
  fee_bound : cost * blur ≤ √sigma * fee
  limit : tick 1 * endListening ≤ stop
  stop_active : stop ≤ m ^ (-0.95 : ℝ)
  stop_in : stop ≤ m⁻¹
  stop_yard : stop ≤ Yard.reach

lemma limits : Ev (tick 1 * endListening ≤ stop ∧ stop ≤ m ^ (-0.95 : ℝ) ∧
    stop ≤ m⁻¹ ∧ stop ≤ Yard.reach) := by
  simp only [stop, tick, Nat.cast_one, mul_one, endListening, Yard.reach]
  price [Real.pi_pos]

lemma ear_span : Ev (ear ≤ mid / 2 ∧ low ≤ ear) := by
  unfold ear low mid chi
  price []

lemma cutoffs [PaceOK] [Sparse] : Ev Cutoffs := by
  obtain ⟨q, hq⟩ := PaceOK.speed
  have h : Ev (0 < sigma ∧ blur ≤ (cost * √sigma)/2 ∧ cost * blur ≤ √sigma * fee) := by
    unfold blur fee cost
    price [hq]
  filter_upwards [limits, ear_span, h] with _ ⟨a, b, c, d⟩ ⟨e, f⟩ ⟨i, j, k⟩ using
    ⟨i, e, f, j, k, a, b, c, d⟩

/-! ### Marked ray history -/

def mark (j : ℕ) : ℤ := j * 2

lemma mark_next (j : ℕ) : mark (j+1) = mark j + 2 := by simp [mark, add_mul]

lemma time_mark (j) : Yard.time (mark j) = tick j := by
  unfold Yard.time mark tick
  push_cast
  ring

lemma time_zero : Yard.time 0 = 0 := by simp [Yard.time]

lemma tick_pos (j) : 0 ≤ tick j := by unfold tick; positivity

section
variable [UIdx]

def turn (j : ℕ) (n : S2) := Ray.mark Yard.sky 0 (mark j) n.1

def head (j) (n) := sph.toSph (turn j n)

def vol (j) (n) := rad (turn j n)

structure Backstory : Prop where
  origin (n) : head 0 n = n ∧ vol 0 n = 1
  vol (n) {j : ℕ} (hj : j ≤ endListening) : 0 < vol j n ∧ vol j n ≤ 1
  step (n) {j : ℕ} (hj : (j:ℝ)+1 ≤ endListening) :
    Rudder.now.Step (head j n) (Coda.vol j n) (head (j+1) n) (Coda.vol (j+1) n)
  ray (n : S2) {j : ℕ} (hj : j ≤ endListening) :
    Ray.flow Yard.sky .pos 0 (tick j) (1, n.1) = (1, Coda.vol j n • (head j n).1)

lemma turn_eq (j n) : vol j n • (head j n).1 = turn j n :=
  sph.rad_smul_incl_toSph _

lemma Cutoffs.tick (h : Cutoffs) {j : ℕ} (hj : j ≤ endListening) :
    |tick j| ≤ stop := by
  rw [abs_of_nonneg (tick_pos j)]
  refine le_trans ?_ h.limit
  unfold Coda.tick
  rw [Nat.cast_one, mul_one]
  exact mul_le_mul_of_nonneg_left hj Real.two_pi_pos.le

lemma Cutoffs.mark (h : Cutoffs) {j : ℕ} (hj : j ≤ endListening) :
    |Yard.time (mark j)| ≤ Yard.reach := by
  rw [time_mark]
  exact (h.tick hj).trans h.stop_yard

lemma reached : |Yard.time 0| ≤ Yard.reach := by
  rw [time_zero, abs_zero, Yard.reach]
  exact div_nonneg (by norm_num) m_pos.le

end

lemma backstory [Ray.FlowTheory] [YardOptics] [YardStep] :
    Ev (Cutoffs → Backstory) := by
  obtain ⟨a, -, r⟩ := YardOptics.long.rates
  filter_upwards [YardOptics.long.close.good, r, YardStep.move] with _ g r s h
  have p (n : S2) (j) : 0 < vol j n :=
    rad_pos_iff.mpr (g.flow_ne .pos _ _ (sph.incl_ne_zero n))
  constructor
  · intro n
    have e : turn 0 n = n.1 :=
      congrArg Prod.snd (g.flow_self _ _ (sph.incl_ne_zero n))
    rw [head, vol, e]
    exact ⟨sph.toSph_incl _, sph.rad_incl _⟩
  · intro n j hj
    refine ⟨p n j, (r.energy reached (h.mark hj) (by unfold mark; positivity)
      _ (sph.incl_ne_zero n)).trans ?_⟩
    rw [sph.rad_incl, one_mul, Real.exp_le_one_iff, time_mark, time_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) h.pos.le) (tick_pos _)
  · intro n j hj
    have b := h.mark (j:=j) ((le_add_of_nonneg_right zero_le_one).trans hj)
    have c := h.mark (j:=j+1) (by rwa [Nat.cast_add, Nat.cast_one])
    specialize s (mark j) (by simp [mark]) b
    rw [← mark_next] at s
    refine s c _ _ _ _ (p n j) (.inl ?_)
    rw [turn_eq, turn_eq]
    exact r.cocycle reached b c _ (sph.incl_ne_zero n)
  · intro n j hj
    rw [turn_eq, ← time_mark, ← time_zero, r.ray reached (h.mark hj) 1 (.inl rfl)
      n.1 (sph.incl_ne_zero n), ite_eq_left (by simp [mark])]
    rfl

/-! ### Window test bounds -/

structure Stage [UIdx] : Prop extends Cutoffs, Backstory where
  fit : spool.Fits
  lit : loupe.Focuses spool Yard.past
  smooth (i) : Continuous (palette i)
  panel : Yard.Panel
  estimate {j : ℕ} (hj : j ≤ endListening) (n : S2) {p : Prism}
    (hp : p.Fits Puffer.g (-tick j)) {x : Tune} {col : Rep}
    (hv : p.Caught (core x).1 col (-tick j)) :
    |Yard.test (tick j) n (aurora col) -
      (Coda.vol j n * √sigma) * chime p (head j n) x| ≤ blur

lemma stage [WindowTheory] [Delay.RaysAPI] [YardOptics] [YardStep] [PaceOK] [Sparse]
    [Ray.FlowTheory] [Ray.GaugeTheory] [DoubleTheory] [YardOK] [ViewOK] [RackOK] [PaintOK] :
    Ev Stage := by
  filter_upwards [cutoffs, backstory, RackOK.fits, ViewOK.focuses, PaintOK.smooth, Yard.panel,
    WindowTheory.prediction] with _ h r fit lit c pn pred
  have r := r h
  refine ⟨h, r, fit, lit, (fun i => (c i).1.continuous), pn, ?_⟩
  intro j hj n p hp x col hv
  have er : Ray.flow Yard.sky .pos 0 (tick j) (1, n.1) =
      (1, -(vol j n • (-(head j n)).1)) := by
    change _ = (_, -(_ • -_))
    rw [smul_neg, neg_neg]
    exact r.ray n hj
  have b := pred _ (h.tick hj) p hp _ _ hv n _ _ (r.vol n hj).1 er _ (nose_cycle _ _)
  have e : vol j n * √sigma * ratio = vol j n * p.a * 4 * qOpt := by
    rw [ratio, hp.a, mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos.mpr h.pos).ne']
    ring
  rw [chime, ← mul_assoc _ ratio, e]
  exact b.trans (mul_le_of_le_one_left (Real.rpow_nonneg M_pos.le _) (r.vol n hj).2)

/-! ### One window -/

variable [UIdx]
abbrev Choir := Tune →ₗ[ℝ] Rep

structure Booth (j : ℕ) (p : Prism) (B : Choir) : Prop
    extends Stage, Timbral p Puffer.g loupe (tick j) B where
  listens : j ≤ endListening

lemma audible {p : Prism} {t : ℝ} {v col} (h : p.Caught v col (-t)) :
    Yard.Audible t (aurora col) := by
  intro x hx
  have z : defZ (Canvas.timeFlip x) = defZ x := Quill.z_timeFlip
  have y : Prism.Open (-t) (Canvas.timeFlip x) := by
    refine ⟨?_, z.symm ▸ hx.2⟩
    rw [show Canvas.timeFlip x 0 = -x 0 by simp, neg_sub_neg, abs_sub_comm]; exact hx.1
  have c : Continuous Canvas.timeFlip := (matCL _ _ _).continuous
  constructor
  · exact DiskChart.continuousAt_pull ((h.smooth _ y).continuousAt.comp c.continuousAt)
      continuousAt_const
  · intro e
    rw [aurora_val, h.wall _ y (z.trans e)]
    simp [pull]

def tape (B : Choir) (j : ℕ) (n : S2) (x : Tune) :=
  Yard.test (tick j) n (aurora (B x))

def phrase (B : Choir) (j : ℕ) (n : S2) : Tune := Tune.chord (tape B j n)

namespace Booth

variable {j : ℕ} {p : Prism} {B : Choir}
variable (h : Booth j p B)
include h

lemma clear (x : Tune) : Yard.Audible (tick j) (aurora (B x)) := by
  by_cases hx : x = 0
  · exact audible (h.caught (by simp [hx]))
  rw [← smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x, map_smul, map_smul]
  exact (audible (h.caught (norm_smul_inv_norm hx).le)).smul _

lemma probe (n) : Probe (tape B j n) where
  add x y := by
    unfold tape
    rw [map_add, map_add, h.panel.add (h.clear _) (h.clear _)]
  mul c x := by unfold tape; rw [map_smul, map_smul, Yard.test_smul]
  rev x := by unfold tape; rw [h.rev]

lemma tape_one (n) (i) (c) :
    tape B j n (c • one i) = loupe.testOne (tick j) n i c := by
  rw [Loupe.testOne, Ray.opWin_ofReal, Loupe.jade, h.cast]
  rfl

lemma read (n) : loupe.read (tick j) n = cut ear (phrase B j n) := by
  ext i
  rw [cut_apply]
  simp only [Loupe.read, ← h.tape_one, one_smul]
  rfl

lemma continuous : Continuous (phrase B j) := by
  have c (x : Tune) : Continuous fun n => tape B j n x :=
    h.panel.continuous (h.clear x)
  refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
  exact Complex.equivRealProdCLM.symm.continuous.comp ((c _).prodMk (c _))

lemma parity (n) (i : Cal) (hi : i.vol ≤ ear) (c : ℂ) :
    tape B j (-n) (c • one i) = i.parity * tape B j n (c • one i) := by
  have a : Active (tick j) := (h.tick h.listens).trans h.stop_active
  unfold tape
  rw [← h.cast]
  refine h.panel.inversion (fun x hx => ?_) _
  exact (dye_pull ..).symm.trans (by rw [(h.lit.sharp a (hi.trans h.ear_le) hx).inv, dye_mul]; rfl)

lemma inversion (n) : loupe.read (tick j) (-n) = inv (loupe.read (tick j) n) := by
  ext i
  simp only [inv_apply, Loupe.read, ← h.tape_one, WithLp.ofLp_toLp]
  split_ifs with hi
  · rw [h.parity n i hi, h.parity n i hi]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
    · rw [Complex.im_ofReal_mul]
  · rw [mul_zero]

omit h in
lemma via_unit (y : Tune) (hy : ∀ x : Tune, ‖x‖ ≤ 1 → (⟪y, x⟫_ℂ).re ≤ blur) :
    ‖y‖ ≤ blur := by
  by_cases z : y = 0
  · rw [z, norm_zero]; exact Real.rpow_nonneg M_pos.le _
  specialize hy (‖y‖⁻¹ • y) (norm_smul_inv_norm z).le
  rwa [inn_mul_right, Complex.smul_re, smul_eq_mul, inn_sq, sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr z)] at hy

variable [OscAPI] [Delay.SymbolAPI]
lemma error (n) :
    ‖phrase B j n - (vol j n * √sigma) • song p (head j n)‖ ≤ blur := by
  refine via_unit _ fun x hx => ?_
  rw [inner_sub_left, Complex.sub_re, phrase, (h.probe n).chord,
    inn_mul_left, Complex.smul_re, song, (chime_probe h.fits.state _).chord]
  exact (abs_le.mp (h.estimate h.listens n h.fits (h.caught hx))).2

theorem sound : loupe.ClearSound (tick j) where
  continuous := by
    rw [funext h.read]
    exact (cut ear).continuous.comp h.continuous
  test n i hi c := by
    rw [h.read, cut_apply, ite_eq_left hi, ← h.tape_one]
    exact (h.probe n).one i c
  real n := (h.read n).symm ▸ (h.probe n).real.cut _
  inv := h.inversion
  small n := by
    have a := h.vol n h.listens
    have b := Real.sqrt_nonneg sigma
    have r : ‖song p (head j n)‖ ≤ cost/2 := by
      linarith only [h.cost (head j n), cost_pos]
    rw [h.read]
    refine (norm_cut_le _ _).trans ((norm_le_norm_sub_add _ _).trans
      ((add_le_add_left ((h.error n).trans h.margin) _).trans ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg a.1.le b)]
    have z := mul_le_mul (mul_le_mul_of_nonneg_right a.2 b) r (norm_nonneg _)
      (mul_nonneg zero_le_one b)
    linarith only [z]

end Booth

/-! ### Discounted peg-vector readout -/

def pick (j : ℕ) : Tune →L[ℝ] Years.Dial.V :=
  (spool.L (tick j)).comp (-(J.restrictScalars ℝ))

lemma pick_apply (j : ℕ) (x) : pick j x = spool.L (tick j) (-J x) := rfl

def heart (j : ℕ) (n : S2) : Years.Dial.V :=
  (√sigma)⁻¹ • pick j (loupe.read (tick j) n)

variable [OscAPI] [Delay.SymbolAPI]

lemma Booth.compare {j p B} (h : Booth j p B) (n) :
    ‖heart j n - vol j n • pick j (song p (head j n))‖ ≤ fee := by
  have pos := Real.sqrt_pos.mpr h.pos
  have r := h.fit.point ((h.tick h.listens).trans h.stop_in)
  have u : pick j (loupe.read (tick j) n) = pick j (phrase B j n) := by
    rw [h.read, pick_apply, J_cut, ← map_neg, ← r.low_L, cut_cut,
      min_eq_left h.low_le, r.low_L]
    rfl
  rw [← mul_le_mul_iff_of_pos_left pos, ← abs_of_pos pos, ← Real.norm_eq_abs, ← norm_smul]
  rw [Real.norm_eq_abs, abs_of_pos pos, heart, smul_sub, smul_inv_smul₀ pos.ne',
    u, smul_smul, mul_comm _ (vol _ _), ← map_smul, ← map_sub, pick_apply]
  refine le_trans ((spool.L _).le_opNorm _) (le_trans ?_ h.fee_bound)
  rw [norm_neg, norm_J]
  exact mul_le_mul r.norm_L (h.error n) (norm_nonneg _) cost_pos.le

open MeasureTheory

lemma decoding (h : Stage) {j : ℕ} (hc : Continuous (loupe.read (tick j))) (u) :
    let f (n : S2) := palette.mix u (n.val 2 / belt)
    pick j (∫ n, f n • loupe.read (tick j) n ∂area2) = √sigma • ∫ n, f n • heart j n ∂area2 := by
  intro f
  have c : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_const.mul
      ((h.smooth i).comp (((continuous_apply 2).comp continuous_subtype_val).div_const _))
  rw [← (pick j).integral_comp_comm (φ:=fun n => f n • loupe.read (tick j) n) ((c.smul hc).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)), ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [map_smul, heart, smul_comm _ (f n), smul_inv_smul₀ (Real.sqrt_pos.mpr h.pos).ne']

lemma decoded (h : Stage) (g : ∀ j : ℕ, j ≤ endListening → loupe.ClearSound (tick j))
    {n : ℕ} (hn : n ≤ endListening) (u) :
    spool.listen (fun j => ∫ w : S2, palette.mix u (w.val 2 / belt) • loupe.read (tick j) w ∂area2) n
      = Detect.reading spool.A heart n (palette.mix u) := by
  unfold Spool.listen Detect.reading
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have c := (g j ((Nat.cast_le.mpr (Finset.mem_Ico.mp hj).2.le).trans hn)).continuous
  change √sigma • spool.discount (tick j) (pick j _) = _
  rw [decoding h c u, map_smul, smul_smul, ← sq, Real.sq_sqrt h.pos.le]
  rfl

theorem visible (h : Stage) (hc : Concert spool Puffer.g loupe palette Rudder.now) :
    loupe.Observes spool palette := by
  obtain ⟨p, c, d⟩ := hc
  have b (j : ℕ) (hj : j ≤ endListening) : ∃ B, Booth j (p (tick j)) B :=
    let ⟨_, g⟩ := c _ ((h.tick hj).trans h.stop_active)
    ⟨_, h, g, hj⟩
  have s (j : ℕ) (hj : j ≤ endListening) := (b j hj).choose_spec.sound
  refine ⟨s, fun u n l r => ?_⟩
  have cp (j : ℕ) (hj : j ≤ endListening) : Continuous (heart j) :=
    (continuous_const (y := (√sigma)⁻¹)).smul ((pick j).continuous.comp (s _ hj).continuous)
  change ‖u‖ ≤ cost * ‖spool.listen (fun j => ∫ w : S2, _ • loupe.read (tick j) w ∂area2) n‖
  rw [decoded h s r]
  refine d heart cp (fun n => ?_) _ l r u
  refine ⟨fun j => head j n, fun j => vol j n, (h.origin n).1, (h.origin n).2, fun _ => h.step n,
    fun j hj => ?_⟩
  obtain ⟨x, y⟩ := h.vol n hj
  exact ⟨x, y.trans (by norm_num), (b j hj).choose_spec.compare n⟩

omit [UIdx] in
theorem finale [WindowTheory] [Delay.RaysAPI] [YardOptics] [YardStep] [PaceOK] [Sparse]
    [Ray.FlowTheory] [Ray.GaugeTheory] [DoubleTheory] [YardOK] [ViewOK] [RackOK] [PaintOK]
    [Live] : ReadOK :=
  ⟨(stage.and Live.concert).mono fun h => visible h.1 h.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.WStable.Coda.finale

end Coda

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
