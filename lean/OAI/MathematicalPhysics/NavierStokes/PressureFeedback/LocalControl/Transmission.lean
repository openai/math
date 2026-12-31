module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Theater
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Port
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Seat
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Gust
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CriterionAtFixedViscosity
import OAI.Analysis.PotentialTheory.BiotSavart.RepresentativeComparison
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Moments.SeparatedMoments
import OAI.Analysis.AsymptoticField.NI


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral OAI.Analysis.AsymptoticField.Tropical
open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl

open Analysis.AsymptoticField ChamberPackets PressureFeedback LayerGeneration Experiment
open scoped FastCol FastVector

set_option autoImplicit false

/-! ## Interface (transporting Col pressure ratings back to the model) -/

@[expose] public section

variable [Params]

/-- Split between actuator and wind. -/
structure Rig.Mix {u : Index} (R : Rig u) : Prop where
  split : ∀ π, ChamberPersistence.Impulse R.c π → ∀ h, ChamberPersistence.TestWind u.bank R.s h →
    (∀ t ∈ u.span, R.outward (R.self π h) t =
      R.outward (R.self π 0) t + R.outward (R.self 0 h) t) ∧
    ∀ t ∈ R.B.obs, ∀ c, R.inward (R.self π h) c t =
      R.inward (R.self π 0) c t + R.inward (R.self 0 h) c t

variable [Scale] [Scenery] [Cage.Cloud] [Cache] [Premiere]
variable [Width] [FourierSynthesis.Machine] [ReturnCalibration.Coupon]
  [ReturnCalibration.Coins] [AmbientField.TrajectoryColumnBounds]
variable [Anchor] [Vent] [Opening]
variable [VX.Theater] [Relay.Helm]

/-- The real pressure readings stay with the forecast, through either
interface to the inward reading (central or least-squares). -/
structure Reception (M : Cargo.Stream) (v : RepresentativeSequence VX.Field) : Prop where
  away {T : RepresentativeSequence ℝ} {t : 𝓡} : Represents T t → (Ev i, T i ∈ (index i).span) →
    ValNear (fun i => (rig i).outward (v i) (T i))
      (PressureCalendar.out M t) (PressureCalendar.Fee 800)⁻¹
  toward {T : RepresentativeSequence ℝ} {t : 𝓡} :
    Represents T t → (Ev i, T i ∈ (rig i).B.obs) → ∀ center,
    ValNear (fun i => (rig i).inward (v i) center (T i))
      (PressureCalendar.inlet M t) (PressureCalendar.Fee 800)⁻¹

class Readings : Prop where
  mix : Ev i, (rig i).Mix
  listen {π : RepresentativeSequence VF} {h : RepresentativeSequence VX.Field} :
    (Ev i, ChamberPersistence.Impulse (rig i).c (π i)) →
    (Ev i, ChamberPersistence.TestWind (index i).bank (rig i).s (h i)) →
    ∀ {ζ q M}, ζ ∈ Set.Icc 0 (PressureCalendar.Fee 899)⁻¹ →
      Cargo.Forecast VX.Theater.scene q ζ M →
      Cargo.Matches Scenery.f
        (fun i => ChamberPersistence.model (rig i).c (rig i).f (π i) (h i)) ζ M →
      Reception M (fun i => (rig i).self (π i) (h i))

end

namespace Read

open Set Metric Filter
open scoped ExactCash ContDiff

/-!
## A free-space view of the model

The pressure readings use periodic velocity, to compare directly
with the viscous experiment. Here we pass uniformly to free-space
Leray. In particular we do NOT require the periodic velocity to have
a harmonic exterior all the way to infinity.
-/

section
variable [Params] {u : Index}

/-- The useful extra clearances on the real side. -/
public structure Booth (R : Rig u) : Prop extends R.Layout where
  persistent : ChamberPersistence.Persistent R.s R.c R.f
  awayZone : |R.B.R| * 2 ≤ R.s.L / 100
  towardZone : ∀ t ∈ R.B.obs, ∀ x ∈ closedBall (R.B.o t) |R.B.aperture|, ‖x‖ ≤ R.s.L / 100

public theorem booth [Scale] [HarmonicTransfer.FarApart] {i : ℕ} [Funded i]
    {R : Rig (index i)} (g : R.Layout) (p : ChamberPersistence.Persistent R.s R.c R.f) : Booth R where
  toLayout := g
  persistent := p
  awayZone := by rw [g.length]; bank []
  towardZone t ht x hx := by
    have ho := g.size.o_size t ht
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [g.length]
    exact (norm_le_norm_sub_add ..).trans ((add_le_add hx ho).trans (by bank []))

public structure Call (R : Rig u) (π : VF) (h : VX.Field) : Prop extends Booth R where
  impulse : ChamberPersistence.Impulse R.c π
  wind : ChamberPersistence.TestWind u.bank R.s h

variable {R : Rig u} {π : VF} {h : VX.Field} {t : ℝ}

lemma Booth.positive (g : Booth R) : 0 < R.s.L := g.length.symm ▸ u.e_pos 218

@[expose] public def momentum (R : Rig u) (π : VF)
    (h : VX.Field) := ChamberPersistence.model R.c R.f π h

@[expose] public def placed (R : Rig u) (π : VF) (h : VX.Field) := Cargo.place R.f (momentum R π h)

@[expose] public def flash (R : Rig u) (π : VF) (h : VX.Field) : VX.Field := fun t =>
  biotSavart 0 (curl (placed R π h t))

namespace Call
variable (q : Call R π h)
include q

lemma played : ChamberPersistence.Played R.c R.f π h (momentum R π h) :=
  q.persistent.models.plays q.impulse q.wind

lemma placed_smooth (t) : ContDiff ℝ ∞ (placed R π h t) :=
  (q.played.strip.place_good q.persistent.reference.toModel).smooth t

lemma placed_room (t) :
    Function.support (placed R π h t) ⊆ closedBall 0 (R.s.L / 1000) :=
  q.played.strip.place_room q.persistent.reference.toModel t

lemma placed_compact (t) : HasCompactSupport (placed R π h t) :=
  .of_support_subset_isCompact (isCompact_closedBall ..) (q.placed_room t)

lemma curl_smooth (t) : ContDiff ℝ ∞ (curl (placed R π h t)) :=
  contDiff_curl (q.placed_smooth t) (by decide)

lemma curl_compact (t) : HasCompactSupport (curl (placed R π h t)) :=
  hasCompactSupport_diffOp (hf := (q.placed_compact t)) curl_op

lemma same (t) {x} (hx : ‖x‖ ≤ R.s.L / 100) : R.self π h t x = flash R π h t x :=
  add_left_cancel (a := h t x) (q.persistent.models.whole q.played _ _ hx)

section
variable [VJet.Reading]

lemma away (t) : R.outward (R.self π h) t = R.B.outerRead (flash R π h t) :=
  R.B.outerRead_congr fun _ hx => q.same _ (hx.trans q.awayZone)

lemma toward (ht : t ∈ R.B.obs) (c) :
    R.inward (R.self π h) c t = R.B.innerRead c t (flash R π h t) :=
  R.B.innerRead_congr _ _ fun _ hx => q.same _ (q.towardZone _ ht _ hx)

end

variable [KernelTheory]

public lemma smooth (t) : ContDiff ℝ ∞ (flash R π h t) :=
  contDiff_biotSavart (k := ⊤) (q.curl_smooth t) (.inr (q.curl_compact t))

lemma diff (t) : Differentiable ℝ (flash R π h t) :=
  (q.smooth t).differentiable (by simp)

lemma div (t) : coordDivergence (flash R π h t) = 0 :=
  coordDivergence_biotSavart ((q.curl_smooth t).of_le (by decide)) (.inr (q.curl_compact t))

lemma support_curl (t) : Function.support (curl (flash R π h t)) ⊆ R.region t := by
  have hs : coordDivergence (curl (placed R π h t)) = 0 := funext fun _ =>
    coordDivergence_curl ((q.placed_smooth t).contDiffAt.of_le (by decide))
  rw [flash, curl_biotSavart_solenoidal ((q.curl_smooth t).of_le (by decide)) (q.curl_compact t) hs]
  exact q.played.strip.zeta_support q.persistent.reference.toModel t

lemma pot (t) {s : Set R3} (hs : IsOpen s) (clear : ∀ x ∈ R.region t, x ∉ s) :
    IsPotentialOn (flash R π h t) s := by
  intro x hx
  refine ⟨((q.smooth t).of_le (by decide)).contDiffAt, by rw [q.div]; simp, ?_⟩
  filter_upwards [hs.mem_nhds hx] with y hy
  by_contra hw
  exact clear y (q.support_curl t hw) hy

lemma inner (ht : t ∈ R.B.obs) :
    IsPotentialOn (flash R π h t) (ball (R.B.o t) (16 * R.B.aperture)) :=
  q.pot t isOpen_ball fun x hx hb => (q.exterior _ ht x (R.region_sub hx)).not_ge hb.le

lemma outer (ht : t ∈ R.s.I) :
    IsPotentialOn (flash R π h t) {x | R.B.R * R.B.r < ‖x‖} := by
  refine q.pot t (isOpen_lt continuous_const continuous_norm) (fun x hx => ?_)
  exact not_lt_of_ge (q.interior _ ht x (R.region_sub hx)).le

omit q in
lemma superpose (q₁ : Call R π 0) (q₂ : Call R 0 h) (t) :
    flash R π h t = flash R π 0 t + flash R 0 h t := by
  have add := q₁.persistent.models.add q₁.played q₂.played
  rw [add_zero, zero_add] at add
  have eqm : momentum R π h = _ := (q₁.persistent.models.canonical add).symm
  change biotSavart 0 (ChamberPersistence.zeta R.f (momentum R π h) t) = _
  rw [eqm, ChamberPersistence.zeta_add q₁.persistent.reference.toModel
    q₁.played.strip q₂.played.strip, Pi.add_apply]
  exact biotSavart_add (q₁.curl_smooth t).continuous (q₂.curl_smooth t).continuous
    (.inr ⟨q₁.curl_compact _, q₂.curl_compact _⟩)

end Call

theorem Booth.mix [KernelTheory] [VJet.Reading] (g : Booth R)
    (zeroImpulse : ChamberPersistence.Impulse R.c 0)
      (zeroWind : ChamberPersistence.TestWind u.bank R.s 0) : R.Mix where
  split π hp h hv := by
    let q₁ : Call R π 0 := ⟨g, hp, zeroWind⟩
    let q₂ : Call R 0 h := ⟨g, zeroImpulse, hv⟩
    let q : Call R π h := ⟨g, hp, hv⟩
    constructor
    · intro t _
      rw [q.away, q₁.away, q₂.away, q₁.superpose q₂]
      exact R.B.outerRead_add (q₁.diff t).continuous (q₂.diff t).continuous
    · intro t ht c
      rw [q.toward ht, q₁.toward ht, q₂.toward ht, q₁.superpose q₂]
      exact R.B.innerRead_add c t (q₁.diff t) (q₂.diff t)

end

/-!
## Carrying pressure readings out to the model

On a call certified by a forecast, free-space velocity stays with
the forecast; the real experimental readings in turn stay with the
Col ones.

We compare reader normalizations already on the real side (using
exact harmonicity), and transfer the integral readings at the
Cleat apertures.
-/

open PressureFeedback Slot
open VJet (Reader)

section
variable [Scale] {v : AsymptoticVector3 → AsymptoticVector3} {w : RepresentativeSequence VF} {ζ : ℝ}

/-- Matching to a forecast field (at fixed time), including the
qualitative regularity needed to integrate on both sides. -/
public structure Tune (w : RepresentativeSequence VF)
    (v : AsymptoticVector3 → AsymptoticVector3) (ζ : ℝ) : Prop where
  ni : NearlyInternal v
  continuous : Ev i, Continuous (w i)
  near : ∀ {X x}, VRep X x →
    VNear (fun i => w i (X i)) (v x) ζ

lemma Tune.nonneg (h : Tune w v ζ) : 0 ≤ ζ :=
  let ⟨_, _, p⟩ := h.near VRep.zero
  (norm_nonneg _).trans p

lemma Tune.shift (h : Tune w v ζ) {X x} (hx : VRep X x) :
    Tune (fun i y => w i (X i + y)) (fun y => v (x + y)) ζ where
  ni := h.ni.comp ((NearlyInternalOn.const _).add .id) (mapsTo_univ ..)
  continuous := h.continuous.mono fun _ hi => hi.comp (continuous_const.add continuous_id)
  near hy := h.near (hx.add hy)

lemma Tune.scale (h : Tune w v ζ) {A} {a : 𝓡} (ha : Represents A a) :
    Tune (fun i y => w i (A i • y)) (fun y => v (a • y)) ζ where
  ni := h.ni.comp ((NearlyInternalOn.const _).smul .id) (mapsTo_univ ..)
  continuous := h.continuous.mono fun i hi => hi.comp (continuous_id.const_smul (A i))
  near hy := h.near (hy.smul ha)

omit [Scale] in
lemma attenuation [VJet.Reading] (s : VJet.Reader) (d) {v w : VF}
    (hv : Continuous v) (hw : Continuous w) :
    ∃ x : R3, ‖x‖ ≤ 2 ∧
      ‖s.realApply d v - s.realApply d w‖ ≤ VJet.readC d * ‖v x - w x‖ := by
  obtain ⟨x, hx, max⟩ := (isCompact_closedBall (0 : R3) 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num)) (hv.sub hw).norm.continuousOn
  refine ⟨x, mem_closedBall_zero_iff.mp hx, ?_⟩
  cases s
  · rw [VJet.Reader.realApply, ← VJet.fit_sub d hv.continuousOn hw.continuousOn]
    exact VJet.norm_fit_le d fun _ hy => max (closedBall_subset_closedBall (by norm_num) hy)
  · rw [VJet.Reader.realApply, ← VJet.readOut_sub d hv.continuousOn hw.continuousOn]
    exact VJet.norm_readOut_le d fun _ hy => max (mem_closedBall_zero_iff.mpr hy.2)

/-- Transfer through either unit reader. Replace the raw field
by a continuous representative of the Col field; the error is
estimated by a constant times a pointwise error. -/
lemma Tune.apply [HarmFrame] (h : Tune w v ζ) (s : VJet.Reader) (d) :
    ValNear (fun i => s.realApply d (w i)) (s.apply d v) ζ := by
  rcases h.nonneg.eq_or_lt with rfl | hz
  · exact (s.represents_apply d (h.continuous.mono fun _ hi => hi.continuousOn)
      (fun _ _ _ hx => (h.near hx).zero)).valNear le_rfl
  obtain ⟨g, hg, hc⟩ := h.ni.exists_rep_continuous
  let u : RepresentativeSequence VF := fun i x => WithLp.toLp _ (g i x.ofLp)
  have hu (i) : Continuous (u i) := by unfold u; fun_prop
  have read : Represents (fun i => s.realApply d (u i)) (s.apply d v) :=
    s.represents_apply d (.of_forall fun i => (hu i).continuousOn)
      fun _ _ _ hx => hg trivial hx
  obtain ⟨X, hX⟩ := holds_exists.mp (h.continuous.mono fun _ hi => attenuation s d hi (hu _))
  obtain ⟨x, hx⟩ := VRep.of_poly ((PolyGrowth.const (2 : ℝ)).mono
    (hX.mono fun _ hi => hi.1.trans (le_abs_self _)))
  have hu' : VRep (fun i => u i (X i)) (v x) := hg trivial hx
  have hr := Real.exp_log hz
  rw [← hr, ValNear.exp_iff read, ← one_mul (scalePower _)]
  exact (Growth.const (VJet.readC d)).mul_bound
    ((VNear.exp_iff hu').mp (by rw [hr]; exact h.near hx))
    (hX.mono fun _ hi => hi.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))

end

/-! Real change to Cleat reader normalizations -/

section
variable [Params]

def size (u : Index) : ℝ := 2 * u.aperture * u.Rc

variable [KernelTheory] [HarmFrame]
  {u : Index} {R : Rig u} {π : VF} {h : VX.Field} {t : ℝ}

lemma Call.away_size (q : Call R π h) (ht : t ∈ R.s.I) :
    R.outward (R.self π h) t =
      VJet.scaleOut (u.Rc / size u)
        (VJet.Reader.shell.realApply degree (fun x => flash R π h t (size u • x))) := by
  have sd : size u = 2 * R.B.r * R.B.R := rfl
  have hr := Rig.ratio_pos R
  have hc : 0 < R.B.R := u.Rc_pos
  have hm : R.B.R * R.B.r ≤ size u := by rw [sd]; linarith [mul_pos hc hr]
  rw [q.away]
  exact VJet.outAt_scale _ ((mul_pos hc hr).trans_le hm)
    (show size u ≤ R.B.R by
      rw [sd]; exact mul_le_of_le_one_left hc.le (by linarith [q.size.aperture.2]))
    (fun _ hx => q.outer ht _ (lt_of_le_of_lt hm hx))

lemma Call.toward_size (q : Call R π h) (ht : t ∈ R.B.obs) (c) :
    R.inward (R.self π h) c t =
      u.n⁻¹ • VJet.scale (u.rStar / (size u / u.n))
        (VJet.Reader.ball.realApply degree (fun x =>
          flash R π h t (R.B.o t + (size u / u.n) • x))) := by
  have e : size u / u.n = 2 * R.B.aperture := by
    change 2 * u.aperture * u.Rc / u.n = 2 * (u.aperture * u.Rc / u.n)
    rw [mul_assoc, mul_div_assoc]
  have ha := Rig.aperture_pos R
  have fit {r : ℝ} (hr : 0 < r) (hl : r ≤ 16 * R.B.aperture) (c) :=
    VJet.read_rescale degree c hr (fun x hx =>
      q.inner ht x (ball_subset_ball hl hx))
  have mode := fit ha (le_mul_of_one_le_left ha.le (by norm_num)) c
  have ball := fit (mul_pos two_pos ha) (mul_le_mul_of_nonneg_right (by norm_num) ha.le) false
  rw [q.toward ht c, R.B.innerRead_eq, mode, e]
  have seg : R.B.aperture * R.B.r⁻¹ = u.rStar := by
    change u.aperture * u.Rc / u.n * u.aperture⁻¹ = u.Rc / u.n
    rw [mul_div_assoc, mul_comm, inv_mul_cancel_left₀ u.aperture_pos.ne']
  simp only [VJet.read_false] at ball
  rw [VJet.Reader.realApply, ball, VJet.scale_scale, VJet.scale_scale,
    mul_div_cancel₀ _ (mul_pos two_pos ha).ne', seg]
  rfl

end

section
variable [p : Params] [Scale] [Scenery] [Cage.Cloud] [Cache] [Premiere]
variable [Width] [FourierSynthesis.Machine] [ReturnCalibration.Coupon]
  [ReturnCalibration.Coins] [AmbientField.TrajectoryColumnBounds]
variable [Anchor] [Vent] [Opening]
variable [FarApart]
variable {π : RepresentativeSequence VF} {h : RepresentativeSequence VX.Field} {M : Cargo.Stream}

public lemma transfer [KernelTheory] [HarmFrame] [HarmColShift]
    (calls : Ev i, Call (rig i) (π i) (h i))
    {T : RepresentativeSequence ℝ} {t : 𝓡} (ht : Represents T t) (span : Ev i, T i ∈ (rig i).s.I)
    {ζ v}
    (read : Tune (fun i => flash (rig i) (π i) (h i) (T i)) v ζ) :
    ValNear (fun i => (rig i).outward ((rig i).self (π i) (h i)) (T i)) (Repinning.send v) ζ ∧
    ((Ev i, T i ∈ (rig i).B.obs) → ∀ c,
      ValNear (fun i => (rig i).inward ((rig i).self (π i) (h i)) c (T i))
        (Repinning.receive t v) ζ) := by
  have radius : Represents (fun i => size (index i)) Repinning.radius := represents_radius
  have hs := (div_pos Rc_pos (cpowN_pos (p.S 1170))).ne'
  constructor
  · obtain ⟨j, hj, error⟩ := (read.scale radius).apply .shell degree
    refine ⟨Repinning.sendScale j, (VJet.represents_cscaleOut (represents_Rc.div radius hs) hj
      (div_ne_zero Rc_pos.ne' hs)).congr ?_, ?_⟩
    · filter_upwards [calls, span] using fun _ q hi => (q.away_size hi).symm
    · rw [Repinning.send_eq, ← map_sub]
      exact (Repinning.sendScale.le_opNorm_of_le error).trans
        (mul_le_of_le_one_left read.nonneg Repinning.norm_sendScale)
  · intro obs c
    have ap := radius.div represents_n Nscl_pos.ne'
    obtain ⟨j, hj, error⟩ := ((read.shift (represents_pole ht)).scale ap).apply .ball degree
    have scale := VJet.represents_cscale (represents_rStar.div ap (div_ne_zero hs Nscl_pos.ne')) hj
    refine ⟨Repinning.receiveScale j, ((represents_n.inv Nscl_pos.ne').smul scale).congr ?_, ?_⟩
    · filter_upwards [calls, obs] using fun _ q hi => (q.toward_size hi c).symm
    · rw [Repinning.receive_eq, ← map_sub]
      exact (Repinning.receiveScale.le_opNorm_of_le error).trans
        (mul_le_of_le_one_left read.nonneg Repinning.norm_receiveScale)

variable [ImpulseTheory] [NearlyInternal.ColKernelTheory] [VX.Theater] [Relay.Helm] [Geometry]

omit [FarApart] in
lemma align (calls : Ev i, Call (rig i) (π i) (h i))
    {ζ q}
    (forecast : Cargo.Forecast VX.Theater.scene q ζ M)
    (agree : Cargo.Matches Scenery.f (fun i => momentum (rig i) (π i) (h i)) ζ M)
    {T t} (ht : Represents T t) (span : Ev i, T i ∈ (index i).span) :
    Tune (fun i => flash (rig i) (π i) (h i) (T i)) (fun y => Cargo.emit M (t, y)) ζ := by
  have hm : Cargo.Within Scenery.f T t := by
    refine ⟨ht, ?_⟩
    filter_upwards [calls, span] using fun _ c hi => c.period ▸ c.hours hi
  have showtime := Geometry.within hm
  have mr : Regular (fun x => M (t, x)) :=
    forecast.reg.comp ((RegularOn.const _).prod RegularOn.id) (fun _ _ => ⟨showtime, trivial⟩)
  have ms : BoundedSupport (fun x => M (t, x)) := by
    refine ⟨1, fun x hx => ?_⟩
    by_contra h
    obtain ⟨y, hy, rfl⟩ := forecast.support t showtime x h
    exact hx.not_ge (Geometry.active showtime y hy _).1
  let g := fun i => placed (rig i) (π i) (h i) (T i)
  have gs : NearlyInternal.Conv.PolySupport g := by
    refine ⟨p.S 218, calls.mono fun i c => (c.placed_room _).trans
      (closedBall_subset_closedBall ?_)⟩
    change _ ≤ (index i).e 218
    rw [← c.length]
    linarith [c.positive]
  have ga : NearlyInternal.Conv.Approx g (fun x => M (t, x)) ζ := fun hx => agree hm hx
  refine ⟨(NearlyInternal.cLeray_op.reg mr ms).ni, calls.mono (fun _ c => (c.diff _).continuous), ?_⟩
  intro X x hx
  exact NearlyInternal.Conv.cLeray_match mr ms ga gs
    (calls.mono fun _ c => (c.placed_smooth _).of_le (by decide))
    ⟨p.B 940, calls.mono fun _ c y =>
      ((c.persistent.models.controls c.impulse c.wind).zeta _).norm_le (mem_univ y)⟩ hx

end

public theorem resonance [ImpulseTheory] [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmColShift] :
    WStep (FarApart Geometry Awake) (: Readings) := by
  filter_upwards
  intros
  have halls : Ev i, Booth (rig i) := by
    filter_upwards [eventually_funded, Geometry.layout, Awake.persistent]
      using fun _ _ => booth
  constructor
  · filter_upwards [Awake.rates, halls] using fun _ _ g => g.mix .zero .zero
  · intro π h hp hh ζ q M hz forecast agree
    have calls : Ev i, Call (rig i) (π i) (h i) := by
      filter_upwards [halls, hp, hh] using fun _ g a b => ⟨g, a, b⟩
    have widen : ζ ≤ (PressureCalendar.Fee 800)⁻¹ := hz.2.trans (by trop)
    constructor
    · intro T t ht span
      have hs := (calls.and span).mono fun _ hi => hi.1.hours hi.2
      exact (transfer calls ht hs (align calls forecast agree ht span)).1.mono widen
    · intro T t ht obs c
      have span := obs.mono fun _ hi => Rig.obs_span hi
      have hs := (calls.and span).mono fun _ hi => hi.1.hours hi.2
      exact ((transfer calls ht hs (align calls forecast agree ht span)).2 obs c).mono widen

/-!
## Gain at the center

In the recovery of the linear mode by central reading,
the pointwise velocity comparison is not on its own enough.
The viscous vorticity has exponentially small tails in the cavity;
we use an annular kernel and local div-curl estimate to differentiate
the comparison there.

Also actual leakage and through-viscosity pressure comparisons.
-/

section

lemma boxCube {L : ℝ} : perBox L ⊆ cube 0 L := by
  intro x hx j
  simpa [neg_div] using (Ico_subset_Icc_self (hx j))

lemma inCube {L : ℝ} {x : R3} (h : ‖x‖ ≤ L / 2) : x ∈ cube 0 L := by
  intro j
  simpa [← abs_le] using (PiLp.norm_apply_le x j).trans h

variable [Params] {u : Index} {R : Rig u} {t : ℝ}

lemma Booth.remote (g : Booth R) (ht : t ∈ R.B.obs) {x : R3} (hx : x ∉ R.B.layer t) :
    x ∉ R.region t := by
  intro h
  have hm := R.region_sub h
  apply hx
  have hr : 0 < R.B.R := u.Rc_pos
  refine ⟨lt_trans (g.interior _ (g.hours (Rig.obs_span ht)) _ hm) ?_,
    lt_trans ?_ (g.exterior _ ht _ hm)⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left g.size.aperture.2 hr.le) (by linarith)
  · exact mul_lt_mul_of_pos_right (by norm_num) (Rig.aperture_pos _)

end

section
variable [Scale] [p : Params] {i : ℕ}

structure Credit (i : ℕ) : Prop where
  kernel : newtonC ≤ (index i).e 218
  singular : ‖singularC 3 newtonC‖ ≤ (index i).e 218
  read : VJet.readC degree ≤ (index i).e 218

lemma credits : Ev i, Credit i := by
  let h := holds_le_scalePower (p.S_pos 218)
  filter_upwards [h newtonC, h ‖singularC 3 newtonC‖, h (VJet.readC degree)] using
    fun _ a b c => ⟨a, b, c⟩

/-- For one time in one comparison. `w` is the scaled viscous vorticity variation. -/
structure Tone (R : Rig (index i)) (π : VF) (h : VX.Field)
    (t : ℝ) (w : VF) : Prop extends Call R π h, Credit i where
  sol : coordDivergence w = 0
  jet : ∀ x, JetBoundAt 1 1 1 w x ((index i).P 1100)
  tail : t ∈ R.B.obs → ∀ x ∈ cube 0 R.s.L, x ∉ R.B.layer t → ‖w x‖ ≤ ((index i).bank.x 1.1)⁻¹
  gap : ∀ x, ‖x‖ ≤ R.s.L / 100 → ‖biotSavart R.s.L w x -
    flash R π h t x‖ ≤ ((index i).bank.small 980)⁻¹

variable {R : Rig (index i)} {π : VF} {h : VX.Field} {w : VF} {t : ℝ}

section
variable [HarmonicTransfer.FarApart] [Funded i]
variable {l : VX.Loadout} {n : VX.Movie}

lemma leak (g : Booth R) (hn : ChamberPersistence.Captures R.s R.c R.f l n) :
    R.B.Leak n.w ((index i).bank.small 990)⁻¹ ∧ R.B.Leak n.w₁ ((index i).bank.small 990)⁻¹ := by
  have cost : ((index i).bank.x 1.11)⁻¹ ≤ ((index i).bank.small 990)⁻¹ := by bank []
  constructor
  · rintro t ht x ⟨hx, hl⟩
    exact (hn.tails t (g.hours (Rig.obs_span ht)) x (boxCube hx) (g.remote ht hl)).1.trans cost
  · rintro t ht x ⟨hx, hl⟩
    exact (hn.tails t (g.hours (Rig.obs_span ht)) x (boxCube hx) (g.remote ht hl)).2.1.trans cost

lemma tone (g : Booth R) (fee : Credit i) {d q r} (reel : ChamberPersistence.Reel R.s l d n)
    (cap : ChamberPersistence.Captures R.s R.c R.f l n)
      (reads : ChamberPersistence.Reads R.s R.c R.f l q n)
    (hp : ChamberPersistence.Pairs R.c q r π)
      (hh : ChamberPersistence.Target R.s R.c R.f (r • l.A₁) h) (ht : t ∈ (index i).span) :
    Tone R π h t (r • n.w₁ t) := by
  let p : Call R π h := ⟨g, hp.impulse, hh.model⟩
  have time := g.hours ht
  refine ⟨p, fee, ?_, ?_, ?_, ?_⟩
  · rw [coordDivergence_op.const_smul_pi, reel.first.div t time, smul_zero]
  · intro x
    have bc := ((reel.first.reg.slice t time).of_le (by decide)).bc (k := 6) g.positive
    have j := ((bc.everywhere x).weaken (cap.first.vort t time)).const_smul r
    exact (j.order (by decide)).weaken (by bank [hp.1])
  · intro ho x hx hl
    rw [Pi.smul_apply, norm_smul]
    bank [hp.1, (cap.tails t time x hx (g.remote ho hl)).2.1]
  · intro x hx
    rw [← p.same _ hx]
    exact (reads hp hh).induced t time x

end

namespace Tone

variable (q : Tone R π h t w)
include q

lemma regular : ContDiff ℝ 1 w :=
  contDiff_iff_contDiffAt.mpr fun x => (q.jet x).smooth

abbrev err (_q : Tone R π h t w) := biotSavart R.s.L w - flash R π h t

variable [KernelTheory]

lemma reg_vel : ContDiff ℝ 1 (biotSavart R.s.L w) :=
  contDiff_biotSavart (k := 1) q.regular (.inl q.positive)

lemma reg_err : ContDiff ℝ 1 q.err :=
  q.reg_vel.sub ((q.smooth _).of_le (by decide))

lemma sol_err : coordDivergence q.err = 0 := by
  funext x
  rw [err, Pi.sub_def, coordDivergence_op.sub (q.reg_vel.differentiable one_ne_zero _) (q.diff _ _),
    coordDivergence_biotSavart q.regular (.inl q.positive), q.div, sub_self]
  rfl

lemma curl_err (ht : t ∈ R.B.obs) {x} (hx : x ∈ closedBall (R.B.o t) R.B.aperture) :
    curl q.err x = w x - newtonErrorOp R.s.L w x := by
  have hp := q.inner ht x ((closedBall_subset_ball (by linarith [Rig.aperture_pos R])) hx)
  rw [err, Pi.sub_def, curl_op.sub (q.reg_vel.differentiable one_ne_zero _) (q.diff _ _),
    hp.curl_eq.self_of_nhds, sub_zero, curl_biotSavart_pos q.regular q.sol q.positive]
  rfl

omit [KernelTheory] in
lemma zone (ht : t ∈ R.B.obs) {x} (hx : x ∈ closedBall (R.B.o t) R.B.aperture) :
    ‖x‖ ≤ R.s.L / 100 :=
  q.towardZone _ ht _ (by rwa [abs_of_pos (Rig.aperture_pos _)])

variable [HarmonicTransfer.FarApart] [Funded i]

lemma curl_fee (ht : t ∈ R.B.obs) (x) (hx : x ∈ closedBall (R.B.o t) R.B.aperture) :
    ‖curl q.err x‖ ≤ ((index i).bank.x 1)⁻¹ := by
  have hz := q.zone ht hx
  have pos := q.positive
  rw [q.curl_err ht hx]
  have wSmall := q.tail ht x (inCube (by linarith)) (fun bad =>
    (not_lt_of_ge (le_trans (mem_closedBall.mp hx)
      (by linarith [Rig.aperture_pos R] : R.B.aperture ≤ 4 * R.B.aperture))) bad.2)
  have b : R.B.R / 2 < R.s.L / 10 := by rw [q.length]; bank []
  have eSmall := collar_error q.regular.continuous pos
    (show 0 < ((index i).bank.x 1.1)⁻¹ by bank [])
    (fun y hy hy' => q.tail ht y (inCube hy') (fun bad =>
      (b.trans_le hy).not_ge bad.1.le)) (show ‖x‖ ≤ R.s.L / 10 by linarith)
  bank [q.kernel, newtonC_pos, wSmall, eSmall]

lemma curl_lip (ht : t ∈ R.B.obs) (y) (hy : y ∈ closedBall (R.B.o t) R.B.aperture) :
    dist (curl q.err (R.B.o t)) (curl q.err y) ≤ (index i).P 1120 * dist (R.B.o t) y := by
  rw [q.curl_err ht (mem_closedBall_self (Rig.aperture_pos _).le), q.curl_err ht hy,
    dist_eq_norm, dist_eq_norm]
  have j (x) := ((q.jet x).mono le_rfl (by norm_num) le_rfl).sub
    ((newtonErrorOp_jetNorm q.regular.continuous q.positive x 1
      (fun z _ => (q.jet z).norm_le)).shrink
        ((one_le_div newtonC_pos).mpr (q.length.trans_ge q.kernel)))
  refine (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (j x).smooth.differentiableAt one_ne_zero)
    (fun x _ => ((j x).fderiv_le one_pos le_rfl).trans ?_) (mem_univ _) (mem_univ _)
  bank [q.kernel, newtonC_pos]

lemma center (ht : t ∈ R.B.obs) :
    |R.B.aperture| * ‖fderiv ℝ q.err (R.B.o t)‖ ≤ ((index i).bank.small 985)⁻¹ := by
  let r := R.B.aperture / (index i).bank.x 1
  have hr : 0 < r := by unfold r; bank []
  have hra : r ≤ R.B.aperture := by unfold r; bank []
  have he := curl_field_bound q.reg_err q.sol_err hr hra
    (fun x hx => q.gap x (q.zone ht hx)) (q.curl_fee ht)
    (fun y hy => q.curl_lip ht y (closedBall_subset_closedBall hra hy))
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  dsimp only [r]
  rw [div_div_cancel₀ (Rig.aperture_pos R).ne', ExactCash.x, Real.log_exp]
  bank [q.kernel, q.singular, newtonC_pos]

variable [VJet.Reading]

-- The tactic needs the Funded hypothesis.
omit [Funded i] in
lemma upper :
    dist (R.B.outerRead (biotSavart R.s.L w)) (R.outward (R.self π h) t) ≤
      ((index i).bank.small 990)⁻¹ := by
  rw [q.away, dist_eq_norm, ← R.B.outerRead_sub q.reg_vel.continuous (q.diff _).continuous]
  exact (R.B.outerRead_le (fun x hx =>
    q.gap _ (hx.trans q.awayZone))).trans (by bank [q.read, VJet.readC_pos degree])

lemma lower (ht : t ∈ R.B.obs) (c) :
    dist (R.B.innerRead c t (biotSavart R.s.L w)) (R.inward (R.self π h) c t) ≤
      ((index i).bank.small 990)⁻¹ := by
  rw [q.toward ht, dist_eq_norm, ← R.B.innerRead_sub _ _
    (q.reg_vel.differentiable one_ne_zero) (q.diff _)]
  refine (R.B.innerRead_le _ _ (fun x hx =>
    (q.gap _ (q.towardZone _ ht _ hx)).trans (by bank [])) (q.center ht)).trans ?_
  bank [Moments.dial R, q.read, VJet.readC_pos degree]

end Tone

theorem audible [HarmonicTransfer.FarApart] [Funded i] [KernelTheory] [VJet.Reading]
    (g : Booth R) (fee : Credit i) : R.Audible := by
  intro l q d _ _ n reel cap reads
  refine ⟨leak g cap, ?_⟩
  intro r π h hp hh
  exact {
    toward := fun t ht c => (tone g fee reel cap reads hp hh (Rig.obs_span ht)).lower ht c
    away := fun _ ht => (tone g fee reel cap reads hp hh ht).upper
  }

end

public theorem gain [KernelTheory] [HarmFrame] :
    WStep (HarmonicTransfer.FarApart Geometry Awake) (: Auditory) := by
  filter_upwards
  intros
  constructor
  · filter_upwards [eventually_funded, Geometry.layout, Awake.persistent, credits]
    exact fun _ _ g p => audible (booth g p)
  · filter_upwards [Geometry.layout, Moments.readings] using fun _ g m => m _ g

end Read
end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
