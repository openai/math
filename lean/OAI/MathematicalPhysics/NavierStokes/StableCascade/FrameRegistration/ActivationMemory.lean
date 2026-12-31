module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Anchor.Shadow
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Trill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Chart
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Slate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.Analysis.AsymptoticField.MovingDomain.SharpArcs
import OAI.Analysis.AsymptoticField.TimeDuringRest
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.Flow.RoomAPI


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

/-!
## In the band

Opening position for the anchoring path: use one tracer in the
guard band of Paper II (vest). In fact we use this only until handing
off to quite a different tracer. Crucially, for this part of the
construction the tracer and its velocity-gradient propagator are
cheap **including time jets**.
-/

namespace StableCascade.FrameRegistration.Anchor
open Analysis.AsymptoticField Set Metric
open StableCascade Guard BufferedCylinder VJet NominalLaunch
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale] [Params]

omit [Params] in
private lemma jac_zero [HarmCol] (y : AsymptoticVector3) :
    jacobianWithin univ (ceval (d := 2) 0) y = 0 := by
  rw [show ceval (d := 2) 0 = fun _ => 0 from funext (ceval_zero 2)]
  ext; simp [jacobianWithin_apply, dirDerivWithin]

section Vest

variable {a : 𝓡} {u : Program.Wave 2} {f g : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

private def jac (f : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (x : AsymptoticVector3) (t : 𝓡) :=
  jacobianWithin univ (f t) x

variable (vest : VestPair a u f g) {x : AsymptoticVector3} (hx : x ∈ band)

include vest hx in
private lemma jac_before {t : 𝓡} (ht : t ≤ a) : jac f x t = 1 :=
  (jacobianWithin_congr ((vest.before ht).eventuallyEq_of_mem (band_open.mem_nhds hx))).trans
    (jacobianWithin_id x)

include vest in
private lemma chart [HarmCol] (hu : Regular u) :
    CFlowChart (fun t => ceval (u t)) f univ band := by
  refine RegOn.chart ?_ vest.good.reg band_open
    (fun _ h t _ => (vest.ode t h).hasDerivWithinAt)
  have r : RegularOn (fun z : 𝓡 × AsymptoticVector3 => u z.1) (univ ×ˢ univ) :=
    hu.comp RegularOn.id.fst (mapsTo_univ ..)
  exact NearlyInternal.RegOn.ceval r RegularOn.id.snd

include vest hx

private lemma jac_det [HarmCol] (hu : Regular u) (t : 𝓡) :
    (jac f x t).det = 1 := by
  calc
    _ = (jac f x a).det := (chart vest hu).det_eq ordConnected_univ hx
      (fun _ _ => cdiv_ceval ..) trivial trivial
    _ = 1 := by rw [jac_before vest hx le_rfl, Matrix.det_one]

private lemma jac_rate [HarmCol] (hu : Regular u) (t : 𝓡) :
    dirDerivWithin univ 1 (jac f x) t =
      jacobianWithin univ (ceval (u t)) (f t x) * jac f x t :=
  ((chart vest hu).jacobianWithin_deriv ordConnected_univ hx trivial).derivWithin
    uniqueDiffWithinAt_univ

private lemma path_regular : Regular (fun t => f t x) :=
  vest.good.reg.comp (RegularOn.id.prod (.const x)) (fun _ _ => ⟨trivial, hx⟩)

private lemma jac_regular : Regular (jac f x) :=
  (vest.good.reg.jacobianWithin_slice (isOpen_univ.prod band_open)).comp
    (RegularOn.id.prod (.const x)) (fun _ _ => ⟨trivial, hx⟩)

variable [FarApart]

omit vest hx [FarApart] in
private lemma slot :
    MapsTo (fun v : 𝓡 => (v, (0 : AsymptoticVector3))) {v | ‖v‖ ≤ bandRate⁻¹}
      (closedBall 0 bandRate⁻¹) := by
  intro v (h : ‖v‖ ≤ _)
  simpa [Prod.norm_def] using h

private lemma jac_bound (t : 𝓡) :
    JetBound cheap (jac f x) t (bandRate ^ 2) := by
  have j := (vest.good.jet t hx).jacobianWithin_slice (r := bandRate⁻¹) (by tfast)
    (fun y hy => by simp [Prod.norm_def, hy])
  exact ((j.left slot).mono (by simp [sq])).mono_ball (by tfast)

private lemma path_bound (t : 𝓡) :
    JetBound cheap (fun t => f t x) t ‖rm‖ := by
  exact (((vest.good.jet t hx).left slot).toOffset.narrow (by tfast) (by tfast) (by tfast)).cjet
    ((le_of_eq (vest.good.maps t hx)).trans (by tfast))

end Vest

private def step (a b : 𝓡) := cramp a (b - a)

section
omit [Params]
variable {a b t : 𝓡}

private lemma step_off (h : a < b) (ht : t ≤ a) : step a b t = 0 :=
  cramp.left (sub_pos.mpr h) ht

private lemma step_on (h : a < b) (ht : b ≤ t) : step a b t = 1 :=
  cramp.right (sub_pos.mpr h) (by simpa)

private lemma step_regular (a b) : Regular (step a b) := cramp.reg _ _

end

/-- First cut onto the guard band, after the beacon. -/
private def rise := step 0.12 0.13

private lemma rise_bound [FarApart] (t) : JetBound cheap rise t 1 := by
  apply cramp.jetNorm
  rw [show (0.13 : 𝓡) - 0.12 = 1 / 100 by norm_num]
  tfast

omit [Params] in
private lemma rise_zero {t : 𝓡} (ht : t ≤ 0.12) : rise t = 0 :=
  step_off (by norm_num) ht

omit [Params] in
private lemma rise_one {t : 𝓡} (ht : 0.13 ≤ t) : rise t = 1 :=
  step_on (by norm_num) ht

variable [FarApart] [Day] [NominalLaunch.Main] [Signal] [MainReady] [SignalOK]

omit [FarApart] in
private lemma ideal_regular : Regular ideal :=
  MainReady.active.reg.add (SignalOK.head.reg.add SignalOK.tail.reg)

private lemma ideal_jet (t) : JetBound cheap ideal t (TwoRegionControl.e 207) := by
  have m := MainReady.active.weaken (show TwoRegionControl.e 210 ≤ TwoRegionControl.e 207 by tfast)
  have q : TwoRegionControl.e 211 ≤ TwoRegionControl.e 207 := by tfast
  refine (((m.jet t).add (((SignalOK.before.weaken q).jet t).add
    ((SignalOK.after.weaken q).jet t))).mono (by simp)).mono_set ?_
  exact fun _ h => mem_closedBall_zero_iff.mpr h

variable (link : Signal.launch = Day.launch)

include link in
/-- On the reset dwell, an anchor handoff is particularly easy. -/
private lemma ideal_off {t : 𝓡} (ht : t ∈ Icc (0.30 - gap) 0.30) :
    ideal t = 0 := by
  rw [ideal, Pi.add_apply, MainReady.active.after,
    SignalOK.total_eq_before (ht.2.trans TwoRegionControl.watch.reset_back.le),
    SignalOK.before.after ht.1, add_zero]
  rw [← link]
  exact SignalOK.launch_lt.le.trans ht.1

variable [Insignia] [Embossed]

omit [FarApart] [MainReady] [Day] in
private lemma ideal_before {t : 𝓡} (ht : t ∈ dawn) (h : t ≤ 0.13) :
    ideal t = Insignia.pulse t :=
  ideal_eq_insignia ⟨le_trans (by norm_num [TwoRegionControl.tTurn]) ht.1, h⟩

variable [Insignia.Ready] [Beacon] [BeaconRegistration.Trill] [HarmCol]

omit [FarApart] [MainReady] [Day] in
/-- The generator on the selected position agrees with the one in
the band calculation; with insignia removed in that calculation. -/
private lemma generator {t : 𝓡} (ht : t ∈ dawn) (y : AsymptoticVector3) :
    jacobianWithin univ (ceval (ideal t)) (rise t • y) =
    jacobianWithin univ (ceval ((ideal - Insignia.pulse) t)) y := by
  rw [Pi.sub_apply]
  rcases le_total t 0.12 with h | h
  · rw [ideal_before ht (h.trans (by norm_num)), rise_zero h, zero_smul,
      sub_self, BeaconRegistration.Trill.dark, jac_zero]
  rw [Insignia.Ready.active.after h, sub_zero]
  rcases le_total t 0.13 with h' | h'
  · rw [ideal_before ht h', Insignia.Ready.active.after h, jac_zero, jac_zero]
  rw [rise_one h', one_smul]

end StableCascade.FrameRegistration.Anchor

/-!
## The anchor handoff

During the reset dwell both sides of our anchoring strategy have low
rate. This permits exact use of the pressure-law anchor after handoff
while retaining low time fees through the observation windows, and
in particular a single low time-rate ideal shadow for all the early
testing.
-/

namespace StableCascade.FrameRegistration.Anchor
open Analysis.AsymptoticField Set Filter
open StableCascade PressureFeedback PressureLaw LocalProgram.Clock
open scoped FastCol Topology

variable [Scale]

section
variable {a b : 𝓡}

/-- Extend the late path regularly; no need to price the extension. -/
private lemma extension {f : 𝓡 → AsymptoticVector3} (hf : RegularOn f (Icc a b)) (hb : RegularAt f b)
    {c : 𝓡} (hac : a < c) (hcb : c ≤ b) :
    ∃ g, Regular g ∧ ∀ t ∈ Icc c b, g =ᶠ[𝓝 t] f := by
  obtain ⟨r, hr, h⟩ := hf.widen_right hb
  obtain ⟨l, _, hl⟩ := exists_between hac
  obtain ⟨x, hx, hxl⟩ := exists_between ‹a < l›
  obtain ⟨u, hu, _⟩ := exists_between hr
  obtain ⟨y, huy, hy⟩ := exists_between ‹u < r›
  have xy : x ≤ y := le_of_lt (hxl.trans (hl.trans (hcb.trans_lt (hu.trans huy))))
  refine ⟨_, h.comp (cclip.reg x l u y) (fun t _ => Icc_subset_Ioo hx hy
    (cclip.mem hxl huy xy t)), fun t ht => ?_⟩
  filter_upwards [Icc_mem_nhds (hl.trans_le ht.1) (ht.2.trans_lt hu)]
  exact fun _ hv => congrArg f (cclip.fix hxl huy hv)

end

variable [pr : Params] [FarApart]

private lemma in_band : 0.30 - BufferedCylinder.gap < hand (-12) := by
  have : 12 * margin < BufferedCylinder.gap := lt_of_not_ge fun h =>
    not_le_of_gt (by tfast) (norm_mono BufferedCylinder.gap_pos.le h)
  rw [hand, neg_mul, ← sub_eq_add_neg]
  exact sub_lt_sub_left this _

omit [FarApart] in
private lemma dawn_hands : 0.12 < hand (-12) :=
  lt_trans (by norm_num) (hand_bounds (by rw [norm_neg, norm_ofNat_col])).1

omit [FarApart] in
private lemma finish_le : hand 32 ≤ finish :=
  (hand_lt_finish (by rw [norm_ofNat_col])).le

private lemma step_jet {a b t : 𝓡} (h : b - a = 1) :
    JetBound cheap (step (hand a) (hand b)) t 1 := by
  apply cramp.jetNorm
  rw [hand_sub, h, one_mul]
  tfast

variable [LocalProgram.Clock]

/-- Strategy: `left` suffices to keep the ideal propagator;
`right` suffices to receive the late bills, stability and pressure analysis. -/
private structure Takeover (early q : 𝓡 → AsymptoticVector3) : Prop where
  reg : Regular q
  left : EqOn q early (Iic (hand (-12)))
  right : ∀ t ∈ PressureLaw.span, q =ᶠ[𝓝 t] parcel
  low : ∀ t, t ≤ hand 32 → JetBound cheap q t ‖rm‖

open PressureFeedback.LocalProgram (Late)
variable [Material.Farm] [ReferenceMotion.Plate] [LocalProgram.Late]

private lemma takeover {early : 𝓡 → AsymptoticVector3} (he : Regular early)
    (hj : ∀ t, JetBound cheap early t ‖rm‖) :
    ∃ q, Takeover early q := by
  obtain ⟨g, hg, h⟩ := extension Late.reg
    (Late.standard finish
      ⟨(hand_mono (by norm_num)).trans finish_le, le_rfl⟩).reg
    (hand_strictMono (show (-14 : 𝓡) < -12 by norm_num))
    ((hand_mono (by norm_num)).trans finish_le)
  let mix := step (hand (-11)) (hand (-10))
  let q t := early t + mix t • (g t - early t)
  have h₁ : hand (-12) < hand (-11) := hand_strictMono (by norm_num)
  have h₂ : hand (-11) < hand (-10) := hand_strictMono (by norm_num)
  have h₃ : hand (-10) < start := hand_strictMono (by norm_num)
  have first {t} (ht : t ≤ hand (-11)) : q t = early t := by
    simp [q, mix, step_off h₂ ht]
  refine ⟨q, he.add ((step_regular _ _).smul (hg.sub he)),
    fun t ht => first ((mem_Iic.mp ht).trans h₁.le),
    fun t ht => ?_, fun t ht => ?_⟩
  · have hl := h₃.trans_le ht.1
    filter_upwards [h t ⟨(h₁.trans (h₂.trans hl)).le, ht.2⟩, le_mem_nhds hl] with s hs hle
    simp [q, mix, step_on h₂ hle, hs]
  · rcases lt_or_ge t (hand (-11)) with hl | hl
    · apply (hj t).congr
      filter_upwards [ge_mem_nhds hl] using fun _ => first
    have sh : t ∈ LocalProgram.strip := ⟨(hand_mono (by norm_num)).trans hl, ht.trans finish_le⟩
    have gj : JetBound cheap g t ‖rm‖ :=
      (((Late.low _ sh ht).mono (by tfast)).mono_ball (by tfast)).congr
        (h t ⟨h₁.le.trans hl, sh.2⟩)
    have j : JetBound cheap mix t 1 := step_jet (by norm_num)
    exact ((hj t).add (j.smul (gj.sub (hj t)))).mono (by simp)

section

variable {early q : 𝓡 → AsymptoticVector3}

private lemma Takeover.billing (h : Takeover early q) (t) (ht : t ∈ strip) :
    JetBound {v | ‖v‖ ≤ Ports.reach t / stepFee 540} q t ‖rm‖ ∧
    ‖dirDerivWithin univ 1 q t‖ ≤ stepFee 540 := by
  rw [strip] at ht
  rcases le_or_gt t (hand 32) with ht' | ht'
  · have hc := Ports.reach_le_one (Ports.Icc_subset_hours
      ⟨le_trans (by norm_num) ht.1, ht.2⟩)
    constructor
    · exact (h.low t ht').mono_ball
        ((div_le_div_of_nonneg_right hc (by tfast)).trans (by tfast))
    · exact ((h.low t ht').dirDerivWithin_of_width 1 (r := (TwoRegionControl.e 207)⁻¹)
        (by tfast) (fun _ hx => by simpa [cheap] using hx.le)).norm.trans (by tfast)
  · have hg : t ∈ LocalProgram.strip := ⟨(hand_mono (by norm_num)).trans ht'.le, ht.2⟩
    have e := h.right t ⟨(hand_mono (by norm_num)).trans ht'.le, ht.2⟩
    refine ⟨((Late.standard _ hg).congr e).mono (by tfast), ?_⟩
    rw [dirDerivWithin_congr_near e]
    exact Late.slope _ hg

/-- For globally cheap extension, cut off right after dawn. -/
private def cutoff (q : 𝓡 → AsymptoticVector3) (t) :=
  (1 - step (hand 0) (hand 1) t) • q t

omit [Material.Farm] [ReferenceMotion.Plate] [LocalProgram.Late] in
private lemma Takeover.prudent (h : Takeover early q) :
    Regular (cutoff q) ∧ EqOn q (cutoff q) dawn ∧
    ∀ t, JetBound cheap (cutoff q) t ‖rm‖ := by
  refine ⟨((RegularOn.const 1).sub (step_regular _ _)).smul h.reg, fun t ht => ?_, fun t => ?_⟩
  · rw [cutoff, step_off (hand_strictMono (by norm_num)) (hand_zero.symm ▸ ht.2),
      sub_zero, one_smul]
  rcases le_or_gt t (hand 1) with ht | ht
  · refine (((JetBound.const (1 : 𝓡)).sub (step_jet (by norm_num))).smul
      (h.low t (ht.trans (hand_mono (by norm_num))))).mono ?_
    simp
  · refine ((JetBound.const (0 : AsymptoticVector3)).mono
      (by rw [norm_zero]; exact norm_nonneg _)).congr ?_
    filter_upwards [le_mem_nhds ht] with u hu
    rw [cutoff, step_on (hand_strictMono (by norm_num)) hu, sub_self, zero_smul]

end

section

variable [Anchor] {early : 𝓡 → AsymptoticVector3}

private lemma Takeover.afford (h : Takeover early p)
    (cut : Anchor.low = cutoff p) (dark : EqOn early 0 (Icc 0.102 0.12)) :
    Afford where
  regular_p := h.reg
  velocity t ht := (h.billing _ ht).2
  jet_p := by
    refine ⟨Ports.horizon / stepFee 540, div_pos Ports.horizon_pos (by tfast),
      fun t ht => (h.billing _ ht).1.mono_ball (max_le ?_ ?_)⟩
    · exact div_le_div_of_nonneg_right (Ports.horizon_le_reach _) (by tfast)
    rw [norm_sub_rev]
    exact div_le_div_of_nonneg_right (Ports.norm_sub_le_reach _) (by tfast)
  width t ht := (h.billing t ht).1.norm.trans (by tfast)
  dark := fun _ ht => (h.left (ht.2.trans dawn_hands.le)).trans (dark ht)
  agrees := cut.symm ▸ h.prudent.2.1
  reg := cut.symm ▸ h.prudent.1
  jet := cut.symm ▸ h.prudent.2.2

end

open Guard NominalLaunch
open scoped Matrix Matrix.Norms.Elementwise
wvariable MainVest MainReady BufferedCylinder.AppointmentOK
  BufferedCylinder.SignalOK Insignia.Ready Embossed BeaconRegistration.Trill

private theorem stitch [HarmCol] :
    ∃ _ : Anchor, ∃ (_ : Afford) (_ : PressureCalendar.Anchored), Foreshadow := by
  obtain ⟨f, g, v, _⟩ := MainVest.vest
  have point : ∃ x, x ∈ band := by
    use Pi.single 0 bandRadius
    change ‖_‖ = _
    rw [Pi.norm_single, norm_bandRadius]
  obtain ⟨x, hx⟩ := point
  let early t := rise t • f t x
  obtain ⟨q, h⟩ := takeover (early := early)
    ((step_regular _ _).smul (path_regular v hx))
    (fun t => ((rise_bound t).smul (path_bound v hx t)).mono (by simp))
  let a : Anchor := ⟨q, cutoff q⟩
  change Takeover early p at h
  refine ⟨a, h.afford rfl ?_, ⟨fun t ht =>
      (h.right t ht).self_of_nhds.symm⟩, ?_, ideal_regular, ideal_jet⟩
  · intro t ht
    simp [early, rise_zero ht.2]
  have hu := ideal_regular.sub Insignia.Ready.active.reg
  refine ⟨jac f x, fun t => (jac f x t).adjugate, jac_regular v hx, (jac_regular v hx).adjugate,
    fun t => (jac_bound v hx t).mono (by tfast),
    fun t => (jac_bound v hx t).adjugate.mono (by tfast), ?_, ?_, ?_⟩
  · intro t
    rw [Matrix.mul_adjugate, jac_det v hx hu, one_smul]
  · intro t ht
    exact jac_before v hx (ht.2.trans (by norm_num))
  · intro t ht
    rw [jac_rate v hx hu, ← generator ht]
    rcases le_total t (hand (-12)) with hr | hr
    · rw [h.left hr]
    · rw [ideal_off BufferedCylinder.AppointmentOK.launch
        ⟨in_band.le.trans hr, ht.2⟩, jac_zero, jac_zero]

end StableCascade.FrameRegistration.Anchor

namespace StableCascade.FrameRegistration
open PressureFeedback StableCascade BufferedCylinder

public theorem seat [HarmCol] :
    WStep (FarApart NominalLaunch.MainVest NominalLaunch.MainReady NominalLaunch.Insignia.Ready
        NominalLaunch.Embossed BeaconRegistration.Trill AppointmentOK SignalOK LocalProgram.Late)
      (Anchor Anchor.Afford
        PressureCalendar.Anchored : Anchor.Foreshadow) := by
  filter_upwards
  intros
  exact Anchor.stitch

end StableCascade.FrameRegistration

/-!
## Stability at the registration anchor

* Through reset, the ideal velocity gradient has cheap fundamental
  matrix; the score tracks at narrow resolution (enough to see the
  anchor). Thus perturbation works there.
* From reset on, use the Paper III reserve for the final nominal jet
  (allow perturbations before paying for the entire suffix).
* Join.
-/

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField Set StableCascade PressureFeedback
open Anchor VJet View
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

private lemma dawn_strip : dawn ⊆ strip :=
  Icc_subset_Icc_right ((show (0.30 : 𝓡) ≤ 1 by norm_num).trans Age.C.good.one_lt_last.le)

variable [pr : Params] [FarApart]

section Dawn

variable [HarmCol]
  [Anchor] [Afford] [NominalLaunch.Main] [BufferedCylinder.Signal] [Foreshadow]

private abbrev early := clin (fun t => ceval (NominalLaunch.ideal t)) p

private lemma stable_ideal {a b} (w : uIcc a b ⊆ dawn) :
    LinStable early a b (stepFee 530) := by
  obtain ⟨F, G, g⟩ := Foreshadow.shadow
  have traj x : CTraj early (fun t => F t *ᵥ x) (uIcc a b) := by
    refine ⟨(g.left.ni.mono (subset_univ _)).mulVec (.const x), fun t ht => ?_⟩
    have h : HasDerivWithinAt F (dirDerivWithin univ 1 F t) (uIcc a b) t :=
      (g.left.diff t trivial).hasDerivWithinAt.mono (subset_univ _)
    have e := hasDerivWithinAt_cmulVec h (hasDerivWithinAt_const t (uIcc a b) x)
    rw [early, clin_apply, Matrix.mulVec_mulVec, ← g.ode _ (w ht)]
    simpa using e
  refine (linStable_of_matrix_mul (A := early) ?_ (fun _ _ => ⟨_, rfl⟩) traj (fun t _ => g.inv t)
    (fun t _ => (g.left_jet t).norm) (fun t _ => (g.right_jet t).norm)).weaken (by tfast)
  have k := (regular_jacobianWithin_ceval 2).ni.comp
    ((Foreshadow.reg.ni.mono (subset_univ _)).prod (Afford.ni.mono (w.trans dawn_strip)))
    (mapsTo_univ ..)
  unfold Function.uncurry early
  simp_rw [clin_apply]
  exact (k.comp NearlyInternalOn.id.fst (fun _ h => h.1)).mulVec NearlyInternalOn.id.snd

variable [Score] [BeaconRegistration.Tone] [HarmColShift]

omit [Foreshadow] in
/-- On the dawn the actual gradient follows the shadow. -/
private lemma jac_dawn {u : 𝓡 → FieldsAt} (tr : Score.H.Traces u stamp)
    {t} (ht : t ∈ dawn) :
    ‖jacobianWithin univ (evalWide (u t)) (p t) -
      jacobianWithin univ (ceval (NominalLaunch.ideal t)) (p t)‖ ≤ (stepFee 1005)⁻¹ := by
  have hp : ‖p t‖ ≤ ‖rm‖ := by rw [Afford.agrees ht]; exact (Afford.jet t).norm
  refine (BeaconRegistration.narrow_error _ _ hp).trans ?_
  obtain ⟨r, h, rfl⟩ := on_stamp (dawn_strip ht)
  rw [← tr _ h]
  exact BeaconRegistration.Tone.tone _ ⟨moderate h, ht⟩

private lemma stable_dawn {u : 𝓡 → FieldsAt} (tr : Score.H.Traces u stamp)
    (hu : NearlyInternalOn u strip) {a b} (w : uIcc a b ⊆ dawn) :
    LinStable (clin (fun t => evalWide (u t)) p) a b (stepFee 530) := by
  have i := w.trans dawn_strip
  refine (stable_ideal w).perturb (ε := (stepFee 1005)⁻¹)
    (by tfast) ?_ ?_ (fun _ _ => ⟨_, rfl⟩) ?_
  · unfold LinStable.gain
    trop [strip_norm (i left_mem_uIcc), strip_norm (i right_mem_uIcc)]
  · have k := jac_ni hu Afford.ni
    unfold Function.uncurry
    simp_rw [clin_apply]
    exact (k.comp NearlyInternalOn.id.fst (fun _ h => i h.1)).mulVec NearlyInternalOn.id.snd
  · intro t ht x
    rw [early, clin_apply, clin_apply, ← Matrix.sub_mulVec]
    exact (norm_mulVec_le ..).trans
      (mul_le_mul_of_nonneg_right (jac_dawn tr (w ht)) (norm_nonneg _))

end Dawn

private abbrev day := Icc (0.30 : 𝓡) Age.C.last

omit pr [FarApart] in
private lemma day_strip : day ⊆ strip := Icc_subset_Icc_left (by norm_num)

omit [FarApart] in
private lemma hours : strip ⊆ Ports.hours := by
  rw [strip]
  exact (Icc_subset_Icc_left (by norm_num)).trans Ports.Icc_subset_hours

section Suffix

open ReferenceMotion Cadence PressureLaw

omit [FarApart] in
private lemma day_strips : day ⊆ span ∩ LocalProgram.strip := by
  rw [day, ← hand_zero]
  exact subset_inter (Icc_subset_Icc_left (hand_mono (by norm_num)))
    (Icc_subset_Icc_left (hand_mono (by norm_num)))

wvariable Plate.Reserve Days GridOK BufferedCylinder.Dates
  LocalProgram.Late PressureCalendar.Anchored Afford

private lemma stable_day {u : 𝓡 → FieldsAt} (hu : NearlyInternalOn u strip)
    (paid : ∀ t ∈ strip, ‖u t - Repinning.Base.regular t‖ ≤ Real.exp (-pr.B 301))
    {a b} (w : uIcc a b ⊆ day) :
    LinStable (clin (fun t => evalWide (u t)) p) a b (stepFee 530) := by
  obtain ⟨x, hx, near⟩ := LocalProgram.Late.shadow
  have hi : nodeH ≤ t1.m := GridOK.h.lt.le
  have sub := w.trans day_strip
  refine (Plate.Reserve.stable GridOK.h.pos.ne' hi ?_ (Afford.ni.mono sub) (hu.mono sub)
    x (yard_band (by norm_num) hx) ?_ (fun _ h => Or.inr (paid _ (sub h)))).weaken ?_
  · intro t ht
    have e : t1.gate nodeH = 0.30 := BufferedCylinder.Dates.gate_mark
    exact (Days.card hi).common_after (hours (sub ht)) (e.trans_le (w ht).1)
  · intro t ht
    obtain ⟨h, h'⟩ := day_strips (w ht)
    rw [← PressureCalendar.Anchored.placed _ h]
    exact (near _ h').trans (by tfast)
  · unfold toll
    trop [GridOK.h.lo, GridOK.h.hi]

end Suffix

section

open ReturnCalibration

wvariable Voucher HomeReady

private lemma paid (t) (ht : t ∈ strip) :
    ‖Home.address.1.H t - Repinning.Base.regular t‖ ≤ Real.exp (-pr.B 301) := by
  have l : ‖Coupon.ideal.h t‖ ≤ (tier 302)⁻¹ :=
    Voucher.resident.cheap.bill.h.val.bound (hours ht)
  have r : ‖Home.address.1.h t - Coupon.ideal.h t‖ ≤ error 971 :=
    HomeReady.ready.pack.price.h.val.bound (hours ht)
  rw [Repinning.Pack.H, Pi.add_apply, add_sub_cancel_left]
  trop [l, r]

end

private lemma whole {A : 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (hd : ∀ {a b}, uIcc a b ⊆ dawn → LinStable A a b (stepFee 530))
    (hj : ∀ {a b}, uIcc a b ⊆ day → LinStable A a b (stepFee 530)) :
    ∀ s ∈ strip, ∀ t ∈ strip, LinStable A s t (stepFee 540) := by
  intro s hs t ht
  have i := ordConnected_Icc.uIcc_subset hs ht
  exact (LinStable.split 0.30 (by tfast) (by tfast)
    (fun h k => hd fun _ hx => ⟨(i (h hx)).1, k hx⟩)
    (fun h k => hj fun _ hx => ⟨k hx, (i (h hx)).2⟩)).weaken (by tfast)

end StableCascade.FrameRegistration

namespace StableCascade.FrameRegistration

open Analysis.AsymptoticField StableCascade PressureFeedback ReturnCalibration
open scoped FastCol

public theorem secure [HarmCol] [HarmColShift] :
    WStep (FarApart Voucher HomeReady Slate Script
        Cadence.GridOK BufferedCylinder.Dates ReferenceMotion.Days
          ReferenceMotion.Plate.Reserve LocalProgram.Late
        PressureCalendar.Anchored Anchor.Foreshadow Anchor.Afford BeaconRegistration.Tone)
      (: Score.Safe) := by
  filter_upwards
  intros
  let u := Home.address.1.H
  have tr : Score.H.Traces u stamp := fun _ ht => (Script.reads (View.stamp_life ht)).1
  have h := (Slate.h HomeReady.ready.pack).hist
  have hu : NearlyInternalOn u strip := h.val.ni.mono hours
  refine ⟨u, deriv u, tr, ?_, hu, h.dot.ni.mono hours, ?_⟩
  · exact fun _ ht => (Script.reads (View.stamp_life ht)).2.2.1
  · exact whole (fun {_ _} => stable_dawn tr hu) (fun {_ _} => stable_day hu paid)

end StableCascade.FrameRegistration

end

end OAI.MathematicalPhysics.NavierStokes
