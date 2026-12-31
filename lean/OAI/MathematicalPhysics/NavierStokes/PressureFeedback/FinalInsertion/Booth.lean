module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Octave
public import OAI.Analysis.PotentialTheory.BiotSavart.NearlyInternal.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.Harmonic.SolidHarmonic.Frame
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Reference
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.Tangent
import OAI.Analysis.AsymptoticField.InducedField
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch.LateAperturesAndDepthGauges
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Step
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Glass
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Rates
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint


open OAI.Analysis.AsymptoticField AnalyticBall
open AnalyticDisc SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open scoped FastCol

open Cadence PortEnvironment
open Motor (opU zeroU)

/-!
## The wind on a picture roll

Joint regularity is readily available, and convenient as we are
going to differentiate, including the aperture readings, at
fixed physical probes.

* Joint regularity of pulses on regular runs.
* Hence of the induced physical velocity, using time and the
  amplitude jointly as auxiliary variables in the current kernel.
* Deployment wind by multiplication by the smooth shutter on
  each footprint. Glue, including shutdown before launch. No
  differentiation through a rollout is needed.

Here and in deployment pricing `Picture.source` uses phase offset
zero.
-/

section

open MovingDomain SupplementaryPaths VV LaunchLabels
open BufferedCylinder (Day Hall)
open Ports (hours)

variable [Scale]

abbrev disc : Set 𝓡 := {z | ‖z‖ < 1}

theorem joint [NearlyInternal.ColKernelTheory] {U : Set 𝓡} {Ω K τ g Y}
    {P : 𝓡 → AsymptoticVector3 → 𝓡} {H : 𝓡 → 𝓡 → AsymptoticVector3 → AsymptoticVector3}
    (h : ∀ z, ‖z‖ < 1 → SupplementaryPaths.LaunchedMotion U Ω K τ g (P z) (Y z) (H z) 0)
    (py : Motor.Pulse (U ×ˢ Ω) Y) :
    RegularOn (fun q => aura Ω (Y q.1) q.2.1 q.2.2) (disc ×ˢ (U ×ˢ univ)) := by
  have a := h 0 zeroU
  have inlay := Inlage.prod (opU.prod a.time) a.op a.inset
  let pos (q : (𝓡 × 𝓡) × AsymptoticVector3) := Y q.1.1 (q.1.2, q.2)
  let vel (q : (𝓡 × 𝓡) × AsymptoticVector3) := MovingDomain.dot (Y q.1.1) (q.1.2, q.2)
  have cur : MovingDomain.Current ((disc ×ˢ U) ×ˢ Ω) ((disc ×ˢ U) ×ˢ K) pos vel
      (fun q => H q.1.1 q.1.2 (pos q)) := by
    have y := py.joint (a.time.prod a.op) (fun z hz => (h z hz).euler.move.reg)
    have assoc {f : 𝓡 → 𝓡 × AsymptoticVector3 → AsymptoticVector3} (j : Motor.Joint (U ×ˢ Ω) f) :
        RegularOn (fun q => f q.1.1 (q.1.2, q.2)) ((disc ×ˢ U) ×ˢ Ω) :=
      j.reg.comp (S := (disc ×ˢ U) ×ˢ Ω)
        (f := fun q => (q.1.1, q.1.2, q.2)) (by fun_prop)
        (fun _ m => ⟨m.1.1, m.1.2, m.2⟩)
    refine Current.of_velocity_on inlay.op (assoc y) (assoc y.dotted) inlay.sub ?_
    rintro ⟨z, t⟩ ⟨_, m, -⟩
    rw [MovingDomain.fibre_prod_of_mem m, MovingDomain.fibre_prod_of_mem m]
    exact (h z m.1).euler.velocity_prod m.2
  refine ((cur.reg_glow inlay).comp (f := fun q => ((q.1, q.2.1), q.2.2))
    (by fun_prop) (fun _ m => ⟨⟨m.1, m.2.1⟩, trivial⟩)).congr ?_
  intro q m
  have k : (q.1, q.2.1) ∈ disc ×ˢ U := ⟨m.1, m.2.1⟩
  beta_reduce
  rw [MovingDomain.glow, MovingDomain.fibre_prod_of_mem k]
  rfl

variable [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]

/-! ### Regularity of wind as a whole -/

abbrev preview := Iio t2.launch

theorem cover [GridOK] [Calendar] [Routes] {t} (a : t ∈ hours) :
    t ∈ preview ∨ ∃ i, i ≤ nodeV ∧ t ∈ route.patch 0 i := by
  rcases lt_or_ge t t2.launch with b | b
  · exact .inl b
  have r : route.OK _ _ := Launch.K.roll_ok
  rw [← r.laws.start_zero] at b
  obtain ⟨_, j, k⟩ := r.select_spec (Nat.zero_le _) ⟨a, subset_thicken (Real.exp_pos _) b⟩
  exact .inr ⟨_, j, k⟩

theorem Picture.disabled [Stage] [Material.Farm] [HarmonicTransfer.FarApart]
    (a : Picture) {t} (m : t ∈ preview) : a.source t = 0 := by
  have k : light₂ 0 t = 0 := by
    by_contra h
    exact (mem_Iio.mp m).not_ge
      ((le_add_of_nonneg_right lag_pos.le).trans (lighting₂.deploy_after h).le)
  rw [source, k, zero_smul]

section

open Repinning TwoRegionControl

/-- A regular wind, including at startup. -/
structure Breeze (b : Wind) : Prop where
  reg : RegularOn (Function.uncurry b) (hours ×ˢ univ)
  before {t} : t ∈ preview → b t = 0

/-- Joint regularity; startup with amplitude. -/
structure Breezes (b : 𝓡 → Wind) : Prop
    extends Motor.Joint (hours ×ˢ univ) (fun z => Function.uncurry (b z)) where
  before (z) {t} : t ∈ preview → b z t = 0

theorem Breeze.smul {b} (h : Breeze b) (r : 𝓡) : Breeze (r • b) :=
  ⟨(RegularOn.const _).smul h.reg, fun m => by rw [Pi.smul_apply, h.before m, smul_zero]⟩

theorem Breeze.visible {b} (h : Breeze b) : Visible b :=
  .of_regular fun t m => h.reg.comp (f := Prod.mk t) ((RegularOn.const t).prod RegularOn.id)
    (fun _ _ => ⟨m, trivial⟩)

/-- The derivative wind; estimates are magnified `gust`s. -/
abbrev gust (b : 𝓡 → Wind) : Wind :=
  Function.curry (Motor.change (fun z => Function.uncurry (b z)))

theorem Breezes.zero {b} (h : Breezes b) : Breeze (b 0) :=
  ⟨h.reg.comp (f := Prod.mk 0) ((RegularOn.const 0).prod RegularOn.id)
    (fun _ m => ⟨zeroU, m⟩), h.before 0⟩

theorem Breezes.gust {b} (h : Breezes b) : Breeze (gust b) :=
  ⟨h.reg_change, fun m => by
    funext x
    change deriv (fun z => b z _ x) 0 = 0
    simp [h.before _ m]⟩

/-- Differentiating calibration readings. -/
theorem Breezes.charge [Return.Baseline] [Repinning.Sales]
    {b} (h : Breezes b) : HasSlope (emit ∘ b) (emit (FinalInsertion.gust b)) := by
  refine Sales.reg_tangent ?_ ?_
  · exact fun t m => (h.reg_slice t).mono
      (fun _ k => ⟨mem_ball_zero_iff.mp k.1, m, trivial⟩)
  · intro t m x _
    exact (h.at_joint (q := (0, t, x)) ⟨zeroU, m, trivial⟩)
      |>.hasDerivAt_dot.differentiableAt.hasDerivAt

end

/-! ### Gluing picture pieces -/

variable [Address] [VorticityPreparation.LaunchDepth.Cabinet]
  [Material.Farm] [ReferenceMotion.Plate] [Room] [Stage] [Gates]

variable [Handoff] [Repinning.Base] [Return.Baseline]
  [Archive] [NearlyInternal.ColKernelTheory] {f : 𝓡 → Picture}

theorem joint_piece (h : Picture.Roll f) {i} (hi : i ≤ nodeV) :
    RegularOn (fun q => aura arena ((f q.1).piece 0 i) q.2.1 q.2.2)
      (disc ×ˢ (route.piece i ×ˢ univ)) := by
  unfold Picture.piece
  rcases hi.eq_or_lt with rfl | b
  · simp only [lt_self_iff_false, ite_false]
    rw [show route.piece nodeV = span from route.station]
    -- Stage as a local claim to avoid expensive higher-order unification.
    have j := joint (fun z hz => (h.shows z hz).run 0) (fun q m =>
      h.y (q.1, q.2, Stage.reed.phase q.2 + 0) ⟨m.1, m.2, trivial⟩)
    exact j
  · simp only [ite_eq_left b]
    rw [show route.piece i = (LaunchDepth.Track.pairBand t2) i from Roll.leg b]
    rw [show (LaunchDepth.Track.pairBand t2) i = stint i by rw [stint, ite_eq_left b]]
    have sub := ((Archive.plays (h.shows 0 zeroU)).fit 0).range.sub
    have j := joint (fun z hz => (Archive.slices (h.shows z hz).spool.toRuns).hop hi 0)
      (fun q m => (h.warm.recital hi).y (q.1, q.2, Stage.reed.phase q.2 + 0)
        ⟨m.1, sub m.2, trivial⟩)
    exact j

/-- Full regularity across all footprints. -/
theorem Picture.Roll.wind [GridOK] [Calendar] [Routes] [HarmonicTransfer.FarApart]
    (h : Picture.Roll f) :
    Breezes (Picture.source ∘ f) := by
  refine ⟨⟨Ports.hours_openRep.isOpen.prod isOpen_univ, ?_⟩, fun z => (f z).disabled⟩
  let u : Option {i // i ≤ nodeV} → Set 𝓡
    | none => preview
    | some i => route.patch 0 i
  have o (i) : OpenRep (u i) := by
    cases i
    · exact OpenRep.Iio _
    · exact route.open_patch ..
  refine (regularOn_iUnion (fun i => opU.prod ((o i).prod .univ)) ?_).mono ?_
  · rintro (_ | ⟨i, hi⟩)
    · exact (RegularOn.const 0).congr fun _ m => congrFun (Picture.disabled _ m.2.1) _
    · have l : RegularOn (fun q => light₂ 0 q.2.1)
        (disc ×ˢ (route.piece i ×ˢ (univ : Set AsymptoticVector3))) :=
        (lighting₂.mild 0).reg.after (f := fun q : 𝓡 × 𝓡 × AsymptoticVector3 => q.2.1) (by fun_prop)
      refine ((l.smul (joint_piece h hi)).mono
        (prod_mono Subset.rfl (prod_mono Roll.patch_piece Subset.rfl))).congr ?_
      exact fun _ m => congrFun ((Archive.plays (h.shows _ m.1)).source_patch i hi _ m.2.1) _
  · rintro _ ⟨a, m, n⟩
    rcases cover m with b | ⟨i, j, b⟩
    · exact mem_iUnion.mpr ⟨none, a, b, n⟩
    · exact mem_iUnion.mpr ⟨some ⟨i, j⟩, a, b, n⟩

end

/-!
## Issuing coupons

* For any closed picture the emission splits by `Journey.split`.
  Relative to cleared, there's the correction to root emission
  plus the difference of earlier tips.
* Therefore it redeems exactly with its extra billing.
* On a roll gluing patches suffices to differentiate:
  `Breezes.charge`.
* For any acceptable request, keeping the repin override prescribed,
  purchase after scaling and differentiate. Fee at normalized
  **desk prices** by gradient estimate on the packed roll.
* Use such derivative offers as coupon codes.
-/

section

open VorticityClearance
open scoped Repinning.Fast

/-! ### Reconciling receipts -/

section
open Repinning SupplementaryPaths VV

variable [Scale] [p : Params] [HarmonicTransfer.FarApart]
wvariable GridOK

lemma screenV {t} (ht : t ∈ Ports.hours) (h : light₂ nodeV t ≠ 0) :
    t ∈ span := ⟨ht, lighting₂.path GridOK.timed₂.laws GridOK.v.lt.le h⟩

variable [NearlyInternal.ColKernelTheory] [HarmFrame]

section
wvariable Archive Bridge Calendar Routes

/-- Split via assembled journey. Each independent piece agrees with
its corresponding launch on the **whole** piece as regards aura. -/
theorem split
    {a : Picture} (h : a.Shows) :
    emit a.source = charge arena (a.station 0) (light₂ nodeV) + a.toWarm.tips := by
  have p := Archive.plays h
  obtain ⟨d, r⟩ := Bridge.engage (p.fit 0)
  have v := Bridge.play r (p.plays 0 0)
  refine Eq.trans ?_ ((v.journey.split Launch.K.roll_ok lighting₂).trans ?_)
  · apply emit_hours
    intro t ht
    by_cases b : light₂ 0 t = 0
    · rw [Picture.source, deployed, SupplementaryPaths.beam, dim, b, zero_smul, zero_smul]
    exact a.source_of 0 v ⟨ht, lighting₂.path GridOK.timed₂.laws (Nat.zero_le _) b⟩
  have u {i} (hi : i ≤ nodeV) := v.aura le_rfl hi
  simp only [Roll.patch, ite_true, a.seat_piece] at u
  refine congrArg₂ (· + ·) (charge_congr ?_) (extras_congr fun i hi => charge_congr ?_)
  · have e := u le_rfl
    rw [Picture.piece, ite_eq_right (lt_irrefl _),
      show route.piece nodeV = span from route.station] at e
    exact fun _ ht b => e (screenV ht b)
  · change i < nodeV at hi
    have e := u hi.le
    rw [Picture.piece, ite_eq_left hi, show route.piece i =
      (LaunchDepth.Track.pairBand t2) i from Roll.leg hi] at e
    intro t _ b
    have m := lighting₂.pair GridOK.timed₂ (hi.trans_le GridOK.v.lt.le) b
    refine (e m).trans ((Archive.slices h.spool.toRuns).aura hi.le 0 ?_)
    rwa [stint, ite_eq_left hi]

end

wvariable Clearances Settled Fair Closet VorticityClearance.Rough Handoff

/-- Relative to clearance, the station charge sees exactly the
self-field entry of the desk receipt. -/
theorem entrance {c} (h : ball.Here c) (s : Staged c) :
    emit (table.selfField c.1) =
      charge arena ((snap c).station 0) (light₂ nodeV) -
      charge VorticityClearance.front Cleared.vanguard (light₂ nodeV) := by
  have faded : table.fade = light₂ nodeV := by
    rw [VorticityClearance.table, station_eq]; rfl
  rw [charge, charge, ← emit_sub
    ((s.shows.run 0).visible (fun _ => screenV))
    (((Clearances.journey 0).tour GridOK.v.lt.le).visible (fun _ => screenV))]
  apply emit_congr
  intro t ht y hy
  rw [StressInverse.ProbeBudget.selfField, Fair.alpha h, zero_smul, sub_zero, faded]
  simp only [Pi.sub_apply, SupplementaryPaths.beam, dim, Pi.smul_apply]
  by_cases b : light₂ nodeV t = 0
  · simp [b]
  rw [s.exterior _ _ (screenV ht b) _ (fun j => j.not_watch hy),
    smul_add, add_sub_cancel_left]

wvariable Archive Bridge Calendar Routes Showtime
variable [VJet.ColFunctions]

theorem redeems {c w} (h : ball.Here c) (a : Wins c tau w) :
    Redeems FinalInsertion.dial (snap c).pack (emit (snap c).source - emit Base.source + w) := by
  have s := Showtime.pass ⟨h, _, a⟩
  have e : request c.1.b - emit (table.selfField c.1) =
      0 + (boxOffice c tau + w) + 0 :=
    congrArg (fun b => b.2.2.2) a
  rw [zero_add, add_zero, entrance h s] at e
  refine ⟨s.shows.pin, ?_⟩
  rw [show (snap c).pack = Cleared.x + c.1.b from rfl, request_add,
    Clearances.resident.balanced.request_eq, Clearances.bill,
    split s.shows, sub_eq_iff_eq_add.mp e,
    show boxOffice c tau = (snap c).toWarm.tips - (Cleared.pass 0).prev from rfl]
  abel

end

/-! ### Differentiating a request -/

open Repinning ReturnCalibration Filter
open scoped Topology

section
variable [Scale] [p : Params]

lemma inv_mag : ‖magnify⁻¹‖ = radius := by
  rw [norm_inv, magnify, norm_cpowN, ← Real.exp_neg, radius, neg_add', sub_eq_add_neg]

lemma nz : magnify ≠ 0 := (cpowN_pos _).ne'

lemma cancel (x : ℝ) : ‖magnify‖ * (x * radius) = x := by
  rw [← inv_mag, norm_inv, mul_left_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr nz), mul_one]

section
wvariable Settled Success

lemma booking {k : Pack} (h : Fee FinalInsertion.dial k (tier 545) 1 1) :
    ∃ f, Purchase (magnify⁻¹ • k) f := by
  have e := h.smul magnify⁻¹
  rw [inv_mag, mul_one, mul_comm] at e
  apply Success.bid
  rw [VorticityClearance.table, station_eq]
  exact e

end

wvariable Settled Fair Closet VorticityClearance.Rough

theorem diameter {a b} (ha : ball.Here a) (hb : ball.Here b) :
    Fee FinalInsertion.dial ((snap a).pack - (snap b).pack)
      (tier 545 * radius) (tier 546 * radius) (tier 544 * radius) := by
  change Fee _ ((Cleared.x + _) - (Cleared.x + _)) ..
  rw [add_sub_add_left_eq_sub]
  have m := (ha.sub (Fair.road false).toOK hb).1.fee
  rw [show (fund false).radius = radius from rfl, station_eq] at m
  exact m

wvariable HarmonicTransfer.FarApart BufferedCylinder.Dates GridOK Routes Calendar Clearances Archive
  VV.Bridge Success Showtime Gold Purses Repinning.Sales
variable [NearlyInternal.ColKernelTheory] [VJet.ColFunctions] [HarmFrame]

abbrev forecastDerivative (f : 𝓡 → Picture) :=
  magnify • gust (Picture.source ∘ f)

open Nominal

/-- Codes indexing coupons. No uniqueness required: we want lineage
through one analytic calibration roll, not a linear choice among all
right inverses. The claim allows an extra cash input at purchase. -/
structure Code where
  roll : 𝓡 → Picture
  bid : Pack
  survey : Picture.Roll roll
  zero : roll 0 = picture
  tan : HasSlope (Picture.pack ∘ roll) (magnify⁻¹ • bid)
  adj : Adjust bid.r
  fee : Fee FinalInsertion.dial bid (tier 845) (tier 845) (tier 544)
  claim : ∃ b, Cash FinalInsertion.dial b 1 ∧
    Redeems FinalInsertion.dial bid (emit (forecastDerivative roll) + b)

/-- Meeting a demand; keep repin increment linear in the roll parameter. -/
theorem order {k : Pack} (adj : Adjust k.r)
    (h : Fee FinalInsertion.dial k (tier 545) 1 1) :
    ∃ c : Code, c.bid.r = k.r ∧
      Redeems FinalInsertion.dial c.bid (emit (forecastDerivative c.roll) + k.bill) := by
  obtain ⟨f, b⟩ := booking h
  have l := Showtime.roll b.plot (fun z hz => ⟨b.plot.here z hz, _, b.wins z hz⟩)
  -- Difference prices suffice: the pack increment is small throughout the roll.
  obtain ⟨v, t, fee⟩ := Purses.derive Launch.K.dial_ok l.pack
    (fun z hz => diameter (b.plot.here z hz) (b.plot.here 0 zeroU))

  -- Repinning in the derivative offer.
  have small : ∀ᶠ z : 𝓡 in 𝓝 0, ‖z‖ < 1 := opU.isOpen.mem_nhds zeroU
  have r : (magnify • v).r = k.r := by
    have e : v.r = magnify⁻¹ • k.r := by
      apply Asymptotic.HasSlope.r_exact t (snap Scrip.gold).pack.r
      filter_upwards [small] with z hz
      change Cleared.x.r + (f z).1.b.r = _
      rw [b.r z hz, ← add_assoc]
      rfl
    change magnify • v.r = _
    rw [e, smul_inv_smul₀ nz]
  -- Differentiating the redemption.
  have win : Redeems FinalInsertion.dial (magnify • v)
    (emit (forecastDerivative (snap ∘ f)) + k.bill) := by
    have a := Asymptotic.HasSlope.redeems t
      ((l.wind.charge.sub (hasSlope_const (emit Base.source))).add
      (hasSlope_smul (magnify⁻¹ • k.bill)))
      (small.mono fun z hz => redeems (b.plot.here z hz) (b.wins z hz))
    have m := a.smul magnify
    rw [sub_zero, smul_add, smul_inv_smul₀ nz] at m
    rwa [forecastDerivative, emit_smul l.wind.gust.visible]
  refine ⟨⟨_, _, l, ?_, ?_, r.symm ▸ adj, ?_, ⟨_, h.bill, win⟩⟩, r, win⟩
  · rw [Function.comp_apply, b.zero, Gold.snap_eq]
  · rwa [inv_smul_smul₀ nz]
  · have j := fee.smul magnify
    rw [cancel, cancel, cancel] at j
    exact j.mono (by tfast) (by tfast) le_rfl

end

/-! ### Issuing all coupons -/

section

variable [Scale] [p : Params] [Return.Baseline] [Repinning.Base]
  [HarmonicTransfer.FarApart] [Repinning.Profile]

theorem adjust_fee {d : Ports.Dial} (hd : d.OK) {r} (hr : Adjust r) :
    PinFee d r (tier 545) := by
  cases hr with
  | zero => exact .zero (Real.exp_pos _).le
  | @move c c' s hc hc' hs sm =>
    have low : legit ≤ shave := by tfast
    have p := Profile.pin hd (Small.mono hc' low) (Small.mono hc low) sm.close
    refine (p.smul s⁻¹).mono ?_
    rw [norm_inv, ← mul_assoc hitch, mul_comm _ ‖s‖,
      inv_mul_cancel_left₀ (lt_of_lt_of_le (Real.exp_pos _) hs).ne']
    tfast

end

open Nominal

public theorem couponStep [NearlyInternal.ColKernelTheory] [HarmCol] [HarmFrame] :
    WStep (HarmonicTransfer.FarApart BufferedCylinder.Dates GridOK Routes Cadence.Calendar
      Settled Clearances Archive VV.Bridge Fair Success Showtime Gold
      Repinning.Purses Repinning.Sales Repinning.Profile)
      (ReturnCalibration.Coupon Surveys Footage : ReturnCalibration.Voucher) := by
  filter_upwards
  intros
  obtain ⟨z, _⟩ := order (k := 0) .zero (.zero (Real.exp_pos _).le zero_le_one zero_le_one)
  have h : picture.Shows := z.zero ▸ z.survey.shows 0 zeroU

  let cp : Coupon := ⟨Code, FinalInsertion.dial, picture.pack, picture.source, Code.bid,
    fun c => forecastDerivative c.roll⟩
  let sv : Surveys := ⟨Code.roll⟩
  have f : Footage :=
    ⟨h, rfl, rfl, rfl, Code.survey, Code.zero, Code.tan, fun _ => rfl,
      fun c => (Code.survey c).wind.reg.mono
        (fun _ m => ⟨mem_ball_zero_iff.mp m.1, m.2⟩)⟩
  have v : Voucher := {
    dial_ok := Launch.K.dial_ok
    pin := by
      change _ ⊆ Launch.K.dial.pin
      rw [Launch.dial_pin]
      exact Icc_subset_Icc (by norm_num [TwoRegionControl.tEnter]) Launch.K.back_pin
    resident := by
      refine ⟨h.cheap, ?_, ?_, ?_⟩
      · exact (Gold.snap_eq.symm ▸ Success.pinned : picture.pack.Pinned)
      · change Visible picture.source
        rw [← z.zero]
        exact z.survey.wind.zero.visible
      · have e := redeems Success.here Success.closed
        rw [← Gold.snap_eq, add_zero] at e
        exact e
    fee := Code.fee
    adjust := Code.adj
    visible := fun c => ((Code.survey c).wind.gust.smul magnify).visible
    inhabited := ⟨z⟩
    redeems := Code.claim
    pay := fun a h => order (k := (_, _)) a ⟨adjust_fee Launch.K.dial_ok a, h.cash⟩ }
  exact ⟨cp, sv, f, v⟩

end

/-!
## Early aperture horizon

Multiply light by the hull wind at the outer probe. The whole leg
has true time widths there (`at_send`), with pointwise analyticity
in the amplitude (`at_send_disc`); so the same holds on every leg
patch. For the early window we need only these and preview
(no station yet). Hence we can differentiate, retaining time widths. Clip
recording follows by billing.
-/

section

open ReturnCalibration Marker

section
wvariable GridOK HarmonicTransfer.FarApart Marker

lemma no_station [Octave] {t} (m : t ∈ early level) :
    t ∉ VV.route.patch 0 nodeV := by
  intro hm
  obtain ⟨x, a, b⟩ := SupplementaryPaths.Roll.patch_suffix GridOK.v.pos hm
  have s : Fringe Cadence.collar (t2.gate nodeV) level :=
    ((Fringe.ball' b).of_le a).trans (m.2.weaken (by tfast))
  have e := GridOK.timed₂
  have g := e.laws.gate_lt GridOK.fv GridOK.v.lt.le
  refine lt_irrefl _ (s.upper (z := t2.gate nodeV) ?_ ?_)
  · rw [Octave.level]; exact add_div_two_lt_right.mpr g
  rw [Octave.level, show t2.gate nodeV - (t2.gate nodeF + t2.gate nodeV) / 2 =
      (t2.gate nodeV - t2.gate nodeF) / 2 by ring, norm_div,
    e.laws.norm_gate GridOK.fv GridOK.v.lt.le, e.speed]
  tfast

open Repinning TwoRegionControl

abbrev nib : Set 𝓡 := {v | ‖v‖ ≤ edge}

/-- The full regularity of wind; time widths additionally at each
outer probe on the early window. -/
def Sheen (b : Wind) :=
  Breeze b ∧ ∃ A, ∀ x ∈ VJet.cshell, ∀ t ∈ early level,
    JetBound nib (fun t => out b t x) t A

variable [Return.Baseline]

omit [HarmonicTransfer.FarApart] in
theorem bright {b} (s : Sheen b)
    (rec'd : ∃ A, Repinning.Small (emit b).2.2 A) (q) :
    ReturnCalibration.Clear level b ∧ Quiet b (error q) := by
  obtain ⟨h, A, a⟩ := s
  have d : Joint b := h.reg.ni.mono fun _ a => ⟨a.1, trivial⟩
  refine ⟨⟨h.visible, rec'd, d.send.mono (fun _ a => ⟨a.1.1, a.2⟩),
    d.receive.mono (fun _ a => ⟨a.1.1, a.2⟩), ?_, ?_⟩, ?_⟩
  · intro t _ e x _
    rw [out, h.before ((e.trans_lt (by norm_num [Ports.startup])).trans GridOK.launch₂)]
    rfl
  · intro x m
    exact ⟨h.reg.comp (f := fun t => (t, sendAt x)) (by fun_prop)
      (fun _ k => ⟨k.1.1, trivial⟩), A, a x m⟩
  · intro t _ e x _
    rw [h.before ((e.trans_lt (by norm_num)).trans GridOK.launch₂), Pi.zero_apply, norm_zero]
    exact (Real.exp_pos _).le

open SupplementaryPaths

wvariable Octave Routes Calendar Archive Ready ReferenceMotion.Safety Exposures
variable [NearlyInternal.ColKernelTheory]

variable {f : 𝓡 → Picture}

/-- Each early sample of the roll is analytic and pointwise has
time widths at uniform price. -/
theorem sample (h : Picture.Roll f) {x} (hx : x ∈ VJet.cshell)
    {t} (m : t ∈ early level) :
    Disc (fun z => out (f z).source t x) ∧
    ∀ z, ‖z‖ < 1 → JetBound nib (fun s => out (f z).source s x) t 1 := by
  rcases cover m.1.1 with p | ⟨i, hi, b⟩
  · refine ⟨(Disc.const 0).congr (fun _ _ => congrFun (Picture.disabled _ p).symm _),
      fun z _ => ((JetBound.const 0).mono (by simp)).congr ?_⟩
    filter_upwards [isOpen_Iio.mem_nhds p] with s hs
    exact congrFun ((f z).disabled hs) _
  rcases hi.eq_or_lt with rfl | l
  · exact (no_station m b).elim
  have sub : VV.route.patch 0 i ⊆ stint i := by
    rw [stint, ite_eq_left l, ← show VV.route.piece i =
      (LaunchDepth.Track.pairBand t2) i from Roll.leg l]
    exact Roll.patch_piece
  have w : JetBound nib (light₂ 0) t 1 :=
    ((lighting₂.mild 0).jet t).mono_set fun _ n =>
      le_trans n (show edge ≤ ‖lag‖ by rw [norm_lag]; tfast)
  have r := fun z hz => (h.shows z hz).spool.toRuns
  have e := fun z hz => (r z hz).earned hi
  have thru (z : 𝓡) (hz : ‖z‖ < 1) (s) (hs : s ∈ VV.route.patch 0 i) :
      out (f z).source s x =
        light₂ 0 s • aura LaunchLabels.Address.disk ((f z).toWarm.leg i 0) s (sendAt x) := by
    rw [out, (Archive.plays (h.shows z hz)).source_patch _ hi s hs,
      Picture.piece, ite_eq_left l, (Archive.slices (r z hz)).aura hi 0 (sub hs)]
    rfl
  have g := (Ready.blue hi).eligible
  constructor
  · have d := g.at_send_disc (fun z hz => (e z hz).kept)
      (fun z hz => (e z hz).pose 0) (h.warm.recital hi).plot hx (sub b)
    exact ((Disc.const (light₂ 0 t)).smul d).congr fun z hz => (thru z hz t b).symm
  · intro z hz
    have j := g.at_send (e z hz).kept ((e z hz).pose 0) hx (sub b)
    have jet := w.smul (j.mono_set fun _ n =>
      mem_closedBall_zero_iff.mpr (le_trans (show ‖_‖ ≤ edge from n) (by tfast)))
    rw [one_mul] at jet
    refine jet.congr ?_
    filter_upwards [(VV.route.open_patch _ _).isOpen.mem_nhds b] with s hs
    exact thru z hz s hs

/-- Hence time widths for the variation. -/
theorem sheen (h : Picture.Roll f) :
    Sheen (f 0).source ∧ Sheen (forecastDerivative f) := by
  have w := h.wind
  refine ⟨⟨w.zero, _, fun _ hx _ m => (sample h hx m).2 0 zeroU⟩,
    w.gust.smul _, ‖magnify‖ * 1, ?_⟩
  intro x hx t m
  have j := Disc.cjet_deriv (f := fun z s => out (f z).source s x) (early_rep _).isOpen
    (w.reg.comp (S := disc ×ˢ early level) (f := fun q => (q.1, q.2, sendAt x))
      (by fun_prop) (fun _ k => ⟨k.1, k.2.1.1, trivial⟩))
    (fun _ k => (sample h hx k).1) m (sample h hx m).2 zeroU
    (show ‖(0 : 𝓡)‖ ≤ edge by rw [norm_zero]; exact edge_pos.le)
  simp only [MovingDomain.dirDerivWithin_deriv] at j
  exact (JetBound.const magnify).smul j

end

open Coupon Repinning

public theorem horizon [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart GridOK Routes Calendar
      Ready Archive Exposures Octave Footage Voucher
      Profile ReferenceMotion.Safety)
      (: Horizon) := by
  filter_upwards
  intros
  have col c : ReturnCalibration.Clear level (estimate c) ∧ Quiet (estimate c) (error 972) := by
    obtain ⟨b, h, q⟩ := Voucher.redeems c
    apply bright
    · rw [Footage.estimate]
      exact (sheen (Footage.survey c)).2
    · rw [← sub_eq_iff_eq_add.mpr q.request_eq]
      exact ⟨_, (small_request (Voucher.fee c).bill).sub h.small⟩
  obtain ⟨c⟩ := Voucher.inhabited
  have state : ReturnCalibration.Clear level forecast ∧ Quiet forecast (error 970) := by
    apply bright
    · rw [Footage.forecast, ← Footage.zero c]
      exact (sheen (Footage.survey c)).1
    · obtain ⟨_, n⟩ := Profile.diagnostic
      rw [sub_eq_iff_eq_add.mp Voucher.resident.balanced.request_eq.symm]
      exact ⟨_, (small_request Voucher.resident.cheap.bill).add n⟩
  exact ⟨state.1, fun _ => (col _).1, state.2, fun _ => (col _).2⟩

end

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
