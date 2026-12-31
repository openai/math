module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Debut
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Calibration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Comparisons
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Rooms
import OAI.Analysis.AsymptoticField.MovingDomain.CompositionBounds

/-!
# Q sales

After clearance we pair poses (using zero offset). The clock
agreement test applies as the static spin here is zero.
Verify stamp geometry and in particular the conditions for
bias pricing.

In contrast to P:

* In addition to the regular sales and temporal-wide prices,
  take a gallery of long seats across label and angle apertures
  of the P-lift.
* On particular deep times we also seek better fees (`Damped`).
* Frames are initially constant on each lane. Slope-window
  centers depend on label data; also bill these centers for
  registration (`HighQ`).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LeadingFrame.Stamp

set_option autoImplicit false
open Analysis.AsymptoticField MovingDomain ApertureScript Orr StressInverse Cadence PortEnvironment
open ClockAgreement Set
open BufferedCylinder (Day Hall)
open Material (Farm)
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

variable [Scale]

namespace Finale
open FinalInsertion.InsertionBounds

section

/-! ## Geography -/

section
wvariable Badge BufferedCylinder.Day Act Material.Farm LaunchLabels.Address FinalInsertion.StationLaw

lemma red {i} : landQ i ⊆ Atlas.red :=
  fun _ hx => FinalInsertion.Station.red hx.1

lemma ground {i} : landQ i ⊆ yard 8 :=
  fun _ hx => (red hx).1

lemma front {i} : landQ i ⊆ VorticityClearance.front :=
  fun _ hx => ⟨ground hx, .inl (red hx).2⟩

wvariable HarmonicTransfer.FarApart Badged Lamp

lemma stable {i x y} (hx : x ∈ landQ i)
    (h : ‖y - x‖ ≤ (price 300)⁻¹) (h₂ : ‖y 2 - x 2‖ < (price 800)⁻¹) :
    y ∈ landQ i := by
  refine ⟨FinalInsertion.StationLaw.stableU _ (h.trans (by tfast)) (h₂.trans_le (by tfast)) hx.1, ?_⟩
  have hbright := hx.2
  induction i using lanes
  · rw [both_ord]; trivial
  · rw [both_cyan] at hbright ⊢
    exact (Lamp.gloss Badged.stationQ).stable hbright h

end

wvariable TimeStamps FinalInsertion.InsertionBounds

abbrev program :=
  bookK (cargoK base.Y base.psi spot.color (some moon))

lemma timed : program.Timed := TimeStamps.k

section
omit [Badge] [TimeStamps]

lemma notice : program.tier ≠ .E := by intro h; cases h

wvariable FinalInsertion.Settled

lemma orchestra : base = program.d := FinalInsertion.Settled.base

end

lemma anchor_day (i) : anchorQ program.d.act i ∈ program.d.days := by
  induction i using lanes
  · rw [anchorQ, both_ord]
    exact (timed.slow notice).start
  · rw [anchorQ, both_cyan]
    exact timed.runway.days Watch.scan_a

section
wvariable FinalInsertion.StationLaw

omit [TimeStamps] in
lemma admits {i x t} (ht : t ∈ program.d.U) (hx : x ∈ landQ i) :
    (t, x) ∈ Launch.K.domain := by
  rw [Launch.domain, ite_eq_left rfl]
  exact ⟨ht, ground hx, .inr (front hx).2⟩

wvariable HarmonicTransfer.FarApart

omit [TimeStamps] [Badge] in
lemma tilt (i) : Tilt (frameQ i) program.b program.posted :=
  (q_garb i).toTilt.more (by change _ ≤ price 351.2; tfast)

section
wvariable Badged Lamp

lemma dress (i) : program.Box (landQ i) (fun _ => frameQ i) where
  plaza := {
    subset := fun _ hx => admits timed.launch_mem hx
    stable := by
      intro x hx y hy
      have z := ((cap_means _).mp hy).2
      apply stable hx (broad_of_cap hy)
      exact z.trans_lt (by change (price 802)⁻¹ < _; tfast) }
  filed := (LineExtensionBound.const _ _).filed
  shift := by
    intros
    exact ⟨by rw [sub_self, norm_zero]; tfast, rfl⟩
  tilt _ _ := tilt i

end

/-! ## Long receipts -/

wvariable Atlas.Premium

abbrev long (σ) := line (Atlas.rawPose σ)
abbrev short := line Atlas.shortPose

/-- Read through long widths at any offset; in particular at zero
to serve the sales. -/
lemma royal (σ) {i x} (hx : x ∈ landQ i) :
    program.FirstClass (frameQ i) (long σ x) := by
  have receipt := ((Atlas.Premium.raw σ).flag.lane x (red hx)).receipt
  have ab : Seed program.silk program.deep Source.clear.height Source.clear.fee (long σ x) := {
    receipt with
    day := by
      intro t ht w hw
      refine receipt.day t ht w ?_
      rcases hw with h | ⟨hs, hw⟩
      · exact h
      · exact timed.for_scan_K rfl t hs w hw }
  exact timed.firstClass (tilt i) ab le_rfl (by tfast)
    (by change _ ≤ price 351.2; tfast)

omit [TimeStamps] in
lemma cooled [Depth₂] {i x} (hx : x ∈ landQ i) :
    program.Cools (frameQ i) (long 0 x) where
  flag := (q_garb i).size
  price _ ht hd := Point.raise
    (((Atlas.Premium.raw 0).flag.lane x (red hx)).faster _ ht
      (hd.trans (Depth₂.base_dist _ _)))
    (lt_of_lt_of_le (by tfast) hd) (by tfast) (by tfast) le_rfl

/-! ## Short receipts and pairing -/

wvariable Badged Lamp

lemma visit (i) : program.visits (lot program.d (landQ i)) short := by
  have r := Atlas.Premium.strong
  have reg := r.reg.mono (prod_mono Subset.rfl (red (i := i)))
  have ok := (petite_lot (dress i).plaza).ok
  have ink {v} (hv : ‖cap Tier.K.H Tier.K.payZ v‖ < 1) : v ∈ Atlas.inkDirs :=
    have h := (cap_means _).mp hv.le
    ⟨(norm_hor_le _).trans (h.1.trans (by tfast)), h.2.trans (by tfast)⟩
  refine timed.station (y := Source.clear.height) (fee := Source.clear.fee)
    (contrast := Atlas.fee) le_rfl (by tfast)
    (by change _ ≤ price 351.2; tfast) (by tfast) ?_ reg.ni ?_ ?_
  · intro x hx
    have h := (Atlas.Premium.short.flag.lane x (red hx)).receipt
    refine { h with day := ?_ }
    exact fun t ht w hw => h.day t ht w (.inl (Almanac.postcard_reach hw (by tfast)))
  · intro t ht
    refine (MovingDomain.lineExtensionBound_plate_of_cjet ok ?_ (by tfast)
      (reg.comp ((RegularOn.const t).prod RegularOn.id) (fun _ hx => ⟨ht, hx⟩))
      (fun _ hx => r.bill t ht _ (red hx))).filed
    intro v hv
    obtain ⟨c, hc, hm⟩ := MovingDomain.cap_dilates (cap_linear ..) v hv
    exact ⟨c, hc, ink hm⟩
  · intro x hx y hy hv t ht
    exact r.like t ht x (red hx) y (red hy) (ink hv)

wvariable ClearAgreement

lemma pair (i) :
    program.Duo (landQ i) (fun _ => frameQ i) (long 0) short := by
  refine ⟨dress i, fun _ hx => royal 0 hx, visit i, ?_⟩
  intro x hx
  refine Almanac.fellow timed ?_ (royal 0 hx).toInitial ((visit i).runs _ hx)
    (n := 127) (ClearAgreement.law 0 (front hx)) ?_
  · change _ * price 351.2 ≤ _
    tfast
  · have raw := Atlas.Premium.raw 0
    have spin : Atlas.brand 0 x = 0 :=
      (raw.spin _ (admits timed.launch_mem hx)).symm.trans
        ((raw.flag.lane _ (red hx)).quiet _ timed.launch_mem)
    exact (congrArg ((frameQ i).ky ⬝ᵥ ·) spin).trans (dotProduct_zero _)

end

/-! ## Sales -/

section
omit [TimeStamps]

wvariable HarmonicTransfer.FarApart Lamp FinalInsertion.StationLaw

lemma selection {i b} (hb : b ∈ irange 0 (topQ i)) :
    Broad (landQ i) (rateQ i b) program.sprint :=
  (Broad.menu (Lamp.menuQ i) ground (by tfast) hb).mono
    (by change _ ≤ price 701; tfast)

lemma recite (i) : ∀ b ∈ program.slow.beats.keys,
    Broad (landQ (ord i)) (fun _ => program.slow.beats.rate b) program.sprint := by
  intro b hb
  change Broad _ (fun _ => (flowQ program.d.act endDay).beats.rate b) _
  rw [← Almanac.ord_rate _ i]
  refine selection ?_
  rw [topQ, both_ord]
  exact hb

end

wvariable FinalInsertion.Settled

section
omit [TimeStamps] [Badge]

lemma marker : highQ = peakQ program.d.act seatQ := by rw [← orchestra]

lemma led {i x b p} (h : program.fits (seatQ i x) x i b p) : welcomed i b p x := by
  rw [welcomed, marker]
  exact h

lemma scroll : scrollQ = program.slow := by
  unfold scrollQ
  rw [orchestra]; rfl

wvariable Atlas.Publish

lemma seated (i) : seatQ i = program.sits (fun _ => frameQ i) (long 0) := by
  funext x
  rw [seatQ, Atlas.Publish.y, orchestra]

end

wvariable Atlas.Publish Atlas.Premium FinalInsertion.StationLaw HarmonicTransfer.FarApart MeterLaw

lemma reel {i x} (hx : x ∈ landQ i) : program.RealQ (seatQ i x) x := by
  rw [seated]
  exact TimeStamps.q ((MeterLaw.get timed).measured (royal 0 hx).toInitial) _ (ground hx)

/-- Extra stability at early deep times: using improved
prices on the pose and the scalar-clock criterion. -/
theorem damped [Depth₂] : Damped := by
  constructor
  rw [marker, orchestra]
  intro i x hx t ht tr u hu ur gap
  have ice : program.Frost (seatQ i x) t u := by
    rw [seated]
    exact (MeterLaw.get timed).low rfl (royal 0 hx).toInitial (cooled hx) _ ht _ hu gap
      (fun v hv => TimeStamps.rise (timed.span.ord.uIcc_subset ht hu hv)
        (hv.2.trans (sup_le tr ur)))
  exact ⟨ice.wedge, fun b hb p hp => ice.same _ _ ((reel hx).wide i b hb) p hp⟩

wvariable Badged Lamp ClearAgreement

lemma slow (i) : program.Hallmark (slowRun program.d (landQ i)) (seatQ i) := by
  rw [seated]
  exact ((pair i).ordinary timed notice).hall timed (pair i).sync

lemma fast (i) : program.Hallmark (fastRun program.d (landQ i)) (seatQ i) := by
  rw [seated]
  exact ((pair i).fast timed).hall timed (pair i).sync

theorem stamps [MeasureQ] : StampsQ := by
  constructor
  · rw [orchestra]; exact timed.runway
  · rw [orchestra]
    exact fun i => (dress i).plaza
  · rw [orchestra, scroll]
    exact fun i => Almanac.ordinary timed notice (slow _) (recite i) (fun _ hx => (reel hx).slow)
  · rw [orchestra]
    exact fun i => Almanac.fast_sale timed _ (Almanac.livelyQ rfl ground i) (fast _)
      (fun _ hx => (reel hx).fast i (MeasureQ.q i _ hx).calendar)
  · rw [scroll]
    exact fun i _ hx _ hb _ hp => led ((reel hx).reaches i _ hb _ hp)
  · exact fun i _ hx _ hb _ hp => led ((reel hx).reaches_fast i _ hb _ hp)

/-!
### High marks

Label regularity on wide enough directions for registration:
deduce from peak shifts on the slow session.
-/

theorem high : HighQ := by
  have ok (i) : (lot program.d (landQ i)).OK := (slow i).run.land
  have here (i) := (slow i).active.here _ (anchor_day i)
  have mark {i b} (hb : b ∈ irange 0 (topQ i)) :=
    Almanac.peak_here (here i) (ok i) (selection hb) (p := ki (-0.1)) (by tfast)
  constructor <;> rw [marker]
  · intro i
    have speed := (Lamp.menuQ i).ni.mono (prod_mono Subset.rfl (ground (i := i)))
    exact ((here i).eta.ni.comp NearlyInternalOn.id.snd mapsTo_snd_prod).add
      (speed.mul ((here i).time.ni.comp NearlyInternalOn.id.snd mapsTo_snd_prod))
  · exact fun i _ hb => (mark hb).position.reg (ok i)
  · intro i b hb x hx
    refine (cjet_of_shift (cap_linear ..)
      (fun _ hx _ hv => (dress i).plaza.stable _ hx _ (by simpa using hv.le))
      (mark hb).position (mark hb).shift hx).mono_set ?_
    intro v hv
    exact (cap_means _).mpr ⟨hv.1.trans (by tfast), hv.2⟩

end

/-!
## Wide seats

Restore P angles and use P apertures for the wide bias prices.
-/

open Almanac

lemma through_eq {s u : Seat} {t} (launch : s.launch = u.launch)
    (frame : EqOn s.frame u.frame (uIcc s.launch t))
    (grad : s.grad t = u.grad t) :
    glass s t = glass u t := by
  have e : s.time t = u.time t := by
    rw [Seat.time, Seat.time, ← launch]
    exact intervalIntegral_congr (fun v hv => congrArg (fun r : GramTriple => r.shape.Q) (frame hv))
  simp only [glass, grad, e, Seat.shape, Seat.N, Seat.X, frame right_mem_uIcc]

wvariable GridOK HarmonicTransfer.FarApart

lemma vast : VorticityClearance.H ≤ VorticityClearance.ceiling ∧
    price 800 ≤ VorticityClearance.ceiling := by
  have low : price 811 ≤ Atlas.vega := GridOK.v.lo
  have e : (price 811) ^ 4 ≤ VorticityClearance.ceiling := pow_le_pow_left₀ (by tfast) low _
  exact ⟨le_trans (by tfast) e, le_trans (by tfast) e⟩

wvariable RP.Ink LaunchLabels.Address

abbrev arch := VorticityClearance.theater.cap 0

lemma room {v} (hv : ‖arch v‖ < 1) :
    v.1 ∈ VorticityClearance.step VorticityClearance.ceiling ∧
      v.2 ∈ VorticityClearance.yaw PolarPhase.KP := by
  have info := Ledger.mem_pet_turn.mp hv
  refine ⟨(cap_lt (by tfast) vast.1).mp info.1, ?_⟩
  have y := info.2
  rw [RP.Ink.surface.uses.da] at y
  change ‖PolarPhase.P.rate • v.2‖ < 1 at y
  rw [norm_smul] at y
  change ‖v.2‖ < VorticityClearance.angularRate⁻¹
  rw [← one_div, lt_div_iff₀' (by tfast)]
  exact (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _)).trans_lt y

wvariable FinalInsertion.StationLaw Badged Lamp

/-- Spatial caps across angular shelf. -/
def mezzanine (i : Fin 6) : MovingDomain.Sheet Roof :=
  MovingDomain.plate {x | x.1 ∈ landQ i} {v | ‖arch v‖ < 1}

lemma steps {i} {x y : Roof} (hx : x ∈ (mezzanine i).dom)
    (h : ‖arch (y - x)‖ < 1) : y ∈ (mezzanine i).dom :=
  stable hx ((room h).1.1.le.trans (by tfast)) ((room h).1.2.trans_le
    (inv_anti₀ (by tfast) vast.2))

wvariable VorticityClearance.Display TimeStamps FinalInsertion.InsertionBounds

lemma petite (i) : Petite (mezzanine i) :=
  Petite.cap (VorticityClearance.Display.turned.linear (t := program.d.launch) timed.launch_mem)
    (fun _ hx _ hv => steps hx (by simpa using hv))

section
wvariable FinalInsertion.Settled

omit [TimeStamps] in
lemma booked (i) : (balcony i).OK := by
  rw [balcony, orchestra]
  refine VorticityClearance.Display.turned.restrict (fun _ hp => ⟨hp.1, front hp.2⟩) ?_
  exact fun _ _ hp h => ⟨VorticityClearance.Display.turned.clock.mem hp.1 h.1, steps hp.2 h.2⟩

end

/-- Read the pose on this shelf by offsets. -/
abbrev path (x : Roof) := long (x.2 - RP.banner.theta x.1) x.1

section
wvariable Atlas.Premium Atlas.Lateral

lemma gallery (i) : program.Gallery (mezzanine i) (frameQ i) path := by
  have letter := VorticityClearance.Display.frame.filed.loan.prod
    VorticityClearance.Display.rate.filed.loan
  refine {
    petite := petite i
    initial := fun _ hx => (royal _ hx).toInitial
    deluxe := fun _ hx => (royal _ hx).deluxe
    ni := letter.ni.mono (fun _ hp => ⟨hp.1, front hp.2⟩)
    filed := fun t ht =>
      (letter.filed.slice VorticityClearance.Display.turned ht).restrict
        ⟨fun _ hx => ⟨ht, front hx⟩, fun _ => Subset.rfl⟩
    shift := ?_ }
  intro x hx y hy h t ht
  have angle : VorticityClearance.turned ((RP.banner.theta y.1 + (y.2 - RP.banner.theta y.1))
      - (RP.banner.theta x.1 + (x.2 - RP.banner.theta x.1))) := by
    rw [add_sub_cancel, add_sub_cancel]
    exact ⟨_, (room h).2, fun _ => by simp⟩
  exact Atlas.Lateral.turn ht (red hx) (red hy) (room h).1 angle

end

/-!
### Relative rate shifts

Be careful with the large frequencies across wide caps.
On the beacon the product rate × bulb is the same across
labels. So we can estimate relative variation via the bulb,
independent of frequency.
-/

section

lemma wobble {i} {x y : Roof} (hx : x ∈ (mezzanine i).dom)
    (h : y - x ∈ (mezzanine i).dir x) :
    ‖bulbQ i y.1 - bulbQ i x.1‖ ≤ price 300 / Broad.reach .P := by
  have b := Lamp.bulbQ i
  have broadCost : Broad (landQ i) (bulbQ i) (price 300) :=
    ⟨by tfast, b.reg.mono ground, fun _ hx => (b.fees _ (ground hx)).1⟩
  obtain ⟨r, hr, s⟩ := (petite i).strict _ hx _ h
  obtain ⟨c, nz, hc⟩ := MovingDomain.exists_billet (zero_lt_one.trans hr)
  have step := (s _ hc.le).1
  have fare := broadCost.fare (petite_lot (dress i).plaza).ok.open_dom
    (x := x.1) (fun z hz => ((petite i).ok.move hx step z hz).1)
    .P (room step).1.1.le
  have d : c⁻¹ ∈ MovingDomain.slit := MovingDomain.slit_of_norm_lt
    (by rw [norm_inv, hc]; exact inv_lt_one_of_one_lt₀ hr)
  simpa [inv_smul_smul₀ nz] using fare.bound d

lemma picks {i b} (hb : b ∈ irange 0 (topQ i)) :
    program.Picks (mezzanine i) (fun x => rateQ i b x.1) := by
  constructor
  · intro x hx
    have f := ((Lamp.menuQ i).fees _ hb x.1 (ground hx)).1
    exact ⟨f.1, f.2.trans (by tfast)⟩
  · have m := selection hb
    refine (MovingDomain.lineExtensionBound_plate_of_cjet
      (petite i).ok (Q := {v : Roof | v.1 ∈ broad}) ?_ m.nonneg
      (m.reg.comp RegularOn.id.fst fun _ hx => hx) (fun x hx =>
        (m.jet _ hx).comp_linear (x := x) (ContinuousLinearMap.fst ..) (fun _ hv => hv))).filed
    intro v hv
    obtain ⟨c, hc, -, h⟩ := Broad.dilate .P (room hv).1.1.le
    exact ⟨c, hc, h⟩
  · intro x hx y hy h
    induction i using lanes
    · rw [Almanac.ord_rate 0]
      dsimp
      rw [sub_self, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le) (norm_nonneg _)
    rename_i j
    let χ := cyan j
    let f := bulbQ χ
    let L := rateQ χ b
    have lamp := Lamp.bulbQ χ
    have nx : f x.1 ≠ 0 := (lamp.pos _ (ground hx)).ne'
    have ny : f y.1 ≠ 0 := (lamp.pos _ (ground hy)).ne'
    have eq : L x.1 * f x.1 = L y.1 * f y.1 := by
      simp only [L, Almanac.cyan_rate, χ, f, airQ, air, Song.atLabel, Chirp.beats, fastBeats]
      rw [mul_assoc, div_mul_cancel₀ _ nx, mul_assoc, div_mul_cancel₀ _ ny]
    have dy : L y.1 - L x.1 = ((f x.1 - f y.1) * (f y.1)⁻¹) * L x.1 := by
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, eq_div_iff ny, sub_mul, ← eq]
      ring
    change ‖L y.1 - L x.1‖ ≤ _
    rw [dy, norm_mul, norm_mul, norm_sub_rev]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul (wobble hx h) (lamp.fees y.1 (ground hy)).2.norm
      (norm_nonneg _) (by tfast)).trans (by change _ ≤ (price 352.9)⁻¹; tfast)

end

/-! ### Pricing upstairs -/

wvariable FinalInsertion.Settled

omit [GridOK] [HarmonicTransfer.FarApart] [RP.Ink] [Badged] [Lamp] in
/-- Angle tag, including the whole
temporal history for the glass data. -/
lemma carry (i) :
    RP.banner.Tag (base.U ×ˢ landQ i) (fun p => glass (upper i p.2) p.1) := by
  rw [orchestra]
  refine NonlinearStack.Banner.Tag.of_flick ?_
  intro t x h θ a flip
  have active : uIcc base.launch t ⊆ program.d.U := by
    rw [orchestra]
    exact timed.span.ord.uIcc_subset timed.launch_mem h.1
  have view : EqOn (path (x, θ + a)) (path (x, θ)) (uIcc base.launch t) :=
    fun _ hu => Prod.ext
      (VorticityClearance.Display.frame.tag.flick ⟨active hu, front h.2⟩ flip)
      (VorticityClearance.Display.rate.tag.flick ⟨active hu, front h.2⟩ flip)
  exact through_eq rfl (fun _ hu => congrArg (fun p : Pose => (frameQ i).push p.1) (view hu))
    (congrArg A (view right_mem_uIcc))

wvariable Atlas.Premium Atlas.Lateral Atlas.Publish MeterLaw

theorem wide : WideQ := by
  have k := MeterLaw.get timed
  have spot i : upper i = fun x => program.sit (frameQ i) (path x) := by
    funext x
    rw [upper, orchestra]
  have house i : (balcony i).sheet = program.house (mezzanine i) := by
    rw [balcony, orchestra]
    rfl
  have view i : program.Lift (mezzanine i) (upper i) := by
    rw [spot]
    exact k.lifted rfl (gallery i)
  have anchor i : anchorQ base.act i ∈ program.d.U := by
    rw [orchestra]
    exact (anchor_day i).1
  have scene (i) (z : Roof) (hz : z.1 ∈ landQ i) : program.Measured (upper i z) := by
    rw [spot]
    exact k.measured ((gallery i).initial _ hz)
  have score {i b} (hb : b ∈ irange 0 (topQ i)) (z : Roof) (hz : z.1 ∈ landQ i) :
      program.Gauge (upper i z) (rateQ i b z.1) (anchorQ base.act i) := by
    rw [orchestra]
    exact (TimeStamps.q (scene i z hz) _ (ground hz)).wide i b hb
  refine {
    seat := ?_, scene := ?_, anchor := ?_,
    ok := booked, tag := carry, stamp := ?_, bill := ?_, thirst := ?_ }
  · intro i x
    simp only [upper, sub_self, seatQ, Atlas.Publish.y]
  · rw [orchestra]
    exact fun i z hz => (scene i z hz).good
  · rw [orchestra]
    exact fun i => (anchor_day i).1
  · rw [orchestra]
    exact fun _ _ hb z hz => (score hb z hz).stamp
  · intro i
    rw [house]
    exact (view i).glass
  · intro i b hb
    rw [house]
    exact (view i).thirsty (anchorQ base.act i) (fun x => rateQ i b x.1)
      (anchor i) (picks hb) (score hb)

end Finale

end

/-! ## Assembly -/

open HarmonicTransfer

public theorem ovation :
    WStep (FarApart GridOK Depth₂ Badged Lamp RP.Ink VorticityClearance.Display
      Atlas.Premium Atlas.Lateral Atlas.Publish
      FinalInsertion.Settled FinalInsertion.StationLaw ClearAgreement
      MeasureQ TimeStamps MeterLaw)
      (HighQ Damped WideQ : StampsQ) := by
  filter_upwards with p
  intros
  exact ⟨Finale.high, Finale.damped, Finale.wide, Finale.stamps⟩

end PressureFeedback.LeadingFrame.Stamp

end

end OAI.MathematicalPhysics.NavierStokes
