module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Prices
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.PhaseRuleAndSignalFeed
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.CastPrice
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Climate
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.GalleryLaunch
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VR.Sound
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint

/-!
# Displacement and momentum roles from the K plots

Here we supply roles of the final assembly from K: nominal
placements plus the plot variations, across both bookings.
See below for details.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped MovingDomain OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.ChamberPackets.Cast

open Hyperfinite hiding Ang
open Set MovingDomain Filter Topology
open scoped FastCol Matrix Matrix.Norms.Elementwise

open Cadence
open FinalInsertion FinalInsertion.Gallery FinalInsertion.Nominal
open Cargo (PacketField fee)
open VX VX.Theater
open LayerGeneration
open Real (exp)

set_option autoImplicit false

/-!
## Placement through the two tours

* Turn: station and last local leg agree after just a horizontal shift. It
  is cheap for the rough rates; quiet outside the angle region can
  also cross.
* Release: patching positions through the booking, on active labels.
* Onscreen: deployment on deck at every label.
-/

section
variable [Scale] [p : Params]

open ContinuousLinearMap

theorem add_bias {z : Pt} {T : 𝓡 → AsymptoticVector2}
    (h : PositiveOrderJetBound {v | ‖v‖ ≤ exp (-p.B 880)} T (z.2.1 2)
      {v | ‖v‖ ≤ exp (-Relay.horiz)}) (b) :
    PositiveOrderJetBound (cap b) (fun q => (q.1, VV.shift T q.2.1, q.2.2)) z (cap b) := by
  let x : Pt →L[𝓡] AsymptoticVector3 := (fst ..).comp (snd ..)
  let Z := (proj 2).comp x
  have k : PositiveOrderJetBound (cap b) (fun q => q.2.1 2) z {v | ‖v‖ ≤ exp (-p.B 880)} :=
    (cap_id b z).clm Z fun _ hv => hv.1.2 2
  have j := PositiveOrderJetBound.comp (x := z) (f := fun q : Pt => q.2.1 2) h k
    (fun _ a _ b => (IsUltrametricDist.norm_add_le_max ..).trans (max_le a b))
  let lift : AsymptoticVector2 →L[𝓡] Pt := .prod 0 (.prod inj2 0)
  have plus (v : Pt) d : v + lift d = (v.1, v.2.1 + inj2 d, v.2.2) :=
    Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))
  rw [show (fun q : Pt => (q.1, VV.shift T q.2.1, q.2.2)) =
    fun q => q + lift (T (q.2.1 2)) from funext fun _ => (plus _ _).symm]
  refine (cap_id b z).add (j.clm lift (mapsTo_image _ _)) ?_
  rintro v hv _ ⟨d, hd, rfl⟩
  rw [plus]
  refine ⟨⟨hv.1.1, fun i => ?_⟩, hv.2⟩
  refine (IsUltrametricDist.norm_add_le_max (v.2.1 i) (inj2 d i)).trans
    (max_le (hv.1.2 i) ?_)
  split
  · subst i
    change ‖(0 : 𝓡)‖ ≤ _
    rw [norm_zero]
    exact Real.exp_nonneg _
  · exact (norm_le_pi_norm _ i).trans ((norm_inj2 d).trans_le hd)

section
open VV.Run
wvariable GridOK HarmonicTransfer.FarApart

theorem shrink_bias {T : 𝓡 → AsymptoticVector2} {z}
    (h : JetBound {v | ‖v‖ ≤ (second.P * (R₂ nodeV) ^ 2)⁻¹} T z (second.P / exp rNeck)) :
    PositiveOrderJetBound {v | ‖v‖ ≤ exp (-p.B 880)} T z {v | ‖v‖ ≤ exp (-Relay.horiz)} := by
  have e := GridOK.v
  have pos := (Real.exp_pos _).trans_le e.lo
  have d : (fee 812)⁻¹ ≤ (second.P * (R₂ nodeV) ^ 2)⁻¹ :=
    inv_anti₀ (mul_pos (Real.exp_pos _) (pow_pos pos _))
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le e.hi _) (Real.exp_nonneg _)).trans
        (by tfast))
  exact (h.mono_set (P' := {v | ‖v‖ ≤ (fee 812)⁻¹}) (fun _ hv => le_trans hv d)).map.narrow
    (by tfast) (by tfast) (by tfast)

end

wvariable GridOK HarmonicTransfer.FarApart LaunchLabels.AddressOK Playing Floor

theorem turn : Turn := by
  obtain ⟨_, f, _⟩ := (Playing.rolls 0).tour
  have ax : MapsTo (fun x => x 2) arena LaunchLabels.Address.axial :=
    fun _ hx => LaunchLabels.AddressOK.axis (f.range.sub hx)
  refine ⟨RegularOn.id.add ((f.bias.reg.comp (RegularOn.id.apply 2) ax).clm inj2),
    ?_, ?_, fun h => add_bias (shrink_bias (f.bias.jets (ax h))), fun β _ h => f.meet β h⟩
  · intro x hx
    refine f.range.stable hx ?_
    change ‖x + inj2 ((picture.carriage 0).bias (x 2)) - x‖ < _
    rw [add_sub_cancel_left, norm_inj2]
    exact (f.bias.jets (ax hx)).norm.trans_lt (by tfast)
  · intro x hx
    change x + inj2 ((picture.carriage 0).bias (x 2)) = x
    rw [f.bias.zero ⟨f.range.sub (Floor.room (Floor.inner hx)), hx.2⟩, map_zero, add_zero]

end

public theorem turnStep :
    WStep (HarmonicTransfer.FarApart GridOK Floor Playing LaunchLabels.AddressOK) (: Turn) := by
  filter_upwards with p
  intros
  exact turn

section
wvariable Playing Floor Turn Archive FinalInsertion.Footage
  ReferenceMotion.Plate.OnScreen Review Runway

theorem release : Release where
  station β := (Footage.shows.run β).euler.move
  safe a ha z hz := by
    cases a with
    | station => exact Footage.shows.safe z hz
    | localAt i =>
      exact (Archive.slices Footage.shows.spool.toRuns).safe ha z (arena_troupe hz)
  take m i hi β z hz := by
    have h := Floor.room (Floor.inner hz.2)
    refine (sleeve_piece hi β ⟨hz.1.1, hz.2⟩).trans ?_
    rcases hi.lt_or_eq with k | rfl
    · rw [m.leg_of_lt k, Picture.piece, ite_eq_left k]; rfl
    rw [Picture.piece, ite_eq_right (lt_irrefl _)]
    cases m with
    | long => rw [Show.station]; rfl
    | short =>
      have t := Show.short.in_slot hi hz.1
      rw [Show.last_slot] at t
      refine (Turn.replay β (z := z) ⟨t, h⟩).trans ?_
      rw [Turn.here hz.2]
      rfl

end

public theorem releaseStep :
    WStep (Floor Runway Turn Archive FinalInsertion.Footage
      Playing ReferenceMotion.Plate.OnScreen Review)
      (: Release) := by
  filter_upwards
  intros
  exact release

section
open Relay.Helm
wvariable Venue Fitted Aligned Deployed

theorem onscreen : Onscreen where
  W := Fitted.W
  active := Aligned.active
  lanes := Aligned.lanes
  phase := Aligned.phase
  actual β := by
    funext z
    change Theater.actual.Y (_, _, _ + β) = _
    rw [Venue.Y, Aligned.phase, add_sub_cancel_left]
  virtual := Deployed.leaf
  frame β := by
    funext z
    change Theater.actual.F (_, _, _ + β) = _
    rw [Venue.F, Aligned.phase, add_sub_cancel_left]
    rfl
  leaf β := by
    funext z
    change deck.F (_, _, _ + β) = _
    rw [Deployed.F, Picture.frame, back, add_sub_cancel_left]
    rfl
  flux β x := by
    change Theater.actual.η _ = _
    rw [Venue.flux, Deployed.flux, Picture.flux, back, add_sub_cancel_left]
    rfl

end

public theorem onscreenStep :
    WStep (Venue Relay.Helm.Fitted Relay.Helm.Aligned Relay.Helm.Deployed)
      (: Onscreen) := by
  filter_upwards
  intros
  exact onscreen

/-! ## Flood and displacement rates

Rate room on prime legs, holding uniformly even on the K plots.
Reprice first on oversized caps via the position value bound.
Then shrink to actual cap (for the displaced composition through
column incidence). Or differentiate the disc to get the displacement
rates; preserve standard probe spectrum.
-/

section
variable [Scale] [p : Params] [HarmonicTransfer.FarApart]

wvariable Location

theorem over_cap {b z} (h : z ∈ oversized b) : ‖Room.world.da * z.2.2‖ ≤ 1 := by
  refine da_cap fun i => (h.2.2.2 i).trans ?_
  rw [Location.norm_da]
  unfold Relay.Deck.angleRate
  split_ifs <;> first | omega | tfast

theorem held (w : NonlinearStack.World (Fin 19)) {r} (hr : r ∈ Ioc 0 (fee 875))
    (k : Leader.dirs w.bt r ⊆ w.dirs) (e : w.da = Room.world.da) :
    ∀ᶠ b in atTop, oversized b ⊆ w.dirs := by
  filter_upwards [tiny (fee 400) (Real.exp_pos (-w.bt))] with b s z h
  have t := h.1.trans s.le
  -- Borrow their spatial rate; angular instead uses K's common room aperture.
  have g := k (a := (z.1, z.2.1, 0)) ⟨t, (norm_hor_le _).trans h.2.1,
    h.2.2.1.trans (inv_anti₀ hr.1 hr.2),
    fun i => norm_zero.trans_le (inv_nonneg.mpr (VR.angular_pos i).le)⟩
  have angle : ‖w.da * z.2.2‖ ≤ 1 := e.symm ▸ over_cap h
  exact ⟨t, max_le ((le_max_left ..).trans g.2) angle⟩

wvariable GridOK

variable [FinalInsertion.Stage] [Gates] [Marker]

theorem launch (I) {ψ} (h : Script ψ) : Band I (sing ψ) := by
  intro i
  refine Wave.mul (f := fun z => ψ z.2) ⟨?_, ⟨0, VR.bill 854, ?_⟩, ?_, ?_, ?_⟩ (Wave.const _)
  · exact h.reg.comp RegularOn.id.snd (mapsTo_univ ..)
  · intro z _
    exact (h.jet _).comp ((cap_id _ z).clm (ContinuousLinearMap.snd ..)
      (fun _ hv =>
        let h := cap_sub _ hv
        flag_cap ⟨(norm_hor_le _).trans (h.2.1.trans (by tfast)), h.2.2.1.trans (by tfast)⟩
          (over_cap h)))
  · rintro j ⟨t, x, θ⟩ -
    change ψ (x + 0, _) = _
    rw [add_zero, h.period]
  · exact fun _ _ => (h.probe _ trivial).1.1
  · exact fun _ _ _ hx => h.quiet hx.2

end

section
variable [p : Params]
wvariable Floor BufferedCylinder.Hall Encore

/-- Rates plus the uniform cap estimate for passing to variations. -/
structure Rated (a : Leg) (b : ℝ) (Y : PacketField) : Prop where
  band : Band a.slot Y
  jet : ∀ z ∈ seats a.slot, JetBound (oversized b) Y z 1

wvariable HarmonicTransfer.FarApart
variable {a : Leg} {b : ℝ} {Y : PacketField}

theorem rating (w : NonlinearStack.World (Fin 19)) (inside : seats a.slot ⊆ w.S)
    (fat : JetThick (seats a.slot) (oversized b))
    (room : oversized b ⊆ w.dirs)
    (safe : ∀ z ∈ w.S, ‖Y z‖ ≤ 1)
    (h : w.Nice Y) (tame : Tuneful Y w.S) (q : Quietly a.slot Y) :
    Rated a b Y := by
  obtain ⟨_, j⟩ := h.jet
  have reg := h.reg.mono inside
  have k := reg.interp (openSeats a.open_slot Floor.stage).isOpen Subset.rfl fat.step
    (fun z hz => (j z (inside hz)).mono_set room) (fun z hz => safe z (inside hz))
  exact ⟨.mk reg (fun z hz => (k z hz).mono_set (cap_sub _))
    (fun i z hz => h.loops i z (inside hz)) (fun z hz => tame z (inside hz)) q, k⟩

omit [Floor] [FinalInsertion.Stage] in
theorem Rated.squeeze (h : Rated a b Y) {z} (hz : z ∈ seats a.slot) :
    PositiveOrderJetBound (cap b) Y z {v | ‖v‖ ≤ (fee 300)⁻¹} :=
  (((h.jet z hz).toOffset.shrink (cpowN_pos (p.B 400)).ne' (cap_sub b)
    (fun _ hv => scaled (norm_cpowN _).le hv)).mono (by rw [norm_cpowN]; tfast)).toMap

wvariable GridOK Location Runway QMandate PortMandate Depth₂

section
wvariable Archive FinalInsertion.Ready ReferenceMotion.Plate.OnScreen

theorem warm {i} (hi : i ≤ nodeV) (hp : nodeF ≤ i) :
    ∃ b, ∀ w : Warm, w.Spool → Rated (.localAt i) b (w.player i).Y := by
  obtain ⟨b, f, r⟩ := ((Runway.fat (.localAt i)).and
    (held (troupe i) (flash_ok hp) (dirs_extra hi) rfl)).exists
  exact ⟨b, fun _ h => rating _ arena_troupe f r
    (fun z hz => ((Archive.slices h.toRuns).safe hi z hz).here)
    (h.earned hi).playedY.toNice (h.tame hi) (QuietWarm.leg h.toRuns _ hi)⟩

end

wvariable LaunchDepth.Cabinet
  ReferenceMotion.Plate Handoff Return.Baseline Repinning.Base

theorem cool :
    ∃ b, ∀ f : Picture, f.Shows → Rated .station b f.Y := by
  obtain ⟨b, s, r⟩ := ((Runway.fat .station).and
    (held FinalInsertion.floor (flash_ok GridOK.fv.le) dirs_floor rfl)).exists
  exact ⟨b, fun _ h => rating _ Subset.rfl s r (fun z hz => (h.safe z hz).here)
    h.nice h.tame (QuietStation.still h)⟩

wvariable FinalInsertion.Footage ReferenceMotion.Plate.OnScreen Archive FinalInsertion.Ready

theorem flood : Flood where
  position a ha hp := by
    cases a with
    | localAt i =>
      obtain ⟨_, h⟩ := warm ha hp
      exact (h _ Footage.shows.spool).band
    | station =>
      obtain ⟨_, h⟩ := cool
      exact (h _ Footage.shows).band
  launch h I := launch I h

end

section
wvariable Floor BufferedCylinder.Hall Encore HarmonicTransfer.FarApart

/-- Variation inherits rates and probe spectrum. -/
theorem across {a : Leg} {b : ℝ} {Y : 𝓡 → PacketField}
    (h : ∀ z, ‖z‖ < 1 → Rated a b (Y z))
    (d : ∀ x ∈ seats a.slot, Disc (fun z => Y z x)) :
    Band a.slot (Motor.change Y) := by
  have o := openSeats a.open_slot Floor.stage
  have r := fun z hz => (h z hz).band.reg
  have j := Disc.joint o r d
  have u : IsOpen {z : 𝓡 | ‖z‖ < 1} := isOpen_lt continuous_norm continuous_const
  have s : ‖(0 : 𝓡)‖ < 1 := by simp
  have near := u.mem_nhds s
  refine Band.mk (b := b) (C := 1) (Motor.change_reg o.isOpen j) ?_ ?_ ?_ ?_
  · intro x hx
    have eq : Motor.change Y = fun x => dirDerivWithin univ 1 (fun z => Y z x) 0 :=
      funext fun _ => by simp [Motor.change, dirDerivWithin_univ]
    rw [eq]
    exact Disc.cjet_deriv o.isOpen j d hx
      (fun z hz => ((h z hz).jet x hx).mono_set (cap_sub b)) s Relay.Deck.zero_mem_cap
  · exact fun i x hx => EventuallyEq.deriv_eq (mem_of_superset near fun z hz =>
      (h z hz).band.period i x hx)
  · intro x hx i
    let g := Relay.Deck.roll x
    have e : (fun ξ => Relay.Deck.cycle (Motor.change Y) x ξ i) =
        fun ξ => dirDerivWithin univ 1 (fun z => Y z (g ξ) i) 0 := by
      funext ξ
      have k : RegularOn (fun z => Y z (g ξ)) {z | ‖z‖ < 1} :=
        j.comp (RegularOn.id.prod (.const _)) (fun _ hz => ⟨hz, hx.1, hx.2.1, trivial⟩)
      rw [(k.regAt near).cdr.dirDerivWithin_apply]
      change Motor.change Y (g ξ) i = _
      simp [Motor.change, dirDerivWithin_univ]
    rw [e]
    apply StdBandR.cd (F := fun z ξ => Y z (g ξ) i) u _ (fun z hz =>
      ((h z hz).band i).tune x hx) s 1
    exact (j.apply i).comp (RegularOn.id.fst.prod (Relay.Deck.regular_roll.comp
      ((RegularOn.const x).prod RegularOn.id.snd) (mapsTo_univ ..)))
        fun _ hz => ⟨hz.1, hx.1, hx.2.1, trivial⟩
  · exact fun t ht x hx θ η => EventuallyEq.deriv_eq (mem_of_superset near fun z hz =>
      (h z hz).band.quiet t ht x hx θ η)

end

public theorem floodStep :
    WStep (FinalInsertion.Footage Archive ReferenceMotion.Plate.OnScreen
      QMandate PortMandate FinalInsertion.Ready Location
      HarmonicTransfer.FarApart GridOK Depth₂ Floor Runway) (: Flood) := by
  filter_upwards
  intros
  exact flood

/-!
## Displacement

* Short and long K variations both play from an `Offer`: differentiate
  a family of warm runs, optionally with a station continuation.
  The price for extracting this derivative is `r`.
* `raw`: the incident field in the K run has precisely the derivative
  we need. Even through the collar and even on the station gate in
  long runs: the choice of shorter ambient there is harmless, because
  requested incidence is zero through there.
* `reel`: so by `rod` we get the spool formula in each piece, in all
  sections, and the emission variation.
* `bridge`: neighbors agree on displacement, on the receptive labels.
* `runs`: thus any offer fills the roles.
* `parts`: short K actuator variations.
* `guest`: long K variations, with the column-script incidence.
  To get even its symbolic motion estimates on the full station,
  Taylor-expand in position (using small probe displacement).
* `patrons`: retrieve the source variations in the invoice.
-/

section
variable [Scale]

theorem Spun.air {U Ω A τ ψ η Y D h g}
    (s : Spun U Ω A τ ψ η Y D g) (e : ∀ p : Stage, p.1 ∈ U → h p = g p) :
    Spun U Ω A τ ψ η Y D h where
  bar := { s.bar with
    law := fun p hp => by
      rw [s.bar.law p hp, Pi.add_apply, Pi.add_apply, e (MovingDomain.along Y p) hp.1] }
  start := s.start
  beam p hp := by rw [s.beam p hp, e (MovingDomain.along Y p) hp.1]

end

section
wvariable FinalInsertion.Ready

def early := Show.short.duty ∩ Ioi 0.28

wvariable Runway
theorem stint_early {i} (hi : i ≤ nodeV) : stint i ⊆ early :=
  fun _ ht => ⟨((Show.short.slot hi).subset ht).2, (Ready.blue hi).early ht |>.1⟩

end

section
-- data context via explicit wvariables
wvariable Nominal FinalInsertion.Stage Gates BufferedCylinder.Day
  BufferedCylinder.Hall Encore Act LaunchLabels.Address Material.Farm
  LaunchDepth.Cabinet ReferenceMotion.Plate
    FinalInsertion.Room Marker Handoff Repinning.Base Return.Baseline

structure Offer (m : Show) (f : 𝓡 → Picture) (r : 𝓡) (ψ : Shape) (h : Vec) : Prop where
  warm : Warm.Roll (fun z => (f z).toWarm)
  seed : f 0 = picture
  tail : m = .long → Picture.Roll f
  script : ψ = Warm.letter r (fun z => (f z).toWarm)
  letter : Letter ψ
  cheap x : ‖ψ x‖ ≤ m.ticket
  price : ‖r‖ ≤ m.ticket
  silent (p : Stage) : p.1 ∈ early → h p = 0
  air : m = .long →
    r • Motor.change (fun z => Function.uncurry (f z).pack.ambient) = h ∧
    Band FinalInsertion.span (pull .station h)

def part (a : Leg) (f : 𝓡 → Picture) (r : 𝓡) : PacketField :=
  r • Motor.change (a.view ∘ f)

def cast (m : Show) (f : 𝓡 → Picture) (r : 𝓡) : Roles := fun i => part (m.leg i) f r

namespace Offer

variable {m : Show} {f : 𝓡 → Picture} {r : 𝓡} {ψ : Shape} {h : Vec}
  (o : Offer m f r ψ h)
include o

theorem hold z (hz : ‖z‖ < 1) : (f z).toWarm.Runs :=
  (o.warm.spool z hz).toRuns

variable {a : Leg} (watch : a.Watch) (mode : a = .station → m = .long)
include watch mode

section
wvariable Archive ReferenceMotion.Plate.OnScreen

theorem image {z} (hz : z ∈ seats a.slot) :
    BDisc (fun x => a.view (f x) z) 1 := by
  cases a with
  | localAt i =>
    have g := arena_troupe (i := i) hz
    exact ((o.warm.recital watch).y _ g).bdisc fun x hx =>
      ((Archive.slices (o.hold x hx)).safe watch _ g).here
  | station =>
    have c := o.tail (mode rfl)
    exact (c.y z hz).bdisc fun x hx => ((c.shows x hx).safe z hz).here

theorem cost z (hz : z ∈ seats a.slot) : ‖part a f r z‖ ≤ m.ticket := by
  rw [part, Pi.smul_apply, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    ((o.image watch mode hz).norm_deriv_le (by simp))).trans o.price

end

wvariable FinalInsertion.Ready Floor Runway

theorem breeze : Band a.slot (pull a h) := by
  cases a with
  | localAt i =>
    exact fun k => (Wave.const 0).congr
      (openSeats (Leg.open_slot _) Floor.stage).isOpen
      fun _ hz => congrFun (o.silent (_, _) (stint_early watch hz.1)) k
  | station => exact (o.air (mode rfl)).2

wvariable Archive

omit [Floor] in
theorem raw (β) :
    ∃ g, ∃ H : 𝓡 → 𝓡 → Field, (∀ z, ‖z‖ < 1 → SupplementaryPaths.LaunchedMotion a.slot arena pen (t2.start a.no)
      g ((f z).start β) (seat β (a.view (f z))) (H z) 0) ∧
    ∀ p : Stage, p.1 ∈ a.slot →
      h p = r • Motor.change (fun z => Function.uncurry (H z)) p := by
  cases a with
  | localAt i =>
    refine ⟨_, _, fun z hz => (Archive.slices (o.hold z hz)).hop watch β, fun p hp => ?_⟩
    rw [o.silent p (stint_early watch hp)]
    simp [Motor.change]
  | station =>
    have e := mode rfl
    refine ⟨_, _, fun z hz => ((o.tail e).shows z hz).run β, fun p hp => ?_⟩
    by_cases k : p.1 ≤ t2.gate nodeV
    · have ep : p.1 ∈ early :=
        ⟨subset_thicken (Real.exp_pos _) k, Runway.timed.season.margin Runway.timed.le hp.2⟩
      rw [o.silent p ep]
      simp [Motor.change, Function.uncurry, Repinning.Pack.shorter, k]
    · rw [← (o.air e).1]
      simp only [Pi.smul_apply, Motor.change, Function.uncurry,
        Repinning.Pack.shorter, ite_eq_right k]

variable [NearlyInternal.ColKernelTheory]

wvariable Scripted ReferenceMotion.Plate.OnScreen

theorem reel (β) :
    let Y := seat β a.Y
    let D := seat β (part a f r)
    Spun a.slot arena ink (t2.start a.no) (atPhase ψ β) (flux β) Y D h ∧
    ∀ t ∈ a.slot,
      let emit := fun z => SupplementaryPaths.aura arena (seat β (a.view (f z))) t
      ∀ y, r • deriv (fun z => emit z y) 0 =
        beam arena Y (spool (atPhase ψ β) (flux β) Y D) (t, y) := by
  obtain ⟨_, _, w, air⟩ := o.raw watch mode β
  have score : r • Motor.change (fun z => (f z).start β) = atPhase ψ β := by
    rw [o.script]; rfl
  have mark : WaveMatch.spin ((f 0).start β) = flux β := by rw [o.seed]; rfl
  have op : Motor.Pulse arena (fun z => (f z).start β) :=
    fun _ _ => Launch.potential_disc o.warm _
  have s : MovingDomain.Inside arena ink (r • Motor.change (fun z => (f z).start β)) := by
    rw [score]
    exact fun _ _ k =>
      let h := o.letter.support k
      ⟨h.1, .inl h.2⟩
  have g := rod w (a.connected)
    (fun _ hz => (o.image watch mode ⟨hz.1, hz.2, trivial⟩).disc)
    op r Floor.stalls s (by rw [mark]; exact fun _ _ => Scripted.flux)
  rw [score, mark, o.seed] at g
  exact ⟨g.1.air air, g.2⟩

end Offer

end

section
wvariable Act
theorem Show.mode {m : Show} (i) : m.leg i = Leg.station → m = .long := by
  cases m <;> simp [Show.leg]

end

section
wvariable Archive ReferenceMotion.Plate.OnScreen Floor Turn WindingPlacement.Readout₂ Runway

namespace Offer
variable {m : Show} {f : 𝓡 → Picture} {r : 𝓡} {ψ : Shape} {h : Vec}
  (o : Offer m f r ψ h)
include o

theorem bridge {i} (hi : i < nodeV) {t} (ht : ‖t - t2.gate (i + 1)‖ < Cadence.collar)
    {x} (hx : x ∈ ink) (θ) :
    cast m f r i (t, x, θ) = cast m f r (i + 1) (t, x, θ) := by
  let β := θ - Stage.reed.phase x
  have ac := Floor.bright hx
  have mid := Floor.room (Floor.inner ac)
  have dx := arena_disk mid
  have hi' := Runway.timed.le_m hi
  simp only [cast, part, Pi.smul_apply, Motor.change]
  refine congrArg _ (EventuallyEq.deriv_eq ?_)
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
    (show ‖(0 : 𝓡)‖ < 1 by simp)] with z hz
  change (m.leg i).view (f z) _ = (m.leg (i + 1)).view (f z) _
  rw [← unseat_back ((m.leg i).view _), ← unseat_back ((m.leg (i + 1)).view _), m.leg_of_lt hi]
  have g := (Archive.slices (o.hold z hz)).drive.matched (Nat.zero_le _) hi
  refine (g.collision β dx dx
    (g.room β dx (WindingPlacement.Readout₂.receptive hi' ac.2)) t ht).trans ?_
  rcases (show i + 1 ≤ nodeV from hi).lt_or_eq with k | k
  · rw [m.leg_of_lt k]; rfl
  · rw [k]
    cases m with
    | short => rfl
    | long =>
      rw [Show.station]
      have st : t ∈ (LaunchDepth.Track.shortBand t2)
        nodeV := by rw [← k]; exact Runway.timed.collar_short hi ht
      have e := ((Archive.plays ((o.tail rfl).shows z hz)).fit 0).meet β (x := (t, x)) ⟨st, mid⟩
      change _ = (f z).toWarm.leg nodeV β (t, σ x) at e
      rw [Turn.here ac] at e
      exact e.symm

wvariable FinalInsertion.Ready QMandate PortMandate GridOK Location Depth₂ HarmonicTransfer.FarApart

omit [Turn] [WindingPlacement.Readout₂] in
theorem band {a : Leg} (watch : a.Watch) (mode : a = .station → m = .long) (prime : a.prime) :
    Band a.slot (part a f r) := by
  have price : ∃ b, ∀ z, ‖z‖ < 1 → Rated a b (a.view (f z)) := by
    cases a with
    | localAt i =>
      obtain ⟨_, w⟩ := Cast.warm watch prime
      exact ⟨_, fun z hz => w _ (o.warm.spool z hz)⟩
    | station =>
      obtain ⟨_, w⟩ := cool
      exact ⟨_, fun z hz => w _ ((o.tail (mode rfl)).shows z hz)⟩
  obtain ⟨_, w⟩ := price
  exact (across w (fun _ hx => (o.image watch mode hx).disc)).smul _

wvariable Scripted

variable [NearlyInternal.ColKernelTheory]

theorem runs : Runs m ψ (cast m f r) h where
  letter := o.letter
  cheap := o.cheap
  price hi := o.cost (m.watch hi) (Show.mode _)
  spun hi β := by simpa only [cast, m.no hi] using (o.reel (m.watch hi) (Show.mode _) β).1
  tracks hi hw := o.band (m.watch hi) (Show.mode _) (m.prime hi hw)
  air hi := o.breeze (m.watch hi) (Show.mode _)
  silent := fun p hp => o.silent p ⟨hp.1.2, Runway.timed.season.margin (Nat.zero_le _) hp.1.1.2⟩
  match_leg hi _ ht _ hx := o.bridge hi ht hx

end Offer
end

section
wvariable HarmonicTransfer.FarApart Actuate Writes

wvariable Archive ReferenceMotion.Plate.OnScreen Floor Turn
  WindingPlacement.Readout₂ Runway FinalInsertion.Ready Scripted
  QMandate PortMandate GridOK Location Depth₂
variable [NearlyInternal.ColKernelTheory]

theorem parts : Parts := by
  constructor
  intro k hk
  obtain ⟨w, roll, e, l⟩ := Actuate.plot hk
  let f := fun z => {picture with toWarm := w z}
  have o : Offer .short f sparkPrice (spark k) 0 :=
    ⟨roll, by dsimp [f]; rw [e], by simp, l.symm, Writes.fire hk,
      fun x => (Writes.tiny hk x).trans (by tfast),
      by rw [sparkPrice, norm_cpowN]; tfast, fun _ _ => rfl, by simp⟩
  exact ⟨_, o.runs⟩

end

/-! ### Calibration

Line incidence. -/

open ReturnCalibration Coupon

section
wvariable Pillar HarmonicTransfer.FarApart GridOK Runway BufferedCylinder.Dates
open TwoRegionControl

theorem line_silent [VJet.ColFunctions] (c) (z : Stage) (hz : z.1 ∈ early) :
    line c z = 0 := by
  have g : z.1 < tReset := Sloop.half_early (Sloop.early_through
    (Runway.timed.route.to_mono Runway.timed.le le_rfl hz.1))
  have u := ((reset_lt_depart.trans depart_lt_pack).trans pack_lt_place).trans place_lt_back
  have d := (Pillar.column c).pin.incident_eq_zero
    (Pillar.pin ⟨(le_trans (by norm_num [tEnter]) (show 0.28 < z.1 from hz.2).le), (g.trans u).le⟩)
    (g.trans (by norm_num [tReset]))
  exact congrFun d z.2

end

open Surveys

section
wvariable Footage

section
wvariable Repinning.Sales
theorem wind [VJet.ColFunctions] (c) :
    magnify • Motor.change (fun z => Function.uncurry (footage c z).pack.ambient) = line c := by
  funext p
  have h := Repinning.Sales.ambient_tangent (Footage.bid c) p.1 p.2
  rw [Repinning.Pack.incident_smul] at h
  change HasDerivAt _ (magnify⁻¹ • line c p) _ at h
  exact (congrArg _ h.deriv).trans (smul_inv_smul₀ (cpowN_pos _).ne' _)
end

wvariable Pillar Repinning.Purses HarmonicTransfer.FarApart

variable [HarmCol]

theorem bill (c) :
    ∃ P, Repinning.Fair FinalInsertion.dial Repinning.region (bid c).incident P := by
  have h := Footage.survey c
  have d := Footage.dial ▸ Pillar.dial_ok
  obtain ⟨v, t, b⟩ := Repinning.Purses.derive d h.pack (fun z hz =>
    (h.shows z hz).cheap.sub (h.shows 0 (by simp)).cheap d)
  have f := b.smul magnify
  rw [t.unique (Footage.bid c), smul_inv_smul₀ (show magnify ≠ 0 from (cpowN_pos _).ne')] at f
  exact ⟨_, f.fair d⟩

wvariable QMandate PortMandate Depth₂ GridOK Floor Location Runway FinalInsertion.Embarked

open Metric
theorem line_band (c) : Band FinalInsertion.span (pull .station (line c)) := by
  let Y := picture.Y
  have m (z) (hz : z ∈ seats FinalInsertion.span) : (z.1, Y z) ∈ Repinning.region :=
    (Footage.shows.safe _ hz).in_region hz.1.1
  obtain ⟨P, s⟩ := bill c
  have d := Footage.dial ▸ Pillar.dial_ok
  obtain ⟨b, h⟩ := cool
  have u := h _ Footage.shows
  have y := u.band
  obtain ⟨B, k, g⟩ := ((eventually_ge_atTop b).and
    (late (div_pos Ports.horizon_pos d.load_pos))).exists
  change Band FinalInsertion.span (fun z => (bid c).incident z.1 (Y z))
  refine .mk (b := B) (C := P)
    (s.reg.comp (f := fun z : Pt => (z.1, Y z)) (RegularOn.id.fst.prod y.reg)
    (fun z hz => m z hz)) ?_ ?_ ?_
    (fun t ht _ x θ η => congrArg ((bid c).incident t) (y.quiet _ ht _ x θ η))
  · intro z hz
    have t : PositiveOrderJetBound (cap B) Prod.fst z {v | ‖v‖ ≤ FinalInsertion.dial.span z.1} :=
      (cap_id B z).clm (ContinuousLinearMap.fst ..) fun _ hv =>
        hv.1.1.trans (g.le.trans (d.span_lower _))
    have j := ((u.squeeze hz).mono_set (cap_anti k)).mono (Q' := {x | ‖x‖ ≤ Repinning.leeway})
      (fun _ h => le_trans h (show (fee 300)⁻¹ ≤ Repinning.leeway by tfast))
    exact (s.jet _ (m z hz)).comp (f := fun z : Pt => (z.1, Y z)) (t.prod j)
  · intro i z hz
    exact congrArg₂ (bid c).incident (add_zero _) (y.period i z hz)
  · intro z hz i
    have mv : MapsTo (fun x => (z.1, x)) (ball (Y z) Repinning.leeway) Repinning.region := by
      intro v hv
      have a := Repinning.region_move (m z hz) (mem_ball_iff_norm.mp hv).le
      rwa [add_sub_cancel] at a
    refine StdBandR.evaluate (x := Y z) (g := fun x => (bid c).incident z.1 x i)
      (v := Relay.Deck.cycle Y z) (A := P) (a := (fee 706)⁻¹) (by tfast) (by tfast)
      ((s.reg.comp ((RegularOn.const z.1).prod RegularOn.id) mv).apply _) ?_
      (fun j => (y j).tune z hz) (fun ξ => (Embarked.decay z hz ξ).trans (by tfast))
    intro v hv
    exact ((s.jet _ (mv hv)).comp (f := fun x => (z.1, x))
      ((PositiveOrderJetBound.const z.1 (show (0 : 𝓡) ∈ {w | ‖w‖ ≤ FinalInsertion.dial.span z.1} by
        simpa using (d.span_pos z.1).le)).prod
        (.id (show ‖(0 : AsymptoticVector3)‖ ≤ Repinning.leeway by rw [norm_zero]; tfast)
          (fun _ hu => mem_closedBall_zero_iff.mp hu)))).apply i

wvariable Quotes Repinning.Sales BufferedCylinder.Dates
variable [VJet.ColFunctions]

theorem guest (c) : Offer .long (footage c) magnify (letter c) (line c) where
  warm := (Footage.survey c).warm
  seed := Footage.zero c
  tail _ := Footage.survey c
  script := rfl
  letter := Quotes.bid c
  cheap x := ((Quotes.bid c).jet x).norm
  price := by tfast
  silent := line_silent c
  air _ := ⟨wind c, line_band c⟩

end

/-! ### Calibration emissions -/
section
wvariable HarmonicTransfer.FarApart BufferedCylinder.Day BufferedCylinder.Hall
  Encore Act Material.Farm FinalInsertion.Stage

theorem zero_source {t} (ht : t ≤ t2.launch) (a : Picture) : a.source t = 0 := by
  have e : SupplementaryPaths.light₂ 0 t = 0 := by
    by_contra k
    exact (SupplementaryPaths.lighting₂.deploy_after k).not_ge
      (ht.trans (le_add_of_nonneg_right (cpowN_pos _).le))
  rw [Picture.source, e, zero_smul]

end
section
wvariable FinalInsertion.Footage Archive

theorem screening (c) {i} (hi : i ≤ nodeV) {t} (ht : t ∈ Show.long.cut i)
    {z} (hz : ‖z‖ < 1) :
    (footage c z).source t = SupplementaryPaths.light₂ 0 t •
      SupplementaryPaths.aura arena (seat 0 ((Show.long.leg i).view (footage c z))) t := by
  rw [(Archive.plays ((Footage.survey c).shows z hz)).source_patch _ hi t ht.1,
    Picture.piece, Show.leg]
  split <;> rfl

def roles (c) := cast .long (footage c) magnify

wvariable ReferenceMotion.Plate.OnScreen Scripted FinalInsertion.Ready Floor Runway

variable [NearlyInternal.ColKernelTheory]

theorem emissions {c} (o : Offer .long (footage c) magnify (letter c) (line c))
    {i} (hi : i ≤ nodeV) {t} (ht : t ∈ Show.long.cut i) :
    estimate c t = SupplementaryPaths.light₂ 0 t • MovingDomain.freeze
      (castBeam .long (letter c) (roles c) i 0) t := by
  have e := (o.reel (Show.long.watch hi) (Show.mode i) 0).2 t (Show.long.in_slot hi ht)
  funext y
  have a : (fun z => (footage c z).source t y) =ᶠ[𝓝 0] SupplementaryPaths.light₂ 0 t •
      fun z => SupplementaryPaths.aura arena (seat 0 ((Show.long.leg i).view (footage c z))) t y :=
    mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : 𝓡)‖ < 1 by simp)) fun _ hz => congrFun (screening c hi ht hz) y
  rw [Footage.estimate, Pi.smul_apply, Pi.smul_apply, Motor.change, a.deriv_eq,
    deriv_const_smul_field, smul_comm, e y, Pi.smul_apply, castBeam, Runs.spool_eq]
  rfl

wvariable Turn WindingPlacement.Readout₂ Quotes Repinning.Sales GridOK Pillar
  Repinning.Purses HarmonicTransfer.FarApart QMandate PortMandate
    Depth₂ Location FinalInsertion.Embarked BufferedCylinder.Dates
variable [VJet.ColFunctions] [HarmCol]

theorem patrons : Patrons where
  cold ht := by
    rw [Footage.forecast]
    refine ⟨zero_source ht _, fun c => ?_⟩
    rw [Footage.estimate, Pi.smul_apply]
    funext y
    simp [Motor.change, zero_source ht]
  take c :=
    ⟨roles c, (guest c).runs, fun _ hi _ ht => emissions (guest c) hi ht⟩

end

public theorem partsStep [NearlyInternal.ColKernelTheory]
    [HarmCol] :
    WStep (Actuate Writes Quotes Archive FinalInsertion.Footage ReferenceMotion.Plate.OnScreen GridOK
      QMandate PortMandate Depth₂ Location FinalInsertion.Embarked BufferedCylinder.Dates
      Turn Scripted Runway Floor FinalInsertion.Ready
        WindingPlacement.Readout₂ Repinning.Sales Repinning.Purses
      ReturnCalibration.Pillar HarmonicTransfer.FarApart)
      (Parts : Patrons) := by
  filter_upwards
  intros
  exact ⟨parts, patrons⟩

end PressureFeedback.ChamberPackets.Cast

end

end OAI.MathematicalPhysics.NavierStokes
