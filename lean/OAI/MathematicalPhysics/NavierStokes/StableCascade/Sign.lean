module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Profile
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Challenge
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Thread
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Shelf
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Signed references

IV CA, GC. At the calibrated green level we build invisible references
for arbitrary pigment sign assignments. Changing the pigment can affect
the dead packets and the pre-visibility water channels, but we have
agreement on live ports and other key channels. This applies at base
**and** for any panel row velocities identified away from the dead packet.

`signed` supplies one near-station fixture per sign assignment.
The CA observation challenge uses a pair of these green plants
(all plus / all minus) to build the sensing reference.
This is an oracle argument, not a change of physical sites.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade
open Analysis.AsymptoticField
open scoped FastCol

namespace RegularStages

/-!
## Programming keys at the hinge

At the invisible home play (`Epoch`), both banks are still using
their GS seed settings, with the late menus played by ticket.
Its public records are on the entropy shelf.
This lets us have the right to promote the early bank now,
while still preparing for later promotion of the late bank.
-/

public section

variable [Scale] [Params] [Width] [Activation.Screens] [Epoch]

class EpochKeys [ControllerOperation.Seeds] : Prop where
  early : Epoch.mode.early = ControllerOperation.Seeds.early
  late : Epoch.mode.late = ControllerOperation.Seeds.late
  ticket : ∃ w : ControllerOperation.Pick Width.panel, Epoch.mode.knobs = some w.select

class EpochStock : Prop where
  minus : (Epoch.film.fog.val, Epoch.film.enter.val, Epoch.film.flash.val,
    Epoch.film.exit.l.val) ∈ ExchangeMoments.Shelf.minus
  main : (Epoch.film.sky.val, Epoch.film.enter2.val, Epoch.film.flash2.val) ∈
    ExchangeMoments.Shelf.main

end

/-! ## Palette guarantees -/

@[expose] public section
open HarmonicTransfer

wvariable Width

/-- Match ports away from the dead packet. -/
structure Live (x y : Rack.X) : Prop where
  k : x.1 = y.1
  j : x.2.1 = y.2.1
  bank : x.2.2.1 = y.2.2.1
  mic : x.2.2.2.1 = y.2.2.2.1

wvariable Width.Poly Width.Sized FarApart

class Palette where
  signed : ca.Sign → Fixture
  inks : ca.Sign → ControllerOperation.Pick Width.panel

export Palette (signed)

def flat (b : Bool) : ca.Sign :=
  Ultra.mk fun _ _ => b

/-- Bit at an aperture sign cell, in CA column coordinates. -/
def post (s : ca.Sign) (i : Ultra (CapsuleExposure.Idx .sign)) (b : Bool) : Prop :=
  Ev j, reprSeq s j (toColumn j (reprSeq i j)) = b

theorem flat_post (b : Bool) (i) : post (flat b) i b :=
  (Ultra.ev_eq (represents_reprSeq (flat b)) (Ultra.represents_mk _)).mono
    fun _ h => congrFun h _

wvariable Activation.Screens

/-- Exposed data independent of signing.
We single out fields relevant to aperture trajectories. -/
structure Agrees (f g : Film) : Prop where
  air0 : f.air0 = g.air0
  air1 : f.air1 = g.air1
  air2 : f.air2 = g.air2
  fog : f.fog = g.fog
  enter : f.enter = g.enter
  flash : f.flash = g.flash
  tray : f.tray = g.tray
  mintMic : f.mintMic = g.mintMic

wvariable Epoch Target Running District Palette

/-- Guarantees for an individual signed reference point `p`. -/
structure Painted (s : ca.Sign) (p : Fixture) : Prop where
  good : p.Good
  green : Green p.mode p.head
  switch : p.panel.1 = 0
  levers : p.panel.2.1 = 0
  k : p.panel.2.2.1 = 0
  j : p.panel.2.2.2.1 = 0
  packet : ((supply p.mode).out p.panel).2.2 = p.panel.2.2.2.2
  residual : ‖(supply p.mode).out p.panel - p.panel.2.2‖ ≤ Real.exp (-Budget.vp 936)
  late : p.mode.late = Epoch.mode.late
  knobs : p.mode.knobs = some (Palette.inks s).select
  main (r) : (p.tape r).main.val = Epoch.film.main.val
  meter (r) : (p.tape r).meter.val = Target.meter
  pigment (r) (i) {b} : post s i b →
    cget (p.tape r).pigment.val i = if b then 1 else -1

/-- Coupling in paired directions. -/
structure Couple (s t : ca.Sign) (x y : Fixture) (r r' : RowVS.X) : Prop where
  live : Live (x.plant.dyn r) (y.plant.dyn r')
  agrees : Agrees (x.tape r) (y.tape r')
  cell (i) {b} : post s i b → post t i b →
    CascadeTransport.dget (x.tape r).exit.r i = CascadeTransport.dget (y.tape r').exit.r i

/-- Cost and coupling signatures under signing. -/
class PaletteLaw : Prop where
  painted s : Painted s (signed s)
  couple s t {r r' : RowVS.X} : r.1 = r'.1 → Live r.2 r'.2 →
    Couple s t (signed s) (signed t) r r'

end

section
wvariable Running

public theorem Fixture.Good.dark {p : Fixture} (h : p.Good) (e : p.panel.1 = 0) (r) :
    (p.tape r).vis = 0 := by
  unfold Film.vis
  rw [h.head]
  change (p.panel.1.1, 0) = _
  rw [e]
  rfl

end
end RegularStages

namespace DeletionComparison
open RegularStages


@[expose] public section
open HarmonicTransfer
open scoped FastNormed

theorem district : WStep (Target Running) (District : Plateau) := by
  filter_upwards
  intros
  let d : District := ⟨fun m x => ∀ f, Valid m f → f.head.val = x → Header m f⟩
  exact ⟨d, ⟨fun hv hg => hg _ hv rfl, id⟩⟩

wvariable Width

/-- Quiet fixture with the given packet. -/
def still (m : Mode) (b : BPort.X) : Fixture :=
  ⟨m, 0, 0, 0, 0, b⟩

theorem still_split (b : BPort.X) : splitPorts (0, 0, b) = (0, 0, b) := by
  have z := map_zero splitPorts
  exact Prod.ext (congrArg (·.1) z) (Prod.ext (congrArg (·.2.1) z) rfl)

wvariable Tests.Instrument

theorem still_head (m : Mode) (b : BPort.X) :
    (still m b).head = (0, 0, 0, 0, b) := by
  have z := map_zero chart
  exact Prod.ext rfl (Prod.ext (congrArg (·.2.1) z)
    (Prod.ext (congrArg (·.2.2.1) z) (Prod.ext (congrArg (·.2.2.2.1) z) rfl)))

wvariable Activation.Screens
variable {f : Film} {m : Mode}

omit [Tests.Instrument] in
theorem quiet_head (q : Quiet f) :
    f.head.val = (0, 0, 0, 0, f.packet.val) := by
  exact Prod.ext (Prod.ext q.vis q.power)
    (Prod.ext (Prod.ext q.x q.u) (Prod.ext q.k (Prod.ext
      (Prod.ext q.j (Prod.ext q.d q.w)) rfl)))

theorem quiet_of_still {b} (h : f.head.val = (still m b).head) : Quiet f := by
  rw [still_head] at h
  exact ⟨congrArg (·.1.1) h, congrArg (·.1.2) h, congrArg (·.2.1.1) h,
    congrArg (·.2.1.2) h, congrArg (·.2.2.1) h, congrArg (·.2.2.2.1.1) h,
    congrArg (·.2.2.2.1.2.1) h, congrArg (·.2.2.2.1.2.2) h⟩

wvariable Running

variable {b : BPort.X}

/-- Exposed values do not know tangent choices. -/
theorem fixed (v : Valid m f) (e : f.head.val = (still m b).head)
    {A : VS} {t} (tap : Offered m A t) (r) :
    (t ((still m b).tape r)).val = (t f).val := by
  have good : (still m b).Good := ⟨f, v, e⟩
  rw [← (tap.hit (good.valid r)).val, ← (tap.hit v).val]
  exact congrArg _ ((congrArg Dot.val (good.head r)).trans e.symm)

theorem still_supply (v : Valid m f) (e : f.head.val = (still m b).head) :
    (supply m).out (still m b).panel = splitPorts f.give.val := by
  have good : (still m b).Good := ⟨f, v, e⟩
  exact (good.tape_out 0).trans (congrArg splitPorts (fixed v e (Running.give m) _))

theorem still_residual (v : Valid m f) (e : f.head.val = (still m b).head) :
    ‖(supply m).out (still m b).panel - (still m b).panel.2.2‖ ≤
    ‖f.give.val - f.port.val‖ := by
  have a : splitPorts f.port.val = (still m b).panel.2.2 :=
    (congrArg (fun x : Head.X => splitPorts x.2.2)
      (e.trans (still_head ..))).trans (still_split ..)
  rw [still_supply v e, ← a, ← map_sub]
  exact (splitPorts.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) norm_splitPorts)

wvariable Plateau

/-- Enter Green at a quiet point from one motion and the panel residual. -/
theorem enter (v : Valid m f)
    (e : f.head.val = (still m b).head)
    (literal : m.override = none)
    (meter : ‖f.meter.val - Target.meter‖ ≤ Real.exp (-0.1 * Budget.vp 936))
    (residual : ‖(supply m).out (still m b).panel - (still m b).panel.2.2‖ ≤
      Real.exp (-0.1 * Budget.vp 936)) :
    Green m (still m b).head := by
  have good : (still m b).Good := ⟨_, v, e⟩
  refine Plateau.green fun g w x => ?_
  have taps := Running.offers m
  refine ⟨quiet_of_still x, literal, ?_, ?_⟩
  · rwa [← fixed w x taps.meter 0, fixed v e taps.meter]
  · intro t ht
    change ‖g.give.val.1 t‖ ≤ _
    have h' := MCad.norm_apply_le
      (MCad.segment (X := Col FrameRegistration.HighJet) 0 1 g.give.val.1) t
    rw [MCad.segment_apply, ite_eq_left ht] at h'
    refine h'.trans ?_
    rw [← fixed w x (Running.give m) 0]
    exact (good.k0 rfl _).trans residual

end

/-!
## The sign stencil

After promotion of the early bank we have the right stencil: zero
base inputs except the packet (tied), same non-packet outputs as at the
hinge, exact metering and main. Signing will preserve this with
possibly changed packet.

For the replay at promotion it's enough to get such a play
with vis zero through variation.
-/

section

wvariable Epoch Target Running

structure Stencil (w : ControllerOperation.Pick Width.panel)
    (m : Mode) (f : Film) (b : BPort.X) : Prop where
  valid : Valid m f
  input : f.head.val = (0, 0, 0, 0, b)
  output : f.give.val = (Epoch.film.give.val.1, Epoch.film.give.val.2.1, b)
  literal : m.override = none
  late : m.late = Epoch.mode.late
  knobs : m.knobs = some w.select
  main : f.main.val = Epoch.film.main.val
  meter : f.meter.val = Target.meter

end

/-!
## Early promotion at the hinge

Program from the calibrated home, still invisible but now realizing
the prescribed actuator metering; no change in the main report.
This uses the early GS replay at the static (zero tangent) input only.
-/

section

wvariable Epochal EpochKeys EpochStock MeterLaw ControllerOperation.EarlyPlay

theorem early : ∃ w m f b, Stencil w m f b ∧ f.vis = 0 := by
  have h : AtHome Epoch.film := Epochal.toAtHome
  obtain ⟨s, f, b, v, input, output, echo, measured⟩ :=
    ControllerOperation.EarlyPlay.replay Target.meter
      Epochal.valid EpochKeys.early h.staticTape h.packet
      (h.toQuiet.v Epochal.valid) h.launch
      MeterLaw.unit EpochStock.minus EpochStock.main
  obtain ⟨w, hw⟩ := EpochKeys.ticket
  rw [quiet_head h.toQuiet] at input
  exact ⟨w, _, f, b,
    ⟨v, congrArg Dot.val input, congrArg Dot.val output, rfl, rfl, hw,
      echo, measured⟩,
    congrArg (·.l.l) input⟩

end

/-!
## Re-signing a palette

IV CA.2, GC. We create the invisible signed fixtures and prove
exact coupling of their live channels in paired directions.

Key is `swap`, on arbitrary invisible directional tapes before solving for
probe rows. Even the dead packets are played in full (there are no
scaled suppressions on dead edges). The only modifications needed beside
pigment and lit channel are in those dead packets and their pre-visibility
splashes, giving another valid transcript.
-/

namespace Sign
open CapsuleExposure CascadeTransport HarmonicTransfer
open scoped DelayedFeedback.FastGL

section

wvariable Width

abbrev Dead (d) := (Batch d .sign).X

def postmark {d} (x : (Side d).X) (p : Dead d) : (Side d).X :=
  (x.1, x.2.1, p)

def postmarkDot {d} (x : Dot (Side d).X) (p : Dot (Dead d)) : Dot (Side d).X :=
  (postmark x.val p.val, postmark x.vel p.vel)

def postmarkQ {d} (x : Dot (SideQ d).X) (p : Dot (Dead d)) : Dot (SideQ d).X :=
  ⦗postmarkDot x.l p, x.r⦘

def send (x : Port.X) (p : Dead .issue) : Port.X :=
  (x.1, x.2.1, postmark x.2.2 p)

def recv (x : Head.X) (p : Dead .issue) : Head.X :=
  (x.1, x.2.1, send x.2.2 p)

def sendDot (x : Dot Port.X) (p : Dot (Dead .issue)) : Dot Port.X :=
  (send x.val p.val, send x.vel p.vel)

def recvDot (x : Dot Head.X) (p : Dot (Dead .issue)) : Dot Head.X :=
  (recv x.val p.val, recv x.vel p.vel)

/-! ## Replacement on a tape -/

section
variable {l : Leg} {m : Method l} {a p q}

theorem side {x y} (h : m.SideAt a x y) (ride : (m.ride .sign).At ⦗a, p⦘ q) :
    m.SideAt a (postmarkDot x p) (postmarkDot y q) :=
  ⟨h.late, h.early, h.data, h.mic, ride⟩

theorem sideQ {x y} (h : m.SideQAt a x y) (ride : (m.ride .sign).At ⦗a, p⦘ q) :
    m.SideQAt a (postmarkQ x p) (postmarkQ y q) :=
  ⟨side h.toSideAt ride, h.queue⟩

/-- Per-leg replacement; also replays the splash, plugged behind zero visibility. -/
theorem exchange [FarApart] {T : VS} {s : Load l .sign ⇝ T ×ₚ Fax}
    (law : Fare m) (spray : SplashLaw m s)
    (old : (m.ride .sign).At ⦗a, p⦘ q)
    {v splash wet} (hv : v = 0)
    (wall : (scaleVis (T ×ₚ Fax)).At ⦗v, splash⦘ wet)
    {x : Dot (Dead (embarks l))} (hx : ‖x.val‖ ≤ cap) :
    ∃ (y : Dot (Dead (lands l))), ∃ z,
      ‖y.val‖ ≤ cap ∧ (m.ride .sign).At ⦗a, x⦘ y ∧
      s.At ⦗a, x⦘ z ∧ (scaleVis (T ×ₚ Fax)).At ⦗v, z⦘ wet := by
  have gate := ((law.ok _ _).mp old.ok).1
  have ok := (law.ok .sign (a.val, x.val)).mpr ⟨gate, hx⟩
  have splash_ok := (spray.ok _).mpr ok
  rw [scaleVis_zero wall hv, hv]
  refine ⟨_, _, (law.le gate _).trans hx, ⟨ok, rfl⟩, ⟨splash_ok, rfl⟩, ?_, scaleVis_dark ..⟩
  exact max_le ((norm_zero).trans_le (Real.exp_pos _).le)
    ((spray.bound splash_ok).trans (show _ ≤ stageFee by trop []))
end

section
wvariable Bid Hush

theorem arrival {fog p enter} (old : (Gates.enter .late).At ⦗fog, p⦘ enter)
    (dark : fog.r = 0) {x : Dot (Dead .accept)} (hx : ‖x.val‖ ≤ cap) :
    (Gates.enter .late).At ⦗fog, x⦘ enter := by
  have new := show (Gates.enter .late).At ⦗fog, x⦘ _ from
    ⟨Bid.minus.mpr ⟨(Bid.minus.mp old.ok).1, hx⟩, rfl⟩
  rwa [Hush.enter old dark, ← Hush.enter new dark]

theorem depart [Credit] {fog p exit}
    (old : Gates.expose.At ⦗fog, p⦘ exit) (velvet : Velvet fog.l.val) (dark : fog.r = 0)
    {x : Dot (Qty .sign).X} (hx : ‖x.val‖ ≤ Cost.Q) :
    ∃ y : Dot (Dead .send), Gates.expose.At ⦗fog, x⦘ ⦗exit.l, y⦘ ∧ ‖y.val‖ ≤ cap := by
  have new := show Gates.expose.At ⦗fog, x⦘ _ from
    ⟨Bid.expose.mpr ⟨(Bid.expose.mp old.ok).1, hx⟩, rfl⟩
  rw [Hush.expose old dark, ← Hush.expose new dark]
  exact ⟨(Gates.expose.run _).r, new, Credit.sign new.ok (congrArg Dot.val dark) velvet⟩
end

wvariable Running
omit [Running]
variable {m : Mode} {f : Film}

theorem film_price [Award] [FarApart] (v : Valid m f) (w : ControllerOperation.Ticket) :
    ‖(w.showInk f).val‖ ≤ Cost.Q := by
  have tray : ‖f.tray.val‖ ≤ 1 := by rw [← Arrow.At.val v.tray]; exact Award.tray v.tray.ok
  have lit : ‖(w.read f).val‖ ≤ 1 :=
    (ResponseSwitch.select w.select).le_of_opNorm_le_of_le (ResponseSwitch.select_norm _)
      ((norm_fst_le _).trans ((norm_fst_le _).trans tray))
      |>.trans (by rw [one_mul])
  exact ((ControllerOperation.pigment_desc _).bound (w.read f).val).trans (lit.trans (by trop []))

theorem glossyDark [AmbientField.Glints] (v : Valid m f) (dark : f.vis = 0) :
    f.fog.r = 0 := (AmbientField.Glints.visible v.fog).trans dark

structure Swap (f g : Film) (inlet outlet : Dot (Dead .issue)) : Prop where
  head : g.head = recvDot f.head inlet
  give : g.give = sendDot f.give outlet
  agrees : Agrees f g
  meter : g.meter = f.meter
  main : g.main = f.main

wvariable Credit Hush Award Bid FleetLaw AmbientField.Glints ControllerOperation.Moves FarApart

/-- Change the ink channel and prescribed dead input packet `x` (fixed in base cap).
We play through departure first to get the issued packet `y`:
unchanged when the input packet is set, so for instance
we can have the *same* dead part both ways.
The rest of the film stays literally unchanged except on the channels
explicitly reset in `g` below; first variations included. -/
theorem swap {w w' : ControllerOperation.Ticket} (v : Valid m f)
    (hw : m.knobs = some w.select) (dark : f.vis = 0)
    (tone : w'.tone = w.tone) (trim : w'.trim = w.trim) :
    ∃ y : Dot (Dead .issue), ‖y.val‖ ≤ cap ∧
      ∀ x : Dot (Dead .issue), ‖x.val‖ ≤ cap →
        ∃ g, Valid (w'.set m) g ∧ Swap f g x y := by
  have ink := ControllerOperation.Moves.sign v hw tone trim
  have fog := glossyDark v dark
  obtain ⟨out, exit, cap_out⟩ := depart v.exit
    (AmbientField.Glints.velvet v.fog) fog (film_price v w')
  have leg1 := ship1_at.mp v.pass
  have leg2 := ship2_at.mp v.issue
  have leg0 := ship0_at.mp v.land
  obtain ⟨mail, z1, cap_mail, mailer, s1, w1⟩ :=
    exchange FleetLaw.s FleetLaw.splash1 leg1.sign dark v.wet1 cap_out
  obtain ⟨y, z2, cap_y, issuer, s2, w2⟩ :=
    exchange FleetLaw.i FleetLaw.splash2 leg2.sign dark v.wet2 cap_mail
  refine ⟨y, cap_y, ?_⟩
  intro x cap_x
  obtain ⟨land, z0, cap_land, lander, s0, w0⟩ :=
    exchange FleetLaw.a FleetLaw.splash0 leg0.sign dark v.wet0 cap_x
  let g := { f with
    lit := w'.read f
    pigment := w'.showInk f
    exit := ⦗f.exit.l, out⦘
    pass := postmarkQ f.pass mail
    issue := postmarkQ f.issue y
    head := recvDot f.head x
    land := postmarkDot f.land land
    splash0 := z0
    splash1 := z1
    splash2 := z2 }
  refine ⟨g, ?_, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩⟩
  exact { v with
    lit := ink.lit
    pigment := ink.pigment
    y := ink.y
    v := ink.v
    exit := exit
    pass := ship1_at.mpr (sideQ leg1 mailer)
    issue := ship2_at.mpr (sideQ leg2 issuer)
    land := ship0_at.mpr (side leg0 lander)
    enter := arrival v.enter fog cap_land
    splash0 := s0
    splash1 := s1
    splash2 := s2
    wet0 := w0
    wet1 := w1
    wet2 := w2 }

end

/-! ## Choosing ink -/
section

open ResponseSwitch (app app_represents)
open Width

wvariable Width

abbrev Cell := Ultra (Idx .sign)
abbrev Bank := ResponseSwitch.Table .late panel
abbrev paint (t : Bank) (w : ControllerOperation.Ticket) :=
  ControllerOperation.pigment panel (w.lit t)

omit [Params] in
theorem pal_equ {w w' : ControllerOperation.Ticket} (t : Bank) {i : Cell}
    (e : app w.ink i = app w'.ink i) :
    cget (paint t w) i = cget (paint t w') i := by
  rw [(w.ink_plays t).get i, (w'.ink_plays t).get i, e]

omit [Params] in
theorem flat_ink {t : Bank} (h : ControllerOperation.Adjustable t) (b : Bool) :
    ∃ c : ControllerOperation.Ink panel, ∀ w : ControllerOperation.Ticket, w.ink = c → ∀ i,
      cget (paint t w) i = (if b then 1 else -1) := by
  let x : (ControllerOperation.Sign panel).X := ColArray.ofFn fun _ => if b then 1 else -1
  have get i : cget x i = (if b then 1 else -1) :=
    congrFun (ColArray.cget_ofFn (NearlyInternalOn.const _)) i
  have hx : ControllerOperation.Within x := fun i => by rw [get]; split <;> simp
  obtain ⟨c, hc⟩ := h.ink hx
  exact ⟨c, fun w hw i => by rw [paint, hc w hw, get]⟩

wvariable Width.Poly Width.Sized FarApart

structure Press (t : Bank) (w : ControllerOperation.Ticket)
    (inks : ca.Sign → ControllerOperation.Ticket) : Prop where
  tone s : (inks s).tone = w.tone
  trim s : (inks s).trim = w.trim
  mark s i {b} : post s i b → cget (paint t (inks s)) i = if b then 1 else -1
  match_ink s u i {b} :
    post s i b → post u i b → app (inks s).ink i = app (inks u).ink i

theorem press {t : Bank} (h : ControllerOperation.Adjustable t) (w : ControllerOperation.Ticket) :
    ∃ inks, Press t w inks := by
  choose c hc using flat_ink h
  -- Reassemble column by column: it's crucial to reuse the local
  -- selector for an unchanged sign bit, not just the same ink value.
  let inks (s : ca.Sign) : ControllerOperation.Ticket :=
    { w with ink := Ultra.mk fun j i => reprSeq (c (reprSeq s j (toColumn j i))) j i }
  have eq (s : ca.Sign) (i : Cell) (b : Bool) (p : post s i b) :
      app (inks s).ink i = app (c b) i :=
    Eq.trans (Eq.symm (app_represents (Ultra.represents_mk _) (represents_reprSeq i))) <|
      Ultra.mk_eq_mk.mpr (p.mono fun _ bit => by rw [bit]; rfl)
  refine ⟨inks, fun _ => rfl, fun _ => rfl, ?_,
    fun s u i b p q => (eq s i b p).trans (eq u i b q).symm⟩
  intro s i b p
  exact (pal_equ t (eq s i b p)).trans (hc b { w with ink := c b } rfl i)
end

/-! ## Paired tapes -/

section
wvariable Width Tests.Instrument

/-- Chart respects live coordinates. -/
theorem chart_live {r r' : RowVS.X}
    (e : r.1 = r'.1) (live : Live r.2 r'.2) :
    recv (chart (injectRow r)) r'.2.2.2.2.2 = chart (injectRow r') := by
  rcases r with ⟨a,k,j,b,u,p⟩
  rcases r' with ⟨a',k',j',b',u',p'⟩
  rcases live with ⟨ek, ej, eb, eu⟩
  dsimp only at e ek ej eb eu
  subst a' k' j' b' u'
  rfl

wvariable Running
open ResponseSwitch (app)

omit [Running] in
theorem plays {m f} {w : ControllerOperation.Ticket} (v : Valid (w.set m) f) :
    f.pigment = (paint f.tray.l.l.val w, paint f.tray.l.l.vel w) := by
  rw [← Arrow.At.run v.pigment, ← ControllerOperation.read_at v (w := w) rfl]
  rfl

omit [Running] in
theorem cell [Hush] [AmbientField.Glints] {m f g} {w w' : ControllerOperation.Ticket}
    (v : Valid (w.set m) f) (u : Valid (w'.set m) g)
    (dark : f.vis = 0) (agree : Agrees f g)
    (i : Cell) (e : app w.ink i = app w'.ink i) :
    dget f.exit.r i = dget g.exit.r i := by
  have hv : cget f.pigment.val i = cget g.pigment.val i := by
    rw [plays v, plays u, agree.tray]
    exact pal_equ _ e
  have hd : cget f.pigment.vel i = cget g.pigment.vel i := by
    rw [plays v, plays u, agree.tray]
    exact pal_equ _ e
  have exit : Gates.expose.At ⦗f.fog, g.pigment⦘ g.exit := by rw [agree.fog]; exact u.exit
  have lane := Hush.lane i v.exit exit (glossyDark v dark) hv hd
  exact Prod.ext lane.1 lane.2

def ref (m : Mode) (b : BPort.X) (w : ControllerOperation.Ticket) (p : Dead .issue) : Fixture :=
  still (w.set m) (postmark b p)

variable {m : Mode} {b : BPort.X} {w w' : ControllerOperation.Ticket} {p q : Dead .issue}
  {r r' : RowVS.X}

wvariable PanelLaw Width.Poly Width.Sized
wvariable Credit Hush Award Bid FleetLaw AmbientField.Glints ControllerOperation.Moves FarApart

/-- Coupling despite prescribing BOTH input rows. Perform the swap with
desired dead arrival packet (read from the second play, hence allowed);
we get the right input (see `chart_live`) so it must be the second play. -/
theorem pair {s t : ca.Sign}
    (h : (ref m b w p).Good) (k : (ref m b w' q).Good)
    (tone : w'.tone = w.tone) (trim : w'.trim = w.trim)
    (lanes : ∀ i {b}, post s i b → post t i b → app w.ink i = app w'.ink i)
    (e : r.1 = r'.1) (live : Live r.2 r'.2) :
    Couple s t (ref m b w p) (ref m b w' q) r r' := by
  have v := h.valid r
  have u := k.valid r'
  have dark := h.dark rfl r
  have leg := ship0_at.mp u.land
  obtain ⟨_, _, sw⟩ := swap v rfl dark tone trim
  obtain ⟨g, vg, hg⟩ :=
    sw ((ref m b w' q).tape r').packet.r.r ((FleetLaw.a.ok ..).mp leg.sign.ok).2
  have eq : g = (ref m b w' q).tape r' := by
    refine k.eq_tape vg (hg.head.trans ?_)
    unfold Film.packet Film.port
    rw [h.head, k.head, ref, ref, still_head, still_head]
    exact Prod.ext rfl (chart_live e live)
  subst g
  refine ⟨?_, hg.agrees, fun i _ a b => cell v u dark hg.agrees i (lanes i a b)⟩
  rw [h.dyn, k.dyn, hg.give]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

/-! ## Paying each signed reference -/

theorem replace_packet {X Y Z : Type} [Sub X] [Sub Y] [AddGroup Z]
    (x y : X × Y × Z) (b : Z) (tied : x.2.2 = y.2.2) :
    (x.1, x.2.1, b) - (y.1, y.2.1, b) = x - y :=
  Prod.ext rfl (Prod.ext rfl ((sub_self b).trans (sub_eq_zero.mpr tied).symm))

section
wvariable Running Epoch Target

variable {w w' : ControllerOperation.Ticket} {m : Mode} {f : Film} {b : BPort.X}

omit [Running] in
theorem re_sign [Credit] [Hush] [Award] [Bid] [FleetLaw]
    [AmbientField.Glints] [ControllerOperation.Moves] [FarApart]
    (h : Stencil w m f b) (dark : f.vis = 0)
    (tone : w'.tone = w.tone) (trim : w'.trim = w.trim) :
    ∃ p g, Stencil w' (w'.set m) g (postmark b p) ∧ g.tray.val = f.tray.val := by
  -- This time we use a swap *choosing* the input, to freeze a new reference.
  obtain ⟨y, hy, sw⟩ := swap h.valid h.knobs dark tone trim
  obtain ⟨g, v, k⟩ := sw y hy
  refine ⟨y.val, g,
    ⟨v, ?_, ?_, h.literal, h.late, rfl,
      by rw [k.main, h.main],
      by rw [k.meter, h.meter]⟩, by rw [k.agrees.tray]⟩
  · exact (congrArg Dot.val k.head).trans (congrArg (recv · y.val) h.input)
  · exact (congrArg Dot.val k.give).trans (congrArg (send · y.val) h.output)

wvariable Epochal

omit [Running] in
/-- The first-epoch residual applies even with packet changed. -/
theorem cost (h : Stencil w m f b) :
    ‖f.give.val - f.port.val‖ ≤ Real.exp (-Budget.vp 936) := by
  have home : AtHome Epoch.film := Epochal.toAtHome
  have e : f.port.val = (Epoch.film.port.val.1, Epoch.film.port.val.2.1, b) := by
    have hi := quiet_head home.toQuiet
    unfold Film.port
    change f.head.val.2.2 = (Epoch.film.head.val.2.2.1, Epoch.film.head.val.2.2.2.1, b)
    rw [h.input, hi]
  have eq : f.give.val - f.port.val = Epoch.film.give.val - Epoch.film.port.val := by
    rw [e, h.output]
    exact replace_packet _ _ _ home.packet
  exact eq ▸ home.residual

wvariable Palette Plateau

theorem painted (s) (h : Stencil (Palette.inks s) m f b)
    (mark : ∀ i {bit}, post s i bit → cget f.pigment.val i = if bit then 1 else -1) :
    Painted s (still m b) := by
  have e : f.head.val = (still m b).head := h.input.trans (still_head ..).symm
  have good : (still m b).Good := ⟨_, h.valid, e⟩
  have out := still_supply h.valid e
  have bound := (still_residual h.valid e).trans (cost h)
  have green := enter h.valid e h.literal
    (by rw [h.meter, sub_self, norm_zero]; positivity) (bound.trans (by trop []))
  have same {A : VS} {t} (ht : Offered m A t) (r) :
      (t ((still m b).tape r)).val = (t f).val :=
    fixed h.valid e ht r
  have tap := Running.offers m
  refine ⟨good, green, rfl, rfl, rfl, rfl, ?_, bound, h.late, h.knobs,
    fun r => (same tap.main r).trans h.main, fun r => (same tap.meter r).trans h.meter, ?_⟩
  · change ((supply m).out _).2.2 = b
    rw [out, h.output]
    rfl
  · intro r i bit p
    rw [same tap.pigment]
    exact mark i p

end

public theorem palette :
    WStep (Running PanelLaw Plateau Epochal EpochKeys
      EpochStock MeterLaw ControllerOperation.EarlyPlay
      Credit Hush Award Bid FleetLaw AmbientField.Glints
        ControllerOperation.Moves FarApart Width.Poly Width.Sized)
      (Palette : PaletteLaw) := by
  filter_upwards
  intros
  obtain ⟨w, m, f, b, h, dark⟩ := early
  obtain ⟨inks, ink⟩ := press (ControllerOperation.Moves.adjust h.valid) w
  choose p g stencil tray using fun s => re_sign h dark (ink.tone s) (ink.trim s)
  let pal : Palette := ⟨fun s => ref m b (inks s) (p s), inks⟩
  have color s : Painted s (signed s) := by
    refine painted s (stencil s) ?_
    intro i bit hi
    rw [plays (stencil s).valid]
    change cget (paint (g s).tray.val.1.1 (inks s)) i = _
    rw [tray s]
    exact ink.mark s i hi
  refine ⟨pal, color, fun s t => ?_⟩
  exact pair (color s).good (color t).good
    ((ink.tone t).trans (ink.tone s).symm)
    ((ink.trim t).trans (ink.trim s).symm) (ink.match_ink s t)

end Sign
end DeletionComparison
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
