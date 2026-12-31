module

public import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Cargo
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Thread
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.WakeConstruction.Receipt
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Separated


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Through pulse

The actual wires of a cargo. At small signals, a consistent pulse
through a literal game witnesses actualization at the Col level:
both chamber bakes, and journey-stage calls even for analog deliveries
after multiplying by the signal. We use lane locality.
-/

namespace StableCascade

open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol

namespace ControllerOperation

section
variable [Scale]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Arrow.At.as_call
    {A B : VS} {a : A ⇝ B} {x y}
    (h : a.At x y) : Call a x.val y.val := ⟨h.ok, h.val⟩

lemma Call.both {A B C D E : VS} {a : A ×ₚ B ⇝ D} {b : A ×ₚ C ⇝ E} {u x r y z}
    (h : Call a (u, x) r) (k : Call b (u, y) z) :
    Call (CascadeTransport.both a b) (u, x, y) (r, z) :=
  ⟨⟨h.1, k.1⟩, Prod.ext h.2 k.2⟩

variable [Params] [Width] {d : Dock} {k : Crew}

lemma send_le (t : (Qty k).X) (p : (Batch d k).X) : ‖send k t p‖ ≤ ‖t‖ * ‖p‖ :=
  chad_desc.bound ..

lemma sent_cap {p : (Batch d k).X} (h : ‖p‖ ≤ CascadeTransport.cap) {t} (ht : ‖t‖ ≤ 1) :
    ‖send k t p‖ ≤ CascadeTransport.cap :=
  (send_le t p).trans ((mul_le_of_le_one_left (norm_nonneg _) ht).trans h)

end

private lemma cap_nonneg [Params] : 0 ≤ CascadeTransport.cap := pow_nonneg (Real.exp_pos _).le _

variable [Scale] [Params] [Width] [Gates] [Bid] [Legacy]

/-- Scale the analog signal without disturbing qualification or changing gain. -/
lemma Call.read_scaled {a k x y z b q} (h : Call (Gates.read a k) (x, y, z, b) q)
    {t} (le : ‖t‖ ≤ 1) :
    Call (Gates.read a k) (x, y, z, send k t b) (chad q t) := by
  obtain ⟨ok, rfl⟩ := h
  obtain ⟨m, e, g, v⟩ := Bid.read.mp ok
  rw [chad_comm]
  exact ⟨Bid.read.mpr ⟨m, e, g, sent_cap v le⟩,
    (Legacy.read k (w := (x, 0)) (g := (y, 0)) (h := (z, 0)) m e g).send_val ..⟩

/-- When weather and proxies qualify, can always read zero. -/
lemma read_blank {a k x y z} (m : Mute a x) (e : Faint y) (g : Faint z) :
    Call (Gates.read a k) (x, y, z, 0) 0 :=
  ⟨Bid.read.mpr ⟨m, e, g, norm_zero.trans_le cap_nonneg⟩,
    (Legacy.read k (w := (x, 0)) (g := (y, 0)) (h := (z, 0)) m e g).val_void⟩

end ControllerOperation

namespace CascadeTransport.Fare
open ControllerOperation

variable [Scale] [Params] [Width] {l : Leg} {m : Method l} (f : Fare m) {k : Crew}
include f

lemma call_send {a p q} (c : Call (m.ride k) (a, p) q)
    {t} (ht : ‖t‖ ≤ 1) :
    Call (m.ride k) (a, send k t p) (send k t q) := by
  obtain ⟨h, rfl⟩ := c
  obtain ⟨g, e⟩ := (f.ok ..).mp h
  exact ⟨(f.ok ..).mpr ⟨g, sent_cap e ht⟩, (f.acts (a := (a, 0)) g k).send_val t p⟩

end CascadeTransport.Fare

namespace ControllerOperation.Pulse

open CascadeTransport Width

variable [Scale] [Params] [Width] [Activation.Screens] [Fleet] [Gates]

def action (f : Film) (p : Store.X) :=
  command panel f.lit.val f.y.val (unzip f p)

def post (f : Film) (p : Store.X) :=
  shift panel (f.y.val, f.u.val, unzip f p)

/-- Actualized cargo. -/
def ship (f : Film) (p : Store.X) : Cargo :=
  ⟨f, p, load f p,
    send .queue (post f p) f.mintQ.val,
    send .queue (post f p) f.pass.r.val,
    send .queue (post f p) f.issue.r.val,
    send .analog f.v.val f.mintA.val,
    send .analog f.v.val f.land2.r.l.val⟩

/-- Queue arrival qualifies, including the read. -/
structure Peek (f : Film) (p : Store.X) : Prop where
  ride : (Fleet.a.ride .queue).Ok (f.air0.val, p)
  read : (Gates.read .late .queue).Ok (f.fog.val, f.enter.val, f.flash.val, load f p)

/-- Signals qualify. -/
structure Live (f : Film) (p : Store.X) : Prop where
  u : ‖f.u.val‖ ≤ 1
  v : ‖f.v.val‖ ≤ 1
  post : ‖post f p‖ ≤ 1

variable [Express] [Tests.Instrument] [FrameRegistration.Ops]
  [AmbientField.StageMaps] [WakeConstruction.Palette]
  [Activation.Engine] [PortObservation.Op]
variable {m : Mode} {f : Film} {p : Store.X} (h : Valid m f)
include h

private lemma minus (lit : m.knobs = none) (hp : f.power.val = fullStatic)
    (hu : action f p = f.u.val) (hp' : Peek f p) (e : Live f p) :
    Minus.Bake m.minus (ship f p).minusIn (ship f p).minusOut := by
  let w : Minus.Course :=
    ⟨f.enter.val, f.flash.val, f.exit.l.val, f.cup.val,
     f.micRead.val, unzip f p, f.tray.val, f.dial.val,
     f.pigment.val, f.y.val, f.u.val, f.v.val, post f p,
     f.side.val, f.direct.val⟩
  have l : w.dial.1 = f.lit.val := by
    have v := h.lit.val
    rw [lit] at v
    exact v
  refine ⟨w, ⟨h.enter.as_call, h.surveyL.as_call, h.surveyE.as_call, h.surveyD.as_call,
    h.flash.as_call, h.micRead.as_call, ⟨hp'.read, rfl⟩, h.tray.as_call, h.dial.as_call,
    ?_, ?_, ?_, ?_, rfl,
    h.exit.as_call, h.mintL.as_call, h.mintE.as_call, h.mintD.as_call, h.mintMic.as_call,
    h.mintQ.as_call, h.mintE2.as_call, h.mintD2.as_call, h.mintA.as_call, h.mintSeed.as_call,
    e.u, e.v, e.post⟩,
    Prod.ext h.minus.val rfl⟩
  · rw [l]; exact h.pigment.val
  · rw [l]; exact h.y.val
  · rw [l]; exact hu
  · rw [l, ← hp]; exact h.v.val

private lemma main [Bid] [Legacy] (light : m.override = none) (e : Live f p) :
    Main.Bake m.main (ship f p).mainIn (ship f p).mainOut := by
  let w : Main.Course :=
    ⟨f.enter2.val, f.flash2.val, f.brush.l.val, f.cup2.val, f.dial2.val,
      chad f.analog.val f.v.val, f.wand.val, f.z.val, f.brush.r.val⟩
  refine ⟨w, ⟨h.enter2.as_call, h.surveyE2.as_call, h.surveyD2.as_call, h.flash2.as_call,
    h.dial2.as_call, ?_, h.wand.as_call, ?_, h.brush.as_call⟩, rfl⟩
  · exact h.analog.as_call.read_scaled e.v
  · have hz := h.z.val
    rw [light] at hz
    exact hz

/-- Scale traveling pilot packets along the game; actual cargo and recipe calls. -/
lemma go [Bid] [Legacy] [ExpressLaw] [FleetLaw]
    (lit : m.knobs = none) (light : m.override = none) (hp : f.power.val = fullStatic)
    (hu : action f p = f.u.val) (read : Peek f p) (e : Live f p) :
    Actualized m (ship f p) where
  valid := h
  arrive := h.land.as_call.both ⟨read.ride, rfl⟩
  minus := minus h lit hp hu read e
  main := main h light e
  sail := by
    obtain ⟨a, b⟩ := (both_at ..).mp h.pass
    exact (a.as_call.both (FleetLaw.s.call_send b.as_call e.post) :)
  issue := by
    obtain ⟨a, b⟩ := (both_at ..).mp h.issue
    exact (a.as_call.both (FleetLaw.i.call_send b.as_call e.post) :)
  thru := by
    obtain ⟨a, b⟩ := (both_at ..).mp h.land2
    obtain ⟨b, d⟩ := (both_at ..).mp b
    exact (a.as_call.both
      ((ExpressLaw.thru.call_send b.as_call e.v).both d.as_call) :)

end ControllerOperation.Pulse
end StableCascade

/-!
## The vacant queue

With an empty queue, we may price reading the pocket.
Linearizing this against changing games, the reading is simply a
function of the queue variation (our `unzip`).
These formulas also let us assign a transmission gain when
programming the closed-loop controller.
-/

namespace StableCascade

open Analysis.AsymptoticField RegularStages
open scoped FastCol

namespace ControllerOperation.Pulse

open CapsuleExposure CascadeTransport

variable [p : Params]
wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps Express
  WakeConstruction.Palette Activation.Engine
  PortObservation.Op FleetLaw Bid Legacy

/-- Can call at the empty queue, and ANY variations of exterior
there give just queue variation. -/
structure Empty (f : Film) : Prop where
  arrival (da p) : (Fleet.a.ride .queue).At ((f.air0.val, 0), da, p) (0, load f p)
  reading (dx dy dz p) :
    (Gates.read .late .queue).At
      ((f.fog.val, f.enter.val, f.flash.val, 0), dx, dy, dz, load f p) (0, unzip f p)
  send (t p) : unzip f (send .queue t p) = chad t (unzip f p)
  issue : ‖f.issue.r.val‖ ≤ Budget.fee 940

lemma empty [Separated p] {m f} (h : Valid m f) : Empty f := by
  have g : Fleet.a.gate f.air0.val := ((dispatch0.ok _).mp h.land.ok).1
  have ho : (Fleet.a.ride .queue).Ok (f.air0.val, 0) :=
    (FleetLaw.a.ok ..).mpr ⟨g, norm_zero.trans_le cap_nonneg⟩
  have A (da) := FleetLaw.a.acts (a := (f.air0.val, da)) g .queue
  obtain ⟨m, e, b, -⟩ := Bid.read.mp h.micRead.ok
  have bc := read_blank (k := .queue) m e b
  have R (u v w) :=
    Legacy.read (a := .late) .queue (w := (f.fog.val, u)) (g := (f.enter.val, v))
      (h := (f.flash.val, w)) m e b
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun da p => ⟨ho, Prod.ext (A da).val_void ((A da).vel_void p)⟩
  · intro u v w p
    exact ⟨bc.1, Prod.ext bc.2 ((R u v w).vel_void _)⟩
  · intro t p
    have z : load f (send .queue t p) = send .queue t (load f p) := (A 0).send_val ..
    rw [unzip, z]
    exact (R 0 0 0).send_val ..
  · have c := (ship2_at.mp h.issue).queue
    obtain ⟨ca, cb⟩ := (FleetLaw.i.ok ..).mp c.ok
    rw [← c.val]
    refine (FleetLaw.i.le ca _).trans (cb.trans ?_)
    trop []

end ControllerOperation.Pulse
end StableCascade

/-!
## Dry corridor proof
When v = 0 (in value) and there's no z override, we isolate this
additional route (no analog signal; dependence just on the sky input, not on
a stream of sensed arrivals). We relate the dry route to ordinary
activation recipes and price it, also to first order.
-/

namespace StableCascade.RegularStages.Arrow.Reg
open Analysis.AsymptoticField
variable [Scale] {A B C : VS} {f : A ⇝ B} {g : B ⇝ C} {L : ℝ}

/-- With a cheap first step. -/
lemma pre1 (hg : g.Reg L) (hf : f.Reg 1) : (g.comp f).Reg L :=
  (hg.comp hf).mono (mul_one _).le

lemma post1 (hg : g.Reg 1) (hf : f.Reg L) : (g.comp f).Reg L :=
  (hg.comp hf).mono (one_mul _).le

end StableCascade.RegularStages.Arrow.Reg

namespace StableCascade.ControllerOperation.Call

open Analysis.AsymptoticField RegularStages RegularStages.Arrow

variable [Scale] {A B : VS}

lemma swing {a : A ⇝ B} {x₀ y₀} (h : a.At x₀ y₀) (x : Dot A.X)
    (hx : x.val = x₀.val := by rfl) :
    ∃ v, a.At x (y₀.val, v) :=
  ⟨(a.run x).vel, hx.symm ▸ h.ok, Prod.ext ((congrArg _ hx).trans h.val) rfl⟩

lemma id_at (x : Dot A.X) : (Arrow.id : A ⇝ A).At x x := ⟨trivial, rfl⟩
lemma fst_at (x : Dot (A ×ₚ B).X) : (fst : A ×ₚ B ⇝ A).At x x.l := ⟨trivial, rfl⟩
lemma snd_at (x : Dot (A ×ₚ B).X) : (snd : A ×ₚ B ⇝ B).At x x.r := ⟨trivial, rfl⟩

end StableCascade.ControllerOperation.Call

namespace StableCascade.ControllerOperation.Main

open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport Activation Width Dry
open Arrow Budget Call
open scoped FastCol

variable [Scale] [params : Params] [Width] [Screens] [Gates] [WakeConstruction.Palette]

omit params [Width] [Screens] [Gates] [WakeConstruction.Palette] in
private lemma twice {A B : VS} {L : A.X →L[𝓡] B.X} (h : NearlyInternal L) (r : ‖L‖ ≤ 1) :
    (clm ((2 : 𝓡) • L) : A ⇝ B).Reg 1 :=
  reg_clm _ le_rfl ((NearlyInternalOn.const _).smul h) (by rwa [norm_smul, norm_ofNat_col, one_mul])

private lemma reg [Regular] [WakeConstruction.Cheap] [Separated params] (s p) :
    (dry s p).Reg (fee 929.5) := by
  let r := fee 929.34
  have r₁ : 1 ≤ r := one_le_fee _
  have r₂ : 1 ≤ r * r := one_le_mul_of_one_le_of_one_le r₁ r₁
  have ea : (enterFax p).Reg r :=
    (reg_id.mono r₁).prod
      ((Regular.enter _).reg.pre1 (reg_id.prod (reg_const _)))
  have i : (inspect p).Reg r :=
    ((Regular.survey ..).reg.pre1 (reg_fst.prod (reg_snd.prod (reg_const _)))).prod
      ((Regular.survey ..).reg.pre1 (reg_fst.prod (reg_snd.prod (reg_const _))))
  have eb : (castFax s p).Reg (r * r) :=
    (reg_fst.mono r₂).prod <| (reg_snd.mono r₂).prod <|
    (Regular.flash ..).reg.comp ((reg_fst.mono r₁).prod i)
  have quiet_reg : quiet.Reg 1 := twice (bias_desc _).ni (bias_desc _).norm
  have ep : (post s).Reg r :=
    (reg_fst.mono r₁).prod <|
    (Regular.wand _).reg.prod (quiet_reg.post1 (Regular.dial ..).reg.fst)
  have u : fee 900 ≤ r := by trop []
  have ew : (writer s).Reg (r * r) :=
    (WakeConstruction.Cheap.reg.mono u).comp <|
      ep.pre1 (reg_fst.prod reg_snd.snd)
  have eg : charge.Reg 1 :=
    (reg_fst.plus reg_snd.fst).prod reg_snd.snd
  have ec : (exitFax s).Reg (r * r) :=
    eg.post1 <| ((reg_add.pre1 reg_snd).mono r₂).prod ew
  refine (ec.comp (eb.comp ea)).mono ?_
  trop []

open Gates

private lemma baking [Bid] [Legacy] {s p u} (h : (dry s p).Ok u) :
    Bake s (u, dryPacket p) ((dry s p).out u) := by
  let wall := (enterFax p).out u
  let hall := (castFax s p).out wall
  let desk := (u, hall.2.2)
  let z := ((post s).out desk).2.2
  let ink := (writer s).out hall
  let w : Course := ⟨wall.2, hall.2.2, ink.1, (inspect p).out wall,
    (dial _ s.1).out desk, 0, (wand s.2).out desk, z, ink.2⟩
  refine ⟨w, ?_, rfl⟩
  obtain ⟨⟨ha, hb⟩, hc⟩ := h
  obtain ⟨⟨_, hw⟩, _⟩ := hc
  have finish := hb.2.2
  have ingress := finish.1.2
  have lens := hw.1.2.2
  obtain ⟨mute, first, -⟩ := Bid.survey.mp ingress.1.2
  have second := (Bid.dial.mp lens.2.1.1).2
  exact ⟨⟨ha.2.2, rfl⟩, ⟨ingress.1.2, rfl⟩, ⟨ingress.2.2, rfl⟩, ⟨finish.2, rfl⟩,
    ⟨lens.2.1.1, rfl⟩, read_blank mute first second, ⟨lens.1, rfl⟩, light_zero .., ⟨hw.2, rfl⟩⟩

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps] [Express] [Fleet]
  [Activation.Engine] [PortObservation.Op]

/-- Re-run with fixed sky value but varying sky slope.
The game's analog pilot doesn't figure in the dry route. -/
private lemma played {m f} (hv : Valid m f) (lit : m.override = none)
    (hz : f.v.val = 0) (δ : Sky.X) :
    Call (dryFilm m f) f.sky.val (FilmOut f) ∧
    let a := (f.sky.val, δ)
    let o := (dryFilm m f).run a
    WakeConstruction.Spin m.main f.z.val a (Dot.rest f.land2.val) 0 o.l o.r := by
  let p := f.land2.val
  let sky := (f.sky.val, δ)
  obtain ⟨vd, h₀⟩ := swing hv.enter2 ⦗sky, Dot.rest p.2.2⦘
  let wall := ⦗sky, (f.enter2.val, vd)⦘
  obtain ⟨vl, hL⟩ := swing hv.surveyE2 ⦗sky, wall.r, Dot.rest p.1.1⦘
  obtain ⟨vr, hR⟩ := swing hv.surveyD2 ⦗sky, wall.r, Dot.rest p.1.2⦘
  let mug := (f.cup2.val, vl, vr)
  obtain ⟨vh, hH⟩ := swing hv.flash2 ⦗sky, mug⦘
  let hall := ⦗sky, wall.r, (f.flash2.val, vh)⦘
  let desk := ⦗sky, hall.r.r⦘
  obtain ⟨vw, hW⟩ := swing hv.wand desk
  obtain ⟨vk, hK⟩ := swing hv.dial2 desk
  let vz := (2 : 𝓡) • bias panel vk.1
  let z := (f.z.val, vz)
  obtain ⟨vs, hB⟩ := swing hv.brush ⦗sky, (f.wand.val, vw), z⦘

  have aa : (enterFax p).At sky wall :=
    (id_at _).prod (h₀.comp ⟨⟨trivial, trivial⟩, rfl⟩)
  have hi : (inspect p).At wall mug :=
    Arrow.prod_at_iff.mpr ⟨hL.comp ⟨⟨trivial, trivial, trivial⟩, rfl⟩,
      hR.comp ⟨⟨trivial, trivial, trivial⟩, rfl⟩⟩
  have bs : (castFax m.main p).At wall hall :=
    (fst_at _).prod ((snd_at _).prod (hH.comp ((fst_at _).prod hi)))

  have q : quiet.At (f.dial2.l.val, vk.1) z := by
    have ev := hv.z.val
    rw [lit] at ev
    exact ⟨trivial, Prod.ext ((launch_zero _ hz).symm.trans ev) rfl⟩
  have ps : (post m.main).At desk ⦗sky, (f.wand.val, vw), z⦘ :=
    (fst_at _).prod (hW.prod (q.comp ((fst_at _).comp hK)))
  let last : Dot Out.X := (f.brush.val, vs)
  have ws : (writer m.main).At hall last :=
    hB.comp (ps.comp ⟨⟨trivial, trivial, trivial⟩, rfl⟩)

  let proxy := hall.r.l + hall.r.r
  have plus : (add.comp snd).At hall proxy := ⟨⟨trivial, trivial⟩, rfl⟩
  let out := ⦗proxy + last.l, last.r⦘
  have ch : charge.At ⦗proxy, last⦘ out :=
    ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial⟩, rfl⟩
  have cs : (exitFax m.main).At hall out :=
    ch.comp (plus.prod ws)
  have done : (dryFilm m f).At sky out := cs.comp (bs.comp aa)

  refine ⟨done.as_call, ?_⟩
  dsimp only
  rw [done.2]
  exact ⟨proxy, _, vz, z, last.l,
    ⟨_, mug, _, _, h₀, hL, hR, hH, hW, hK, rfl, rfl⟩, rfl, (add_zero _).symm, hB, rfl⟩

end StableCascade.ControllerOperation.Main

namespace StableCascade.ControllerOperation.Main
open Analysis.AsymptoticField CapsuleExposure

theorem dry_step : WStep
    (CapsuleExposure.Regular Bid Legacy WakeConstruction.Cheap
      Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
      CascadeTransport.Express CascadeTransport.Fleet Activation.Engine PortObservation.Op)
        (: DryLaw) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  constructor
  · exact reg
  · exact baking
  · exact fun hv lit hz => (played hv lit hz 0).1
  · exact fun hv lit hz => (played hv lit hz _).2

end StableCascade.ControllerOperation.Main

end

end OAI.MathematicalPhysics.NavierStokes
