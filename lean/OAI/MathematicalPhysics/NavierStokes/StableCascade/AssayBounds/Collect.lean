module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Bills
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Gouache
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
import OAI.MathematicalPhysics.NavierStokes.StableCascade.Ball.Weave.Slice
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Collecting the fares

Paper IV GI. Price a sweep at a Green play of the game, for the Main
and other-chamber velocity reads and the issuing packets.

* Ingress estimates through arrival at Main (including exact silence).
* Present the bill: Main charges.
* Superpose for free-space estimates.
* Final trip.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

/-!
## Composing tangents through the Main chamber

The Main response takes three inputs: cargo velocity, climate velocity
and metered launch insertion. Follow the stage equations; at launch,
instead of the usual stage, inject the given tangent after the
differentiated literal bias. Use push linearity *at this play* to get
a continuous linear response. On the actual column at a green play
the insertion equals the meter matrix applied to the u control,
by the exact Firmware identity (`ControllerOperation.quiet_deriv`).
-/

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol

noncomputable section

variable [Scale]

/-- Tangent as a function of the sharp inputs, reproducing the actual wire. -/
private structure Wire (C : VS) (c : C.X) (B : VS) (b : Dot B.X) where
  T : C.X →L[𝓡] B.X
  map : T c = b.vel

namespace Wire
variable {C : VS} {c : C.X} {A B : VS} {a : Dot A.X} {b : Dot B.X}

private def dot (u : Wire C c A a) (x : C.X) : Dot A.X := (a.val, u.T x)

private def pair (u : Wire C c A a) (v : Wire C c B b) : Wire C c (A ×ₚ B) ⦗a, b⦘ :=
  ⟨u.T.prod v.T, Prod.ext u.map v.map⟩

private def l {p} (w : Wire C c (A ×ₚ B) p) : Wire C c A p.l :=
  ⟨(ContinuousLinearMap.fst _ _ _).comp w.T, congrArg Prod.fst w.map⟩

private def r {p} (w : Wire C c (A ×ₚ B) p) : Wire C c B p.r :=
  ⟨(ContinuousLinearMap.snd _ _ _).comp w.T, congrArg Prod.snd w.map⟩

private lemma step {F : A ⇝ B} {L}
    (reg : F.Reg L) (h : F.At a b) (w : Wire C c A a) :
    ∃ v : Wire C c B b, ∀ x, F.At (w.dot x) (v.dot x) := by
  obtain ⟨d, hd, -⟩ := reg.slope h.ok
  have map : d (w.T c) = b.vel := by rw [w.map, ← hd, h.vel]
  exact ⟨⟨d.comp w.T, map⟩, fun x => ⟨h.ok, Prod.ext h.val (congrFun hd (w.T x))⟩⟩

end Wire

variable [Params] [Width] [Activation.Screens]
    [AmbientField.StageMaps] [Gates] [WakeConstruction.Palette] [Activation.Engine]

/-- Response input on the actual column. -/
def current (f : Film) : Current.X :=
  (f.land2.vel, f.feed.vel, cmat f.meter.val f.u.vel)

variable [Tests.Instrument] [FrameRegistration.Ops]
  [CascadeTransport.Express] [CascadeTransport.Fleet] [PortObservation.Op]
    {m : Mode} {f : Film}

/-- Main chamber response reproducing the actual variation. -/
lemma reed [Width.Poly] (h : Valid m f)
    (reg : Calls m (fun F _ _ => F.Reg stageFee))
    (mode : m.override = none) (hu : f.u.val = 0)
    (hp : f.power = 0) (wall : f.envWall = 0) :
    ∃ T, OnReed m f T ∧ T (current f) = SmTime.trace f.main.vel := by
  have hw : PolyCard (fun i => (Width.panel i).U) := by
    simp only [PolyCard, ResponseSwitch.Dim.U, Fintype.card_fin]
    exact Width.Poly.u
  have hz := h.z
  change (ControllerOperation.launch _ m.override).At _ _ at hz
  rw [mode] at hz
  have meter := ControllerOperation.quiet_deriv _ hw _ _ _ _ _ _ _ _ _ h.v hz h.meter hu
    (congrArg Dot.val hp) (congrArg Dot.vel hp)

  let ξ : Dot WakeConstruction.Cue.X := (0, (current f).2.2)
  let start : Wire Current (current f) Current ⦗f.land2, f.feed, ξ⦘ :=
    ⟨ContinuousLinearMap.id _ _, rfl⟩
  let v := start.l
  let z₀ := start.r.r
  let W : Wire Current (current f) AmbientField.Wall 0 := ⟨0, rfl⟩
  have H : AmbientField.StageMaps.main.At ⦗f.feed, 0⦘ f.air := by rw [← wall]; exact h.air
  obtain ⟨a, ha⟩ := Wire.step reg.air H (start.r.l.pair W)
  let s := a.l
  obtain ⟨e, he⟩ := Wire.step reg.enter2 h.enter2 (s.pair v.r.r)
  obtain ⟨u, hu'⟩ := Wire.step reg.surveyE2 h.surveyE2 (s.pair (e.pair v.l.l))
  obtain ⟨y, hy⟩ := Wire.step reg.surveyD2 h.surveyD2 (s.pair (e.pair v.l.r))
  obtain ⟨p, hp'⟩ := Wire.step reg.flash2 h.flash2 (s.pair (u.pair y))
  obtain ⟨w, hw'⟩ := Wire.step reg.wand h.wand (s.pair p)
  obtain ⟨d, hd⟩ := Wire.step reg.dial2 h.dial2 (s.pair p)

  -- Inject the given insertion (third input) after differentiated bias.
  let z : Wire Current (current f) WakeConstruction.Cue f.z :=
    ⟨(2 : 𝓡) • ((ControllerOperation.bias Width.panel).comp d.l.T) + z₀.T, by
      change (2 : 𝓡) • ControllerOperation.bias _ (d.l.T _) + _ = _
      rw [d.l.map]
      exact meter.symm⟩
  obtain ⟨b, hb⟩ := Wire.step reg.brush h.brush (s.pair (w.pair z))
  obtain ⟨r, hr⟩ := Wire.step reg.burn h.burn (b.r.pair a.r)
  obtain ⟨t, ht⟩ := Wire.step reg.main h.main (e.pair (p.pair (b.l.pair r)))
  -- Return this last wire (after trace); for each probe triple we still
  -- owe the intermediate witnesses and exact identities.
  refine ⟨SmTime.trace.comp t.T, ?_, congrArg SmTime.trace t.map⟩
  intro x
  have sp : WakeConstruction.Spin m.main f.z.val (s.dot x) (v.dot x) x.2.2
      (e.dot x + p.dot x + b.l.dot x) (b.r.dot x) :=
    ⟨_, w.dot x, _, z.dot x, b.l.dot x,
      ⟨e.dot x, ⦗u.dot x, y.dot x⦘, p.dot x, d.dot x, he x, hu' x, hy x, hp' x,
        hw' x, hd x, rfl, rfl⟩,
      rfl, rfl, hb x, rfl⟩
  refine ⟨s.T x, a.r.T x, e.T x + p.T x + b.l.T x, b.r.T x, r.T x, ha x, sp, hr x, ?_⟩
  exact congrArg SmTime.trace (ht x).vel.symm

end
end StableCascade.AssayBounds

namespace StableCascade.AssayBounds
open Analysis.AsymptoticField RegularStages Ball FrameRegistration PacketTravel Set
open PressureLaw (cost)
open scoped FastCol DelayedFeedback.FastGL

noncomputable section

/-! ## Auxiliary -/

section
wvariable HarmonicTransfer.FarApart

omit [Scale] in
lemma fee_sharp : CascadeTransport.sharpFee ≤ cargo 5.3 := by trop []

omit [Scale] in
lemma foam_fee : PressureLaw.cost 898.8 ≤ CascadeTransport.q := by trop []

omit [HarmonicTransfer.FarApart] in
lemma no_day {l : Leg} (hl : l ≠ .issue) (a : CascadeTransport.Atlas l) (F : CapsuleExposure.Fax.X) :
    CascadeTransport.ClearDay a F := by
  refine ⟨fun e => (hl e).elim, ?_⟩
  intro h _ t _ s _
  have zero (x) : CascadeTransport.mark l F t x =
    0 := by cases l <;> first | rfl | exact (hl rfl).elim
  rw [zero, norm_zero]
  exact (Real.exp_pos _).le

section

wvariable Sea PacketTravel.Reservation PacketTravel.Direct Airspace.SeaLaw Airspace.Permit

lemma clear_day {F : CapsuleExposure.Fax.X} (hs : Sep (SmTime.trace F) (PressureLaw.cost 898.8))
    (hb : AmbientField.Blend F) : CascadeTransport.ClearDay (.late .issue) F := by
  refine ⟨fun _ => hb, ?_⟩
  intro h o t ht s hs'
  rw [CascadeTransport.Atlas.late_eq o]
  rcases h with _ | i
  · cases o.mpr rfl
  have nt : t ∈ Ico 0 (1 : Hyper ℝ) := by
    refine ⟨le_trans ?_ ht.1, ht.2⟩
    transfer i
    norm_num [Leg.start]
  apply le_trans _ foam_fee
  apply hs t nt
  rw [Airspace.SeaLaw.water]
  exact (Airspace.Permit.released.clear i hs' (t := t) ⟨ht.1, ht.2.le⟩).center

end

wvariable Width.Poly Sea

lemma combine (L : RowVS.X →L[𝓡] PortObservation.Tape)
    (one : ∀ (c : Row) l, Column purse c l → Sep (L c) collected.sea)
    (c : Row) (hc : Mega purse c) :
    Sep (L c) (PressureLaw.cost 898.8) := by
  refine Weave.superpose (B := BPort) (Real.exp_pos _).le
    (fun x => Sep (L x) (PressureLaw.cost 898.8)) ?_ ?_ c hc
  · intro b l hb
    rw [map_smul]
    exact (one b l hb).smul _ (by trop [])
  · intro a b ha hb
    rw [map_add]
    exact ha.add hb

end

section
wvariable Tests.Weight Width.Poly

lemma special {c : Row} (p : Special purse c) :
    Ball.Quiet Tests.left c.k ∧ c.b = 0 := by
  rcases p with h | h | ⟨-, -, ⟨q, -⟩, -, -, -, b⟩
  · rw [h.k0 (by simp)]
    exact ⟨fun _ _ => MCad.zero_apply _, h.b0 (by simp)⟩
  · rw [h.k0 (by simp)]
    exact ⟨fun _ _ => MCad.zero_apply _, h.b0 (by simp)⟩
  · exact ⟨q, b⟩

end

/-! ## Tripod -/

/-- Zero tangent on this wire. -/
def Still {X : Type} [Zero X] (x : Dot X) : Prop := x.vel = 0

section
variable {X Y : Type} [Zero X] [Zero Y]

lemma Still.pair {x : Dot X} {y : Dot Y} (h : Still x) (k : Still y) :
    Still ⦗x, y⦘ := Prod.ext h k

lemma Still.l {x : Dot (X × Y)} (h : Still x) : Still x.l := congrArg Prod.fst h

lemma Still.r {x : Dot (X × Y)} (h : Still x) : Still x.r := congrArg Prod.snd h

lemma still [Scale] {A B : VS} {F : A ⇝ B} {x y L} (reg : F.Reg L)
    (h : F.At x y) (k : Still x) : Still y := by
  unfold Still at *
  rw [← h.vel, reg.push h.ok, k, map_zero]

end

wvariable Plateau Width.Poly

/-- Standing hypotheses for this file's estimates. -/
structure Tripod (m : Mode) (f : Film) (c : Row) : Prop where
  valid : Valid m f
  green : Green m f.head.val
  sweep : Sweep c f

namespace Tripod
variable {m : Mode} {f : Film} {c : Row} (h : Tripod m f c)
include h

lemma header : Header m f :=
  Plateau.header h.valid h.green

lemma quiet : RegularStages.Quiet f := h.header.toQuiet

lemma dry : Dry f := h.valid.dry (Prod.ext h.quiet.vis h.sweep.vis)

/-! ## Silent ingress -/

section
wvariable Cash TangentLaw Running

/-- Exact zero, just by following pushes through the earlier stages.
In particular the cargo input at Main has zero tangent. -/
lemma silent (hc : Ball.Quiet Tests.left c.k) (hb : c.b = 0) :
    Still f.other ∧ Still f.land2 ∧ Quiet f.feed.vel := by
  have v := h.valid
  have sw := h.sweep
  obtain ⟨me, fo, q⟩ := Cash.quiet hc (sw.look h.quiet v)
  have wall : Still f.tides := by rw [h.dry.tides]; rfl

  have feeders : Still f.pose.r.l := me
  have sail : Still f.feed1 := fo
  have p := Running.pays m
  have fog := still p.fog v.fog (feeders.l.pair sw.vis)
  have l := still p.land v.land ((feeders.r.pair wall.l).pair (sw.packet.trans hb))
  have e := still p.enter v.enter (fog.pair l.r.r)
  have sl := still p.surveyL v.surveyL (fog.pair (e.pair l.l.l))
  have se := still p.surveyE v.surveyE (fog.pair (e.pair l.l.r.l))
  have sd := still p.surveyD v.surveyD (fog.pair (e.pair l.l.r.r))
  have fl := still p.flash v.flash (fog.pair (sl.pair (se.pair sd)))
  have tr := still p.tray v.tray (fog.pair fl)
  have d := still p.dial v.dial (fog.pair fl)
  have lit := still p.lit v.lit (tr.l.l.pair d.l)
  have pi := still p.pigment v.pigment lit
  have ex := still p.exit v.exit (fog.pair pi)

  have mint : Still f.mintIn := fog.pair (fl.pair ex.l)
  have direct : Still f.direct :=
    ((still p.mintE2 v.mintE2 mint).pair (still p.mintD2 v.mintD2 mint)).pair
      ((still p.mintA v.mintA mint).pair (still p.mintSeed v.mintSeed mint))

  rw [h.dry.other]
  exact ⟨still p.minus v.minus (e.pair (fl.pair ex.l)),
    still p.land2 v.land2 ((sail.pair wall.r.l.r).pair direct), q⟩

end

/-! ## Ingress on Mega -/

omit h in
def breeze (f : Film) : (l : Leg) → Dot (CascadeTransport.Air l).X
  | .arrive => f.air0
  | .toMain => f.airM
  | .sail => f.air1
  | .issue => f.air2

wvariable HarmonicTransfer.FarApart Cash Stage

lemma pose_bound (hc : Mega purse c) : ‖f.pose.vel‖ ≤ PressureLaw.cost 695 := by
  rw [h.sweep.frame h.quiet h.valid]
  have ok := Arrow.At.ok h.valid.pose
  rw [h.quiet.poseIn h.valid] at ok
  apply le_trans (Stage.reg.norm_push ok _)
  trop [Cash.price hc]

wvariable Score.Valid

/-- Air prices for any leg. Until issue, the `ClearDay` inputs are trivial. -/
lemma sunny (hc : Mega purse c) {l : Leg} {a : CascadeTransport.Atlas l}
    (d : CascadeTransport.ClearDay a f.main.val) (d' : CascadeTransport.ClearDay a f.main.vel) :
    CascadeTransport.Sunny a (breeze f l) := by
  have e : breeze f l =
      (CascadeTransport.quiet l Score.H Score.J f.main.val,
        CascadeTransport.pour l f.pose.vel f.main.vel) := by
    unfold CascadeTransport.quiet
    rw [← h.quiet.pose h.valid]
    cases l <;>
      simp only [breeze, Film.air0, Film.air1, Film.airM, Film.air2, h.dry.tides] <;> rfl
  rw [e]
  refine ⟨Score.H, Score.J, _, f.pose.vel, _, rfl, rfl, ?_, ?_, d, d'⟩
  · exact Score.Valid.H_norm.trans (by trop [])
  · exact (h.pose_bound hc).trans (by trop [])

lemma sunny_early (hc : Mega purse c) {l : Leg} {a : CascadeTransport.Atlas l} (ne : l ≠ .issue) :
    CascadeTransport.Sunny a (breeze f l) := h.sunny hc (no_day ne _ _) (no_day ne _ _)

wvariable CascadeTransport.ExpressTariff CascadeTransport.FleetTariff CapsuleExposure.Payola

omit h in
structure Arrival (f : Film) : Prop where
  air0 : CascadeTransport.Sunny (.late _) f.air0
  air1 : CascadeTransport.Sunny (.late _) f.air1
  land : ‖f.land.vel‖ ≤ cargo 6.2
  pass : ‖f.pass.vel‖ ≤ cargo 5.3
  land2 : ‖f.land2.vel‖ ≤ cargo 5.3
  report : ∀ t ∈ Age.life, ‖PortObservation.outside (sidecar f) t‖ ≤ collected.inner

/-- Arrival costs. Across Minus the exponent drops through 5.3;
the receipt also covers the outward read of the other report. -/
lemma arrives (hc : Mega purse c) : Arrival f := by
  have a0 : CascadeTransport.Sunny (.late _) f.air0 := h.sunny_early hc (by decide)
  have a1 : CascadeTransport.Sunny (.late _) f.air1 := h.sunny_early hc (by decide)
  have am : CascadeTransport.Sunny .early f.airM := h.sunny_early hc (by decide)
  have bp : ‖f.packet.vel‖ ≤ cargo 6.1 :=
    h.sweep.packet.symm ▸ hc.b.trans (by trop [])
  have bl : ‖f.land.vel‖ ≤ cargo 6.2 :=
    (CascadeTransport.sharp0 h.valid.land a0).trans <| max_le (fee_sharp.trans (by trop []))
      (bp.trans (by trop []))

  have fee := CapsuleExposure.Payola.stub h.valid
    (Prod.ext h.quiet.vis h.sweep.vis) (h.pose_bound hc) bl
  refine ⟨a0, a1, bl, ?_, ?_, ?_⟩
  · exact (CascadeTransport.sharp1 h.valid.pass a1).trans <| max_le fee_sharp
      (fee.side.trans (by trop []))
  · exact (CascadeTransport.sharpM h.valid.land2 am).trans <| max_le fee_sharp
      (fee.direct.trans (by trop []))
  · unfold sidecar
    rw [h.dry.other]
    exact fun t _ => fee.report t

/-! ## Presenting the bill -/

wvariable Running TangentLaw Invoice

/-- Main prices on ordinary/special columns, including Sea on the base. -/
lemma paid :
    Sep (SmTime.trace f.main.val) (PressureLaw.cost 898.8) ∧
    (Special purse c → EqOn (back f) 0 (Ico 0 Tests.left) ∧ sidecar f = 0) ∧
    ∃ b', Photographed (SmTime.trace f.main.val) b' ∧ MainBill c (back f) b' := by
  have w : f.envWall = 0 := by rw [Film.envWall, h.dry.tides]; rfl
  obtain ⟨T, r, e⟩ := reed h.valid (Running.pays m)
    h.header.literal h.quiet.u (Prod.ext h.quiet.power h.sweep.power) w
  obtain ⟨mo, sea, b', clock, photo⟩ := Invoice.post h.valid h.green r
  have look (t) : lookFeed f.feed.vel t = pane c t :=
    congrArg (fun z => z.1.1.2) (h.sweep.look h.quiet h.valid t)

  have out : T (f.land2.vel, f.feed.vel, cmat f.meter.val c.u) = back f := by
    rw [← h.sweep.u]; exact e
  refine ⟨sea, ?_, b', photo,
    Cash.pay ⟨mo, clock, out, look, fun hc => (h.arrives hc.mega).land2,
      fun q b => (h.silent q b).2.1⟩⟩
  intro p
  obtain ⟨q, b⟩ := special p
  obtain ⟨o, v, hush⟩ := h.silent q b
  unfold Still at o v
  unfold sidecar
  rw [o, map_zero, ← out, v]
  exact ⟨fun t ht => mo.quiet hush _ t ht, rfl⟩

/-- Sep on the Main tangent (in particular the clock correction
doesn't reach this region). -/
lemma column {l} (hc : Column purse c l) :
    Sep (back f) collected.sea := by
  obtain ⟨-, -, b', -, r⟩ := h.paid
  obtain ⟨C, off, _, p, _⟩ := r.pay hc
  intro t ht x hx
  have e : (back f - C) t = back f t := by
    rw [MCad.sub_apply, off (show t ∉ PortObservation.cavity from fun a => ht.2.not_ge a.1),
      Pi.zero_apply, sub_zero]
  rw [← e]
  exact p.sep t ht x hx

/-! ## Superposition -/

wvariable Tests.Meter

/-- Superpose that column estimate through Mega, this time using
whole-slot linearity (at the same base). -/
lemma sep (hc : Mega purse c) : Sep (back f) (PressureLaw.cost 898.8) := by
  have rp := (Running.offers m).main
  obtain ⟨d, push, -⟩ := rp.reg.slope (rp.hit h.valid).ok
  let L : RowVS.X →L[𝓡] PortObservation.Tape := SmTime.trace ∘L d ∘L chart ∘L injectRow

  have matchtape (b : Row) (g : Film) (v : Valid m g)
      (e : g.head = (f.head.val, chart (injectRow b))) : L b = back g := by
    apply congrArg SmTime.trace
    change d (chart (injectRow b)) = g.main.vel
    rw [← push]
    have eq := (rp.hit v).vel
    change ((game m).tap _ _).push g.head.val g.head.vel = _ at eq
    rw [e] at eq
    exact eq

  have self : L c = back f := matchtape c f h.valid (Prod.ext rfl (h.sweep.trans (by
    rw [Ball.extract_k]
    rfl)))
  rw [← self]
  refine combine L ?_ c hc
  intro b l hb
  -- Produce the play needed for `column` at each base-plus-tangent.
  obtain ⟨v, e⟩ := rp.playable.spec (f.head.val, chart (injectRow b)) (rp.hit h.valid).ok
  change Film.head _ = _ at e
  rw [matchtape b _ v e]
  refine column (m := m) ⟨v, ?_, ?_⟩ hb
  · rw [e]
    exact h.green
  · unfold Sweep
    rw [e, Ball.extract_k]
    rfl

/-! ## Issue -/

wvariable Airspace.Permit Airspace.SeaLaw BlendLaw

/-- Now have both Sep estimates needed for the final trip. -/
lemma through (hc : Mega purse c) : Porch f ∧ ‖f.issue.vel‖ ≤ cargo 6 := by
  have a := h.arrives hc
  have sea := h.paid.1
  have s := h.sep hc
  obtain ⟨v, w⟩ := BlendLaw.main h.valid
  have sun : CascadeTransport.Sunny (.late _) f.air2 :=
    h.sunny hc (clear_day sea v) (clear_day s w)
  exact ⟨⟨h.pose_bound hc, sea, s, a.air0, a.air1, sun, a.land⟩,
    (CascadeTransport.sharp2 h.valid.issue sun).trans
      ((max_le fee_sharp a.pass).trans (by trop []))⟩

lemma ledger : ∃ b', Ledger c f b' := by
  obtain ⟨-, whisper, b', ph, b⟩ := h.paid
  exact ⟨b', b, ph, fun hc => (h.arrives hc.mega).report, whisper,
    fun hc => (norm_fst_le _).trans (h.through hc).2⟩

end Tripod
end

public theorem collect :
    WStep (HarmonicTransfer.FarApart Plateau Running Tests.Meter
      Stage TangentLaw Score.Valid
      CascadeTransport.ExpressTariff CascadeTransport.FleetTariff CapsuleExposure.Payola Invoice Cash
      Airspace.Permit Airspace.SeaLaw BlendLaw)
      (Admission : Receipted) := by
  filter_upwards
  intros
  exact ⟨⟨fun v g s hc => (Tripod.through ⟨v, g, s⟩ hc).1⟩, ⟨fun v g s => Tripod.ledger ⟨v, g, s⟩⟩⟩

end StableCascade.AssayBounds

end OAI.MathematicalPhysics.NavierStokes
