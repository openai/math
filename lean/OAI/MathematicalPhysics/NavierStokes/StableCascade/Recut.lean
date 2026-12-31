module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Program
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Season
import OAI.Analysis.AsymptoticField.Entropy.Basic


open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Changing oracles
-/

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages CapsuleExposure
open scoped FastCol
open Width

lemma still_at [Scale] {A B : VS} {f : A ⇝ B} {x y} {L} (r : f.Reg L)
    (ok : f.Ok (Dot.val x)) (eq : f.out x.val = Dot.val y)
    (hx : x.vel = 0) (hy : y.vel = 0) :
    f.At x y := by
  refine ⟨ok, Prod.ext eq ?_⟩
  change f.push _ x.vel = y.vel
  rw [r.push ok, hx, hy, map_zero]

variable [Scale] [p : Params]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Allowance.at_bound
    {A B : VS} {g : A ⇝ B}
    (h : Allowance g) {x y} (k : g.At x y) :
    ‖y.val‖ ≤ Budget.fee 929.34 :=
  k.val ▸ h.bound k.1

variable [Width] [Activation.Screens]

private lemma read_still {f : Film} (hr : f.tray.vel = 0) (w : Ticket) :
    (w.read f).vel = 0 := by
  change ResponseSwitch.select w.select f.tray.vel.1.1 = _
  rw [hr, Prod.fst_zero, Prod.fst_zero, map_zero]

variable [Gates]

section
variable {f : Film}
  (ht : (Gates.tray .late).At ⦗f.fog, f.flash⦘ f.tray)
include ht

private lemma read_le [CapsuleExposure.Regular] (w : Ticket) :
    ‖(w.read f).val‖ ≤ Budget.fee 929.34 := by
  have b := (max_le_iff.mp ((Regular.tray _).at_bound ht)).1
  exact ((ResponseSwitch.select w.select).le_of_opNorm_le (ResponseSwitch.select_norm _) _).trans
    (by rw [one_mul]; exact (max_le_iff.mp b).1)

private lemma quality [DeskLaw] [ResponseSwitch.Stocked] :
    Adjustable f.tray.l.l.val ∧ LaneUnit f.dv.val := by
  change Adjustable f.tray.val.1.1 ∧ LaneUnit f.tray.val.2.2
  rw [← ht.val]
  exact ⟨adjustable (DeskLaw.valid ht.1) ResponseSwitch.Stocked.tail, DeskLaw.boost ht.1⟩

end

variable [CapsuleExposure.Regular]

/-- Completing a joined film. Choose arbitrary oracles but no pigment. -/
private lemma welcome [ResponseSwitch.Stocked] [DeskLaw] [Separated p] : Welcome where
  entry f _ hp hu hv hi hz hr mic ana tray dial := by
    obtain ⟨i, hi'⟩ := (quality tray).1.ink (x := 0) (within_of_small (by simp))
    let w : Ticket := { (default : Ticket) with ink := i }
    rw [hp, hu, hv, hi]
    have ar := (Regular.read ..).at_bound ana
    have dl := (max_le_iff.mp ((Regular.dial ..).at_bound dial)).1
    obtain ⟨dr, dv⟩ := max_le_iff.mp (max_le_iff.mp ((Regular.tray _).at_bound tray)).2
    have ll := read_le tray w
    have z : ‖(0 : Act.X)‖ ≤ Budget.fee 929.34 := norm_zero.trans_le (Real.exp_pos _).le
    refine ⟨w, w.read f, _, _, ⟨trivial, rfl⟩, ⟨trivial, Prod.ext (hi' w rfl) ?_⟩,
      ⟨max_le ll (max_le dr ((Regular.read ..).at_bound mic)), rfl⟩,
      ⟨max_le ll (max_le dv (max_le (norm_zero.trans_le (Real.exp_pos _).le) z)), ?_⟩,
      ⟨max_le dl (max_le ar dv), rfl⟩,
      ⟨(max_le dl (max_le ar z)).trans ?_, Prod.ext rfl hz.symm⟩⟩
    · change pigment panel (w.read f).vel = 0
      rw [read_still hr, map_zero]
    · simp only [Arrow.run, drive, Dot.pair, Dot.val, Dot.vel, thrust, Prod.fst_zero,
        Prod.snd_zero, map_zero, zero_smul, add_zero]
      rfl
    · trop []

variable [Tests.Instrument] [FrameRegistration.Ops] [AmbientField.StageMaps]
  [CascadeTransport.Express] [CascadeTransport.Fleet]
  [WakeConstruction.Palette] [Activation.Engine] [PortObservation.Op]
variable {m : Mode} {f : Film} (h : Valid m f) {w w' : Ticket}
include h

private lemma sense_ok (w : Ticket) :
    (sense panel).Ok ((w.read f).val, f.dr.val, f.micRead.val) :=
  max_le (read_le h.tray w) (max_le_iff.mp h.y.1).2

private lemma drive_ok (w : Ticket) :
    (drive panel).Ok ((w.read f).val, f.dv.val, f.power.val, f.u.val) :=
  max_le (read_le h.tray w) (max_le_iff.mp h.v.1).2

variable (hw : m.knobs = some w.select)

include hw

private lemma y_preserved (ht : w'.tone = w.tone) :
    (sense panel).At ⦗w'.read f, f.dr, f.micRead⦘ f.y := by
  refine ⟨sense_ok h _, Eq.trans ?_ h.y.2⟩
  dsimp only
  rw [← read_at h hw]
  simp only [Arrow.run, sense, Dot.pair, Pick.read, Dot.val, Dot.vel, sound,
    Pick.tune_eq _ ht]

private lemma v_preserved (ht : w'.trim = w.trim) :
    (drive panel).At ⦗w'.read f, f.dv, f.power, f.u⦘ f.v := by
  refine ⟨drive_ok h _, Eq.trans ?_ h.v.2⟩
  dsimp only
  rw [← read_at h hw]
  simp only [Arrow.run, drive, Dot.pair, Pick.read, Dot.val, Dot.vel, thrust,
    Pick.static_eq _ ht]

omit [Regular] in
private lemma pigment_preserved (hi : w'.ink = w.ink) :
    (emit panel).At (w'.read f) f.pigment := by
  refine ⟨trivial, Eq.trans ?_ h.pigment.2⟩
  rw [← read_at h hw]
  exact Prod.ext (Pick.pigment_eq _ hi) (Pick.pigment_eq _ hi)

omit [Regular] in
/-- The cut: outside these sites the validity checks are blind to what we changed. -/
private lemma recut (hi : w'.ink = w.ink) {y power u}
    (hy : (sense panel).At ⦗w'.read f, f.dr, f.micRead⦘ y)
    (hv : (drive panel).At ⦗w'.read f, f.dv, power, u⦘ f.v) :
    Valid (w'.set m) { f with
      head := ⦗⦗f.vis, power⦘, ⦗f.x, u⦘, f.port⦘
      lit := w'.read f, y } :=
  { h with lit := ⟨trivial, rfl⟩, pigment := pigment_preserved h hw hi, y := hy, v := hv }

private lemma frozen (ht : w'.tone = w.tone) (hi : w'.ink = w.ink)
    (hp : f.power = 0) :
    Valid (w'.set m) (w'.refresh f) := by
  have v : (drive panel).At ⦗w'.read f, f.dv, f.power, f.u⦘ f.v := by
    refine ⟨drive_ok h _, Eq.trans ?_ h.v.2⟩
    dsimp only
    rw [hp]
    simp only [Arrow.run, drive, Dot.pair, Dot.val, Dot.vel, thrust, Prod.fst_zero,
      Prod.snd_zero, zero_smul]
  exact (recut h hw hi (y_preserved h hw ht) v :)

/-- Division to trade actuator input for static correction. -/
private lemma trade [Running] [HookRating] [Separated p]
    (adj : Adjustable f.tray.l.l.val) (dv : LaneUnit f.dv.val)
    (rest : f.head.vel = 0) (hp : f.power.val = 0)
    (hu : ‖f.u.val‖ < ‖(fullStatic : 𝓡)‖) :
    ∃ w' : Ticket, w'.tone = w.tone ∧ w'.ink = w.ink ∧
      Valid (w'.set m) (w'.bargain f) := by
  have minor : ‖f.v.val‖ ≤ ‖f.u.val‖ := by
    rw [← h.v.val]
    change ‖chad f.dv.val f.u.val + f.power.val • _‖ ≤ _
    rw [hp, zero_smul, add_zero]
    refine (chad_desc.bound ..).trans ?_
    rw [dv.norm, one_mul]
  obtain ⟨b, b₁, buy⟩ := prescale (minor.trans_lt hu)
  obtain ⟨i, hi⟩ := adj.trim (within_of_small b₁)
  let w' := { w with trim := i }
  refine ⟨w', rfl, rfl, ?_⟩
  have stat : fullStatic • static panel (w'.read f).val = f.v.val :=
    (congrArg _ (hi w' rfl)).trans buy
  have zz := offered_zero h rest (Running.offers m).tray
  have dv' : (drive panel).At ⦗w'.read f, f.dv, Dot.rest fullStatic, 0⦘ f.v := by
    have dz := congrArg (fun x : (Tray .late).X => x.2.2) zz
    refine still_at HookRating.bill.drives (max_le (read_le h.tray _) (max_le ?_ (max_le ?_ ?_))) ?_
      (Prod.ext (read_still zz w') (Prod.ext dz rfl)) (offered_zero h rest (Running.offers m).v)
    · exact (max_le_iff.mp (max_le_iff.mp h.v.1).2).1
    · exact le_trans (norm_cpowN _).le (by trop [])
    · exact (norm_zero.trans_le (Real.exp_pos _).le)
    · change chad _ 0 + fullStatic • static panel (w'.read f).val = _
      rw [stat, map_zero, zero_add]
  exact (recut h hw (w' := w') rfl (y_preserved h hw rfl) dv' :)

omit hw h

variable [ResponseSwitch.Stocked] [DeskLaw] [Running]

private lemma change [HookRating] [Separated p] : Moves where
  adjust h := (quality h.tray).1
  sign h hw ht hx :=
    ⟨⟨trivial, rfl⟩, ⟨trivial, rfl⟩, y_preserved h hw ht, v_preserved h hw hx⟩
  freeze h hw := frozen h hw
  listen h hw hi ht := recut h hw hi ⟨sense_ok h _, rfl⟩ (v_preserved h hw ht)
  trade h hw := trade h hw (quality h.tray).1 (quality h.tray).2

end StableCascade.ControllerOperation

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField RegularStages CapsuleExposure

theorem welcome_step : WStep
    (ResponseSwitch.Stocked DeskLaw CapsuleExposure.Regular Activation.Screens)
    (: Welcome) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact welcome

theorem change_step : WStep (ResponseSwitch.Stocked DeskLaw
    CapsuleExposure.Regular Running HookRating) (: Moves) := by
  filter_upwards [eventually_isSeparated] with p hp
  intros
  exact change

end StableCascade.ControllerOperation

/-!
## Casting the oracles

The reproducible part of programming: which Lit values (and
slopes) must be attained, and with what dials.

These commissions are posterior to calibration data and played films.
The GS seed is chosen *before* those are available.
-/

namespace StableCascade.ControllerOperation

open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport Width Budget
open scoped FastCol
open ResponseSwitch (Phase bank select)

section
wvariable Width

structure Commission (a : Phase) where
  dials : (bank a panel).Dials
  target : ResponseSwitch.Knob a panel
  fits : (bank a panel).Fits target

abbrev Commission.Hits {a} (c : Commission a) (s : Setting a) : Prop :=
  c.dials.Hits s c.target
end

/-! ### Late

To program the law we retarget a late oracle. On a commission hit,
literal coefficients match that oracle even to first order.
-/

namespace LateCast

open Filter
open scoped Topology

section
wvariable DeskLaw CapsuleExposure.Regular

open Gates
private lemma cast {x} (ok : (tray .late).Ok x) (w : Ticket) :
    ∃ c : Commission .late, ∀ {s}, c.Hits s →
      ∀ {u : Dot (Desk .late).X} {t}, u.val = x → (tray .late).At u t →
        ∃ y, (dial .late s).At u y ∧
          y.l = (w.lit t.l.l.val, w.lit t.l.l.vel) := by
  let f := tray .late
  let g := dial .late
  have rf := (Regular.tray .late).reg
  have df := rf.hasFDerivAt ok
  have oks (s) : (g s).Ok x := DeskLaw.dial ok s
  have dg (s) := (Regular.dial ..).reg.hasFDerivAt (oks s)
  have val : ∀ᶠ z in 𝓝 x, ResponseSwitch.Valid (f.out z).1.1 (f.out z).1.2
      (fun s => ((g s).out z).1) (fun s => ((g s).out z).2) := by
    filter_upwards [rf.isOpen.mem_nhds ok] with z hz
    exact DeskLaw.valid hz
  obtain ⟨d, t, fit, h⟩ := ResponseSwitch.install
    df.fst.fst.differentiableAt df.fst.snd.differentiableAt
    (fun s => (dg s).fst.differentiableAt)
    (fun s => (dg s).snd.differentiableAt)
    val w.select
  refine ⟨⟨d, t, fit⟩, ?_⟩
  rintro s hit u _ rfl ⟨_, rfl⟩
  obtain ⟨e, de⟩ := h s hit
  rw [(dg s).fst.fderiv, df.fst.fst.fderiv] at de
  refine ⟨_, ⟨oks s, rfl⟩, Prod.ext e ?_⟩
  change ((dial .late s).push _ _).1 = w.lit ((tray .late).push _ _).1.1
  rw [rf.push ok, (Regular.dial ..).reg.push (oks s)]
  exact DFunLike.congr_fun de u.vel

end

variable [p : Params]
wvariable Width.Poly Activation.Screens Fleet Express Gates

/-- This dial result pays all the onsite hooks at the literal late slot,
and programs it. Remaining steps of promotion can change private
transmissions. -/
structure Ready (L : MemoryLaw) (f : Film) (s : Setting .late)
    (d : Dot (Dial .late).X) : Prop where
  dial : (Gates.dial .late s).At ⦗f.fog, f.flash⦘ d
  pigment : (emit panel).At d.l f.pigment
  y : (sense panel).At ⦗d.l, f.dr, f.micRead⦘ f.y
  v : (drive panel).At ⦗d.l, f.dv, f.power, f.u⦘ f.v
  program : Programmed { f with lit := d.l } L

wvariable Running ResponseSwitch.Stocked HookRating Width.Delayed FleetLaw
  Bid Credit Legacy CapsuleExposure.Regular DeskLaw

lemma commission [Separated p] {m f L w} (h : Valid m f) (v : Velvet f.fog.l.val)
    (hw : m.knobs = some (w : Ticket).select) (l : DelayedFeedback.Allowed glp L) :
    ∃ c : Commission .late, ∀ {s}, c.Hits s →
      ∀ {r}, Valid m r → r.head.val = f.head.val →
      ∃ d, Ready L r s d := by
  obtain ⟨b, good⟩ := target h v l
  obtain ⟨code, plays⟩ := (quality h.tray).1.law good.within
  let w' := { w with law := code }
  obtain ⟨c, hc⟩ := cast h.tray.ok w'
  refine ⟨c, ?_⟩
  intro s hit r hr e
  have same {A k} (t : Offered m A k) : (k r).val = (k f).val := t.val_eq hr h e
  let taps := Running.offers m
  have fog := same taps.fog
  have flash := same taps.flash
  have air := same air0_offer
  obtain ⟨d, hd, choice⟩ := hc hit (Prod.ext fog flash) hr.tray
  refine ⟨d, ⟨hd, ?_, ?_, ?_, good.hit _ ?_ ?_ ?_⟩⟩
  · rw [choice]; exact pigment_preserved (w' := w') hr hw rfl
  · rw [choice]; exact y_preserved (w' := w') hr hw rfl
  · rw [choice]; exact v_preserved (w' := w') hr hw rfl
  · change ctrl panel d.l.val = b
    rw [choice]
    change ctrl panel (w'.lit r.tray.val.1.1) = b
    rw [same taps.tray]
    exact plays _ rfl
  · change unzip r = unzip f
    funext x
    unfold unzip Pulse.load
    rw [air, fog, flash, same taps.enter]
  · exact congrArg (fun x : (SideQ .issue).X => x.2) (same taps.issue)

end LateCast

/-! ### Early

Only the base Lit values have to be anticipated. Set exactly the
bias and slope matrix we need.
-/

namespace EarlyCast
variable [p : Params]

section
wvariable DeskLaw
open Gates

/-- Commission just for literals, the base case of `ResponseSwitch.install`. -/
private lemma cast {x} (ok : (tray .early).Ok x)
    (s : ResponseSwitch.Selection .early panel) :
    ∃ c : Commission .early, ∀ {σ}, c.Hits σ →
      ((dial .early σ).out x).1 = select s ((tray .early).out x).1 := by
  have v := DeskLaw.valid ok
  obtain ⟨d, h⟩ := v.dials
  refine ⟨⟨d, _, v.goal_fits s⟩, fun {σ} hit => ?_⟩
  have z := v.quadratic s σ
  rw [h hit, sub_self, norm_zero, sq, zero_mul, norm_le_zero_iff, sub_eq_zero] at z
  exact z

end

wvariable Width

omit p in
private lemma columns {g : (U panel).X} (hg : LaneUnit g)
    {target : (Meter panel).X} (ht : ‖target‖ < 1) :
    ∃ m, Within m ∧ colScale m g = target := by
  let x := cpull (fun _ => Prod.snd) g
    (I := fun i => (panel i).Z × (panel i).U)
  have hx : LaneUnit x := hg.pull _
  refine ⟨chad (laneInv x) target, within_of_small ?_, ?_⟩
  · refine (chad_desc.bound ..).trans_lt ?_
    rw [hx.inv.norm, one_mul]
    exact ht
  · exact (chad_comm ..).trans (hx.cancel_inv _)

omit p in
private lemma halve {z : (Z panel).X} (hz : Within z) : Within ((2 : 𝓡)⁻¹ • z) := by
  intro e
  rw [cget_smul, smul_eq_mul, abs_mul]
  exact ProductBound.le_one (by norm_num) (abs_nonneg _) (hz e)

wvariable Activation.Screens Gates

structure Ready (target : (Meter panel).X) (f : Film) (s : Setting .early)
    (d : Dot (Dial .early).X) : Prop where
  dial : (Gates.dial .early s).At ⦗f.sky, f.flash2⦘ d
  meter : (meter panel).At ⦗d.l, f.analog, f.dv⦘ (Dot.rest target)
  z : (launch panel none).At ⦗d.l, f.analog, f.v⦘ f.z

wvariable Running CapsuleExposure.Regular DeskLaw ResponseSwitch.Stocked Credit ExpressLaw HookRating
variable [Separated p]

lemma commission {m f} (target : (Meter panel).X)
    (h : Valid m f) (v : Velvet f.fog.l.val) (rest : f.head.vel = 0) (quiet : f.v.val = 0)
    (z : Within f.z.val) (nt : ‖target‖ ≤ 1) :
    ∃ c : Commission .early, ∀ {σ}, c.Hits σ →
      ∃ d, Ready target f σ d := by
  have drive := (quality h.tray).2
  -- Divide through launch gain, and compensate the per-lane gains.
  obtain ⟨t, lt, price⟩ := prescale (x := target) (k := launchGain) (by
    rw [launchGain, norm_cpowN]
    exact nt.trans_lt (by trop []))
  obtain ⟨r, hr, grid_eq⟩ := columns ((analog_unit h v).prod drive) lt
  let x : (Desk .early).X := (f.sky.val, f.flash2.val)
  have adj : Adjustable ((Gates.tray .early).out x).1 :=
    adjustable (DeskLaw.valid h.tray2.ok) ResponseSwitch.Stocked.tail
  obtain ⟨s, b, k⟩ := adj.launch (halve z) hr
  obtain ⟨c, hc⟩ := cast h.tray2.ok s
  refine ⟨c, ?_⟩
  intro σ hit
  let d := (Gates.dial .early σ).out x
  have exact_lit : d.1 = select s ((Gates.tray .early).out x).1 := hc hit
  rw [← exact_lit] at b k

  have ok := DeskLaw.dial h.tray2.ok σ
  have raw := Regular.dial .early σ
  have n : ‖d.1‖ ≤ fee 929.34 := (max_le_iff.mp (raw.bound ok)).1
  let i := (d.1, f.analog.val, f.dv.val)
  let j := (d.1, f.analog.val, f.v.val)
  have mi : (meter panel).Ok i := max_le n (max_le_iff.mp h.meter.ok).2
  have zj : (launch panel none).Ok j :=
    max_le (n.trans (by trop [])) (max_le_iff.mp h.z.ok).2

  let taps := Running.offers m
  have a := offered_zero h rest taps.analog
  have dv : f.dv.vel = 0 :=
    congrArg (fun x : (Tray .late).X => x.2.2) (offered_zero h rest taps.tray)
  refine ⟨Dot.rest d, ⟨?_, ?_, ?_⟩⟩
  · have sk : f.sky.vel = 0 :=
      congrArg (fun x : (Sky ×ₚ AmbientField.WEnv).X => x.1) (offered_zero h rest taps.air)
    exact still_at raw.reg ok rfl (Prod.ext sk (offered_zero h rest taps.flash2)) rfl
  · refine still_at HookRating.bill.meters mi ?_ (Prod.ext rfl (Prod.ext a dv)) rfl
    change launchGain • colScale (grid panel d.1) (chad f.analog.val f.dv.val) = target
    rw [k, grid_eq, price]
  · refine still_at (HookRating.bill.lights none) zj ?_
      (Prod.ext rfl (Prod.ext a (offered_zero h rest taps.v))) (offered_zero h rest taps.z)
    refine (launch_zero _ quiet).trans ?_
    change (2 : 𝓡) • bias panel d.1 = _
    rw [b, smul_inv_smul₀ (by norm_num : (2 : 𝓡) ≠ 0)]

end EarlyCast

end StableCascade.ControllerOperation

/-!
## Reel

Tools for a small family of consecutive film pairs (a spool).
-/

namespace StableCascade.ControllerOperation
open Analysis.AsymptoticField RegularStages CascadeTransport CapsuleExposure ExchangeMoments Set
open scoped FastCol

wvariable Activation.Screens Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps Express Fleet
  Gates WakeConstruction.Palette Activation.Engine PortObservation.Op

def Both (S : Set ReelId) (r : Roll) : Prop :=
  ∀ t ∈ S, mainView (r t) ∈ ((Shelf.main : Set _) ×ˢ Shelf.main)

variable {m : Mode} {f : Film}

lemma Reel.ni {S l} (e : Reel m S l) {A t} (a : Offered m A t) :
    NearlyInternalOn (fun p => t (l p)) S := by
  have n := a.reg.ni_run.comp e.head (fun _ h => (a.hit (e.valid h)).ok)
  exact n.congr fun _ h => (a.hit (e.valid h)).2.symm

/-! ### Linearity

Used for the issued-packet update. Each stage and its invariable
input/output base-point suffice; qualification at that point is
enough.
-/

def Flows (m : Mode) (f : Film) (A : VS) (u : Film → Dot A.X) : Prop :=
  ∃ d : Head.X →L[𝓡] A.X, ∀ g, Valid m g → g.head.val = f.head.val →
    u g = ((u f).val, d g.head.vel)

namespace Flows

variable {A B : VS}

lemma pair {u v} (a : Flows m f A u) (b : Flows m f B v) :
    Flows m f (A ×ₚ B) (fun g => ⦗u g, v g⦘) := by
  obtain ⟨d, h⟩ := a
  obtain ⟨d', h'⟩ := b
  exact ⟨d.prod d', fun g i j => by dsimp only; rw [h _ i j, h' _ i j]; rfl⟩

lemma run {u q} {r : A ⇝ B} (a : Flows m f A u) (hr : r.Reg q) (ok : r.Ok (u f).val) :
    Flows m f B (fun g => r.run (u g)) := by
  obtain ⟨d, h⟩ := a
  obtain ⟨d', s, _⟩ := hr.slope ok
  exact ⟨d'.comp d, fun g i j => by
    dsimp only
    rw [h _ i j]
    exact Prod.ext rfl (congrFun s _)⟩

lemma tap {u} (v : Valid m f) (a : Offered m A u) : Flows m f A u := by
  obtain ⟨d, s, _⟩ := a.reg.slope (a.hit v).ok
  refine ⟨d, fun g i j => Prod.ext (a.val_eq i v j) ?_⟩
  refine (a.hit i).vel.symm.trans (congrFun ?_ _)
  change (Script.tap _ _ _).push g.head.val = _
  rw [j]
  exact s

end Flows

/-! ### Offers -/

variable [Running]

lemma air_offer (k) : Offered m (Air k) (fun f => f.outside k) := by
  have pose := (Running.offers m).pose
  have tide := Running.tides m
  cases k
  · exact air0_offer
  · exact pose.r.r.l.pair tide.r.l.r
  · exact pose.r.r.l.pair tide.r.l.l
  · exact (pose.r.r.r.pair (Running.offers m).main).pair tide.r.r.l

/-! ### Early singleton -/

lemma spool_early (v : Valid m f) (still : f.head.vel = 0)
    (fix : f.issue.l.val = f.packet.val)
    (minus : (minusView f).val ∈ Shelf.minus) (main : (mainView f).val ∈ Shelf.main)
    (pos : 0 ≤ testBill) :
    Spool m {0} (fun _ => f) (fun _ => f) ∧ Both {0} (fun _ => f) := by
  have ok : Reel m {0} (fun _ => f) :=
    { valid := fun _ => v
      head := NearlyInternalOn.const _
      shelf := fun _ => ⟨minus, (offered_zero v still minus_offer).symm ▸ Shelf.minus.zero_mem⟩ }
  have e₁ := offered_zero v still (Running.offers m).issue.l
  have e₂ := offered_zero v still (Running.head m).r.r.r.r
  exact ⟨⟨.singleton _ pos, ok, ok, fun _ => Prod.ext fix (e₁.trans e₂.symm)⟩,
    fun _ _ => ⟨main, show (mainView f).vel ∈ Shelf.main from
      (offered_zero v still main_offer).symm ▸ Shelf.main.zero_mem⟩⟩

end StableCascade.ControllerOperation

/-!
## Changing private crews

Edit a transcript when the required changes are paid for, both
on the private path and onsite. Keep all other calls; in particular,
get the same reports and the same feedbacks.
-/

namespace StableCascade.ControllerOperation.Edit
open Analysis.AsymptoticField RegularStages CapsuleExposure CascadeTransport
open scoped FastCol
open ResponseSwitch (Phase)

wvariable Activation.Screens Gates Express Fleet

/-! ### Candidate calls

Changing either the late or the early bank. For the early bank we
have to do this in two destinations.
-/

section

variable {bank : Phase} (s : Setting bank)

abbrev sent (hall : Phase) (f : Film) :=
  (Gates.mint hall (.bank bank) s).run f.mintIn

abbrev passed (f : Film) :=
  (ride .sail (.bank bank)).run ⦗f.air1, sent s .late f⦘

abbrev issued (f : Film) :=
  (ride .issue (.bank bank)).run ⦗f.air2, passed s f⦘

abbrev lands (l r : Film) :=
  (ride .arrive (.bank bank)).run ⦗r.air0, issued s l⦘

abbrev check (l r : Film) :=
  (Gates.survey .late (.bank bank)).run ⦗r.fog, r.enter, lands s l r⦘

structure Dispatched (f : Film) : Prop where
  sent : (Gates.mint .late (.bank bank) s).Ok f.mintIn.val
  pass : (ride .sail (.bank bank)).Ok (f.air1.val, (Edit.sent s .late f).val)
  issue : (ride .issue (.bank bank)).Ok (f.air2.val, (passed s f).val)

structure Received (l r : Film) : Prop where
  land : (ride .arrive (.bank bank)).Ok (r.air0.val, (issued s l).val)
  survey : (Gates.survey .late (.bank bank)).Ok (r.fog.val, r.enter.val, (lands s l r).val)

end

section
variable (s : Setting .early)

abbrev lands2 (f : Film) :=
  (ride .toMain (.bank .early)).run ⦗f.airM, sent s .early f⦘

abbrev check2 (f : Film) :=
  (Gates.survey .early (.bank .early)).run ⦗f.sky, f.enter2, lands2 s f⦘

structure Received2 (f : Film) : Prop where
  sent : (Gates.mint .early (.bank .early) s).Ok f.mintIn.val
  land : (ride .toMain (.bank .early)).Ok (f.airM.val, (Edit.sent s .early f).val)
  survey : (Gates.survey .early (.bank .early)).Ok (f.sky.val, f.enter2.val, (lands2 s f).val)

end

abbrev late (m : Mode) (s : Setting .late) := { m with late := s, knobs := none }
abbrev early (m : Mode) (s : Setting .early) := { m with early := s, override := none }

/-- What suffices on the private path (besides this, need the onsite calls). -/
structure Final (m : Mode) (s : Setting .late) (l r : Film) : Prop where
  send : Dispatched s r
  enter : Received s l r
  flash : (Gates.flash .late (late m s).minus).At
    ⦗r.fog, ⦗check s l r, r.surveyE, r.surveyD⦘⦘ r.flash

/-- Same for early. -/
structure Preliminary (m : Mode) (s : Setting .early) (f : Film) : Prop where
  send : Dispatched s f
  enter : Received s f f
  flash : (Gates.flash .late (early m s).minus).At
    ⦗f.fog, ⦗f.surveyL, check s f f, f.surveyD⦘⦘ f.flash
  enter2 : Received2 s f
  flash2 : (Gates.flash .early (early m s).main).At
    ⦗f.sky, ⦗check2 s f, f.surveyD2⦘⦘ f.flash2

/-! ### Splicing -/

private abbrev fix {d : Dock} (x : Dot (Side d).X) :
    {a : Phase} → Dot (Batch d (.bank a)).X → Dot (Side d).X
  | .late, y => ⦗⦗y, x.l.r⦘, x.r⦘
  | .early, y => ⦗⦗x.l.l, y, x.l.r.r⦘, x.r⦘

section
variable {l : Leg} {m : Method l} {a : Phase}
omit [Activation.Screens] [Gates] [Express] [Fleet]

/-- Crew-independent route, after changing one crew. -/
private lemma recut {u x y} (h : m.SideAt u x y)
    (z) (ok : (m.ride (.bank a)).Ok (u.val, Dot.val z)) :
    m.SideAt u (fix x z) (fix y ((m.ride (.bank a)).run ⦗u, z⦘)) := by
  cases a
  · exact { h with late := ⟨ok, rfl⟩ }
  · exact { h with early := ⟨ok, rfl⟩ }

private lemma recutQ {u x y} (h : m.SideQAt u x y)
    (z) (ok : (m.ride (.bank a)).Ok (u.val, Dot.val z)) :
    m.SideQAt u ⦗fix x.l z, x.r⦘ ⦗fix y.l ((m.ride (.bank a)).run ⦗u, z⦘), y.r⦘ :=
  ⟨recut h.toSideAt z ok, h.queue⟩
end

/-- New issue packet. -/
@[no_expose]
def update {a} (s : Setting a) (f : Film) : Dot BPort.X :=
  fix f.issue.l (issued s f)

private abbrev bHead (h : Dot Head.X) (b : Dot BPort.X) : Dot Head.X :=
  (reHead h.val b.val, reHead h.vel b.vel)

private abbrev cut {a} (s : Setting a) (l r : Film) : Film :=
  { r with
    head := bHead r.head (fix r.packet (issued s l))
    land := fix r.land (lands s l r)
    pass := ⦗fix r.pass.l (passed s r), r.pass.r⦘
    issue := ⦗update s r, r.issue.r⦘ }

wvariable Tests.Instrument FrameRegistration.Ops AmbientField.StageMaps
  WakeConstruction.Palette Activation.Engine PortObservation.Op

lemma Final.splice [Width.Poly] {m s l r} (k : Final m s l r) (v : Valid m r)
    (e : l.issue.l = r.packet)
    {L d} (h : LateCast.Ready L r s d) :
    ∃ g, Valid (late m s) g ∧
      g.head.val = reHead r.head.val (update s l).val ∧
      g.head.vel = reHead r.head.vel (update s l).vel ∧
      g.give.val = rePort r.give.val (update s r).val ∧
      g.give.vel = rePort r.give.vel (update s r).vel ∧
      g.y = r.y ∧
      g.meter.val = r.meter.val ∧
      Programmed g L := by
  let g :=
    { cut s l r with
      surveyL := check s l r
      mintL := sent s .late r
      dial := d
      lit := d.l }
  have head : g.head = bHead r.head (update s l) := by unfold update; rw [e]
  refine ⟨g, ?_, congrArg Dot.val head, congrArg Dot.vel head, rfl, rfl,
    rfl, rfl, h.program⟩
  exact { v with
    land := ship0_at.mpr (recut (ship0_at.mp v.land) (issued s l) k.enter.land :)
    surveyL := ⟨k.enter.survey, rfl⟩
    flash := k.flash
    dial := h.dial
    lit := ⟨trivial, rfl⟩
    pigment := h.pigment
    y := h.y
    v := h.v
    mintL := ⟨k.send.sent, rfl⟩
    pass := ship1_at.mpr (recutQ (ship1_at.mp v.pass) (sent s .late r) k.send.pass :)
    issue := ship2_at.mpr (recutQ (ship2_at.mp v.issue) (passed s r) k.send.issue :) }

lemma Preliminary.splice {m s f} (k : Preliminary m s f) (v : Valid m f)
    (e : f.issue.l = f.packet) {target d} (h : EarlyCast.Ready target f s d) :
    ∃ g, Valid (early m s) g ∧
      g.head.val = reHead f.head.val (update s f).val ∧
      g.head.vel = reHead f.head.vel (update s f).vel ∧
      g.give.val = rePort f.give.val (update s f).val ∧
      g.give.vel = rePort f.give.vel (update s f).vel ∧
      g.main.val = f.main.val ∧
      g.meter.val = target := by
  let g :=
    { cut s f f with
      surveyE := check s f f
      mintE := sent s .late f
      surveyE2 := check2 s f
      mintE2 := sent s .early f
      land2 := ⦗⦗lands2 s f, f.land2.l.r⦘, f.land2.r⦘
      dial2 := d
      meter := Dot.rest target }
  have head : g.head = bHead f.head (update s f) := by unfold update; rw [e]
  refine ⟨g, ?_, congrArg Dot.val head, congrArg Dot.vel head, rfl, rfl,
    rfl, rfl⟩
  exact { v with
    land := ship0_at.mpr (recut (ship0_at.mp v.land) (issued s f) k.enter.land :)
    surveyE := ⟨k.enter.survey, rfl⟩
    flash := k.flash
    mintE := ⟨k.send.sent, rfl⟩
    mintE2 := ⟨k.enter2.sent, rfl⟩
    pass := ship1_at.mpr (recutQ (ship1_at.mp v.pass) (sent s .late f) k.send.pass :)
    land2 := shipM_at.mpr { shipM_at.mp v.land2 with early := ⟨k.enter2.land, rfl⟩ }
    surveyE2 := ⟨k.enter2.survey, rfl⟩
    flash2 := k.flash2
    dial2 := h.dial
    meter := h.meter
    z := h.z
    issue := ship2_at.mpr (recutQ (ship2_at.mp v.issue) (passed s f) k.send.issue :) }

/-! ### Updated packet varies linearly -/

variable [Running] [FleetLaw] [CapsuleExposure.Regular]

lemma Dispatched.flows {a m f} {s : Setting a} (k : Dispatched s f) (v : Valid m f) :
    Flows m f BPort (update s) := by
  have calls := Running.offers m
  have mint := Flows.tap v (calls.fog.pair (calls.flash.pair calls.exit.l))
  have begin := mint.run (Regular.mint ..).reg k.sent
  have sails := ((Flows.tap v (air_offer .sail)).pair begin).run (FleetLaw.s.reg _) k.pass
  have ends := ((Flows.tap v (air_offer .issue)).pair sails).run (FleetLaw.i.reg _) k.issue
  have packet := calls.issue.l
  cases a
  · exact (ends.pair (Flows.tap v packet.l.r)).pair (Flows.tap v packet.r)
  · exact ((Flows.tap v packet.l.l).pair (ends.pair (Flows.tap v packet.l.r.r))).pair
      (Flows.tap v packet.r)

end StableCascade.ControllerOperation.Edit

end

end OAI.MathematicalPhysics.NavierStokes
