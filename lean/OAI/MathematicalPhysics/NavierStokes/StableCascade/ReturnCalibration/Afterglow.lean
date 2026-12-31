module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Itinerary
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Projection
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Clip
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ExchangeMoments.Credentials
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Afterglow of the return

Activate the excursion. Around the loop we track each individual
shipment, including the charge as we change booked address. We
already have freight, from a *mock* Minus flash. After the excursion
we earn the Minus flash itself, legally received from this freight.
Recall (`Store`) that we can now actually mint this same freight;
thus at a stationary address we won't need another fixed point
to tie the packet cycle.

This Minus flash is the moonlight program: the only nonzero
emission for the Minus report. We record stationary calls, and
use the readings of the arriving packets to compare the flashes
across addresses even though they need not coincide. This is
a key gain for renewing the aperture.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ReturnCalibration

open Analysis.AsymptoticField RegularStages CascadeTransport CapsuleExposure WakeConstruction
open scoped FastCol

/-! ## Track individual shipments around the excursion -/

section

variable [Scale] [p : Params]

omit [Scale] in
private theorem capPos : 0 < cap := pow_pos (Real.exp_pos _) _

variable [Width] [Activation.Screens] [Palette] [ControllerOperation.Seeds] [Gates]
variable [Coupon] [Coins] [Sun] [Repinning.Base]
  [Fleet] [HarmonicTransfer.Return.Baseline] [MainWind] [Evening]

namespace Cruise

def passed (x) := ship1.out (tour .sail x, packers)
def issued (x) := ship2.out (tour .issue x, passed x)
def landed (x) := ship0.out (tour .arrive x, (issued x).1)

structure Clearances (x) : Prop where
  sail : Still ship1 (tour .sail x, packers) (passed x)
  issue : Still ship2 (tour .issue x, passed x) (issued x)
  arrive : Still ship0 (tour .arrive x, (issued x).1) (landed x)

/-- One ticket around all three legs. -/
def loop [Express] k s (x) :=
  (ride .arrive k).out (tour .arrive x,
    (ride .issue k).out (tour .issue x,
      (ride .sail k).out (tour .sail x, freight .late k s)))

/-- A passenger charged as a function of the booked address. -/
private structure Certified {d k} (s : Signs k) (f : Address → (Batch d k).X) : Prop where
  seat {x} : Bookable x → Seat .late k s (f x)
  diff {x y δ} : Bookable x → Bookable y → 0 < δ →
    Repinning.Small (readout y - readout x) δ → ‖Pkt.viewAll 0 (f y - f x)‖ ≤ tax * δ

variable [Express] [ExpressLaw] [FleetLaw] [Crossings]

omit [Activation.Screens] [Palette] [ControllerOperation.Seeds] in
private lemma Certified.leg (l : Leg) {k}
    {s : Signs k} {f : Address → (Batch (embarks l) k).X} (h : Certified s f) :
    Certified s (fun x => (ride l k).out (tour l x, f x)) where
  seat hx := (h.seat hx).ride (l := l) (fare _) (Crossings.gate _ hx)
  diff hx hy pos gap :=
    (Crossings.renew l hx hy pos gap k _ _ (h.seat hy).cap).trans
      (max_le le_rfl (h.diff hx hy pos gap))

variable [Store]

private theorem certified (k s) : Certified s (loop k s) := by
  suffices h : Certified s (fun _ => freight .late k s) from
    ((h.leg .sail).leg .issue).leg .arrive
  refine ⟨fun _ => Store.seat .late k s, ?_⟩
  intro _ _ _ _ _ pos _
  rw [sub_self, map_zero, norm_zero]
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) pos.le

private lemma late : Certified (k := .bank .late) colors.1 (fun x => (landed x).1.1) :=
  certified _ _

private lemma early : Certified (k := .bank .early) colors.2.1 (fun x => (landed x).1.2.1) :=
  certified _ _

private lemma bits : Certified (k := .data) colors.2.2 (fun x => (landed x).1.2.2) :=
  certified _ _

/-! Bundle booking credentials -/

omit [ExpressLaw] in
private theorem clearance {x} (hx : Bookable x) :
    Clearances x ∧ ‖landed x‖ ≤ cap := by
  have base : ‖packers‖ ≤ cap :=
    max_le (max_le
      (max_le (Store.seat ..).cap (max_le (Store.seat ..).cap (Store.seat ..).cap))
      (max_le (Store.seat ..).cap (norm_zero.trans_le capPos.le))) (Store.seat ..).cap
  have travel {l : Leg} {X Y : VS} {f : Air l ×ₚ X ⇝ Y} (d : Dispatch (method l) f)
      {w} (hw : ‖w‖ ≤ cap) :
      Still f (tour l x, w) (f.out (tour l x, w)) ∧ ‖f.out (tour l x, w)‖ ≤ cap :=
    ⟨d.reg.at_rest ((d.ok _).mpr ⟨Crossings.gate l hx, hw⟩),
      (d.le (Crossings.gate l hx) _).trans hw⟩

  obtain ⟨sail, a⟩ := travel dispatch1 base
  obtain ⟨issue, b⟩ := travel dispatch2 a
  obtain ⟨arrive, c⟩ := travel dispatch0 ((norm_fst_le _).trans b)
  exact ⟨⟨sail, issue, arrive⟩, c⟩

end Cruise

/-! ## On arrival -/

namespace Afterglow

open Cruise

abbrev digit k (w : (Batch .accept k).X) :=
  (Gates.survey .late k).out (0, 0, w)

def cup (x : Address) : (Cup .late).X :=
  (digit _ (landed x).1.1, digit _ (landed x).1.2.1, digit _ (landed x).1.2.2)

abbrev light (x : Address) := flare (cup x)

abbrev tray (x) := (Gates.tray .late).out (0, light x)
abbrev dial (x) := (Gates.dial .late colors.1).out (0, light x)
abbrev mic (x) := (Gates.read .late .mic).out (0, 0, light x, (landed x).2.1)

structure Taken (x : Address) : Prop where
  loaded : Clearances x
  entered : Still (Gates.enter .late) (0, (landed x).2.2) 0
  late : Still (Gates.survey .late (.bank .late)) (0, 0, (landed x).1.1) (cup x).1
  early : Still (Gates.survey .late (.bank .early)) (0, 0, (landed x).1.2.1) (cup x).2.1
  data : Still (Gates.survey .late .data) (0, 0, (landed x).1.2.2) (cup x).2.2
  primed : Primed .late colors (cup x)
  tray : Still (Gates.tray .late) (0, light x) (Afterglow.tray x)
  dial : Still (Gates.dial .late colors.1) (0, light x) (Afterglow.dial x)
  read : Still (Gates.read .late .mic) (0, 0, light x, (landed x).2.1) (mic x)

class EveningNews [Moon] : Prop where
  data : Moon.program = light
  taken {x} : Bookable x → Taken x

omit [Activation.Screens] [Palette] [ControllerOperation.Seeds] [Sun] [Fleet] in
private theorem certified_diff [Legacy] {k s w} (h : Certified (k := k) s w)
    {x y δ} (hx : Bookable x) (hy : Bookable y)
    (hp : 0 < δ) (gap : Repinning.Small (readout y - readout x) δ) :
    ‖digit k (w y) - digit k (w x)‖ ≤ Cost.P * (tax * δ) := by
  have meter := Legacy.survey (a := .late) k (w := 0) (g := 0) zero_mute zero_faint
  exact (meter.diff (.rest (w y)) (.rest (w x))).trans
    (mul_le_mul_of_nonneg_left (h.diff hx hy hp gap) (Real.exp_pos _).le)

variable [Express] [ExpressLaw] [FleetLaw] [Crossings] [Store] [Credit] [Bid] [Regular] [Hush]

private theorem taken {x} (hx : Bookable x) : Taken x := by
  obtain ⟨loaded, cap⟩ := clearance hx
  have edge := (max_le_iff.mp cap).2
  have h₁ := (max_le_iff.mp edge).2
  have e : Still (Gates.enter .late) (0, (landed x).2.2) 0 := by
    have ok : (Gates.enter .late).Ok (0, (landed x).2.2) :=
      Bid.minus.mpr ⟨zero_mute, h₁⟩
    have h := (Regular.enter _).reg.at_rest ok
    rw [Hush.enter h rfl] at h
    exact h

  have sy {k s w} (h : Seat .late k s w) :
      Still (Gates.survey .late k) (0, 0, w) (digit k w) :=
    (Regular.survey ..).reg.at_rest (Bid.survey.mpr ⟨zero_mute, zero_faint, h.cap⟩)
  have a := Cruise.late.seat hx
  have b := Cruise.early.seat hx
  have c := Cruise.bits.seat hx
  have p : Primed .late colors (cup x) :=
    ⟨Credit.survey (sy a).ok ⟨trivial, by decide⟩ trivial a,
      Credit.survey (sy b).ok ⟨trivial, by decide⟩ trivial b,
      Credit.survey (sy c).ok ⟨trivial, by decide⟩ trivial c⟩
  have w : Faint (light x) := (Store.whisper p).faint
  exact ⟨loaded, e, sy a, sy b, sy c, p,
    (Regular.tray ..).reg.at_rest (Bid.tray.mpr ⟨zero_mute, w⟩),
    (Regular.dial ..).reg.at_rest (Bid.dial.mpr ⟨zero_mute, w⟩),
    (Regular.read ..).reg.at_rest (Bid.read.mpr
      ⟨zero_mute, zero_faint, w, (max_le_iff.mp edge).1⟩)⟩

private theorem varies [Legacy] [Award] [HarmonicTransfer.FarApart]
    {x y δ} (hx : Bookable x) (hy : Bookable y)
    (hp : 0 < δ) (gap : Repinning.Small (readout y - readout x) δ) :
    ‖light y - light x‖ ≤ vt (-0.0201) * δ := by
  have h : ‖cup y - cup x‖ ≤ Cost.P * (tax * δ) :=
    max_le (certified_diff Cruise.late hx hy hp gap)
      (max_le (certified_diff Cruise.early hx hy hp gap)
        (certified_diff Cruise.bits hx hy hp gap))
  exact (Award.flash_lip (Store.flash (taken hy).primed).ok
    (Store.flash (taken hx).primed).ok).trans (by trop [h, hp])

end Afterglow

end

open Afterglow

theorem moonlightStep :
    WStep (Crossings ExpressLaw FleetLaw Store Credit Bid
      CapsuleExposure.Regular Hush Legacy Award HarmonicTransfer.FarApart
      ExchangeMoments.Serene Marker Aura.Clipped)
      (Moon EveningNews : Moonlight) := by
  filter_upwards
  intros
  let : Moon := ⟨light⟩
  refine ⟨inferInstance, ⟨rfl, taken⟩, ?_⟩
  constructor
  · intro _ hx
    have t := taken hx
    have f := Store.flash t.primed
    have h : Aura.Triple 0 0 (light _) 0 :=
      ⟨⟨⟨_, t.entered.ok, t.entered.eq⟩,
          ⟨_, _, f.ok, f.eq⟩⟩,
        ⟨_, Store.shadow.ok, congrArg Prod.fst Store.shadow.eq⟩⟩
    simpa using! ExchangeMoments.Serene.minus h Marker.level
  · intro _ hx t ht
    have f := Aura.Clipped.minusFlash (Store.flash (taken hx).primed)
    exact dark (f.val (fun k =>
      (k.2.trans (by norm_num : (0.042 : Tick) < 0.055)).not_ge ht))
  · exact fun hx => (Store.whisper (taken hx).primed).norm.trans (by trop)
  · exact varies

end StableCascade.ReturnCalibration

end

end OAI.MathematicalPhysics.NavierStokes
