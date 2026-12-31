module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.ThroughReplay
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuationToEmission.CoupledFeedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Match
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Preparing the incoming data

* Specification: extra information for the focusing data (`PreludePlus`).
* Incoming potential (`Note.ahead`): replay plus common data.
* Old base correction (`Start.enter`) and new, with replay and
  through-fields (`Start.forward`, also restricted as `emit`).
* Anchors for the cylinder solver (`Start.blow`): add nominal,
  set weights and seam fields.

Here we verify the preparation **parameterized** by the flux
adjustment. `PreludeStep` will specialize this parameter to
obtain the prelude with the extra information. Paper II, A14/A16.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Gauge ContinuationToEmission Segment
open scoped FastPack

variable [Scale]

/-!
## The Prelude verification companion

Though `ContinuationToEmission.Prelude` and `ContinuationToEmission.PreludeOK` suffice to run the cylinder
feedback, here we list additional information which allows for
the physical verification. In particular:

* Prescribe the old state on Keep to have zero self flux; record
  that the flat Neumann primitive `flat` vanishes there.
  The notch traces serve as *total* traces (`complete`,
  including the pressure compatibility using the chosen defect).
* For the new evolution the incoming traces `ahead` give the
  base `p, W`. The base kinematic error is just a replay of
  the old error, in particular vanishes on the emission tile.
* Both: string weights from the same force.
-/

section

variable [Capacity]

namespace Note
variable [Notch]

/-- New incoming potential and normal velocity data (flat wall). -/
def ahead (n : Note) (s : Segment) (e : Side) : TracePair s.tile :=
  (replay s (Notch.H n e), replay s (Notch.W n e)) + n.common.pair s

end Note

namespace Plus
open Prelude

abbrev kept : Set 𝓡 := {t | Keep t}

/-- Compatibility of incoming traces with base fields. -/
structure Signs {τ : Tile 𝓡} (a : Base τ) (q : Side → TracePair τ) : Prop where
  p (e) : Packet.red (q e).pot = a.p e
  W (e) : (q e).flux = a.W e

variable [Prelude] [Notch]

abbrev back (n : Note) := (wind n).back.base

abbrev vacuum (n : Note) (e : Side) : TracePair Segment.pre.tile :=
  (Notch.H n e, Notch.W n e)

variable [Vacuum] [FocusingFixedPoint.Nominal]

abbrev old (n : Note) := (wind n).old.state (defect n)

variable [Params] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]

/-- Extra information at a given Note. -/
structure Verify (n : Note) : Prop where
  starter : (wind n).old.seed = Notch.starter n
  area : (old n).wall.y (back n) .outer = FocusingFixedPoint.nominal.oY + Notch.yD n
  flat (e) : Packet.Sync kept ((old n).wall.flat (back n) e) (0 : FocusingFixedPoint.Sea)
  complete : Complete kept (old n).wall (back n) (vacuum n)
  signs : Signs (base n) (n.ahead .pre)
  e_P (e) : Packet.Sync Set.univ (Packet.red (n.ahead .full e).pot) ((ebase n).p e)
  e_W (e) : Packet.Sync Set.univ (n.ahead .full e).flux ((ebase n).W e)
  kin (e) : (base n).kin e = replay .pre ((back n).kin e)
  e_kin (e) : (ebase n).kin e = 0
  symbol : Symbol .pre (FocusingFixedPoint.cut * defect n) (cost 2)
  backString : (wind n).back.weight = stringVol Segment.pre.slab n.stress
  frontString : (wind n).front.weight = stringVol Segment.pre.slab n.stress
  e_string (b i) {x} : x ∈ physS.qSlab.dom →
    weight n b i x = cord n.stress b i x.2

end Plus

variable [Params] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw]
variable [Prelude] [Notch] [Vacuum] [FocusingFixedPoint.Nominal]

/-- Extra information for the prelude (see `PreludeStep`). -/
class PreludePlus : Prop where
  verify {n : Note} : n.OK → Plus.Verify n

end

/-! ## Bounds and seam behavior of the incoming potential -/

section
variable {s : Segment}

theorem Coat.symbol {p a} (h : Coat s p a) : Symbol s p a :=
  .of_low h.norm h.real h.plain.low h.plain.t h.plain.z

theorem Trace.Fits.coat {p} (h : Trace.Fits p) {a} (small : p.Small a) :
    Coat s (p s) a :=
  .of_jet (h.real s) (h.low s) (fun x hx i => small s i x hx)

theorem Trace.Fits.seams {p} (h : Trace.Fits p) :
    Packet.Sync seamTimes (p .pre) (p .full) :=
  fun i x _ => h.sync i x

theorem Trace.Fits.empty {p} (h : Trace.Fits p) :
    Packet.Sync FocusingFixedPoint.seam (p s) (0 : s.Part) :=
  fun i x hx _ => h.blank s i x hx

theorem Notch.Plain.coat {p a} (h : Notch.Plain p a) : Coat .pre p a :=
  .of_box h.real (fun _ => h.pays)

variable [Capacity]

namespace Common.Fits

variable {p A B} (h : Common.Fits p A B)
include h

theorem coat_pot : Coat s (p.pot s) A := h.pot.coat h.potSmall
theorem coat_flux : Coat s (p.flux s) B := h.flux.coat h.fluxSmall
theorem coat_red : Coat s (Packet.red (p.pot s)) B :=
  .mk' h.coat_pot.red.plain (fun i x hx => (h.gradSmall s i x hx).norm)

end Common.Fits

namespace Note.OK
variable [Params] [Notch] {n : Note} (h : n.OK)
include h

theorem pot_seam (s e) :
    Packet.Sync FocusingFixedPoint.seam (Notch.H n e) (n.ahead s e).pot :=
  (replay_old s _).right ((Packet.Sync.of_eq (add_zero _).symm).left
    (.add .refl h.call.common.pot.empty.symm))

theorem pot_both (e) :
    Packet.Sync seamTimes (n.ahead .pre e).pot (n.ahead .full e).pot :=
  (replay_both _ _ _ _).add h.call.common.pot.seams

theorem W_both (e) :
    Packet.Sync seamTimes (n.ahead .pre e).flux (n.ahead .full e).flux :=
  (replay_both _ _ _ _).add h.call.common.flux.seams.red

end Note.OK
end

section
wvariable Notch.Law

theorem rig_ahead_pot (s e) :
    RigOn (fun n => (Note.ahead n s e).pot) noteSet := by
  intro n d hm
  exact (((Notch.rig_H d hm).apply e).cmap (replay s)).add (d.fst.snd.fst.apply s)

namespace Note.OK
variable {n : Note} (h : n.OK)
include h

theorem H_coat (e) : Coat .pre (Notch.H n e) (cost (-1.8)) :=
  ((Notch.fits h).H_plain e).coat

theorem W_coat (e) : Coat .pre (Notch.W n e) (cost (-1.8)) :=
  ((Notch.fits h).W_plain e).coat

theorem yD_coat : Coat .pre (Notch.yD n) (cost (-0.3)) :=
  (Notch.fits h).yD_plain.coat

theorem ahead_pot (s e) : Coat s (n.ahead s e).pot (cost 7) :=
  (((h.H_coat e).replay s).mono (by tfast)).add h.call.common.coat_pot

theorem ahead_red (s e) : Coat s (Packet.red (n.ahead s e).pot) (cost (-1.6)) := by
  change Coat s (Packet.red (_ + _)) _
  rw [map_add]
  exact (((h.H_coat e).replay s).red.mono (by tfast)).add h.call.common.coat_red

theorem ahead_flux (s e) : Coat s (n.ahead s e).flux (cost (-1.6)) :=
  (((h.W_coat e).replay s).mono (by tfast)).add h.call.common.coat_flux.red

/-- The *jump* is small: the common potential cancels. -/
theorem ahead_jump (s) :
    Coat s ((n.ahead s .inner).pot - (n.ahead s .outer).pot) (cost (-1.8)) := by
  change Coat s ((_ + _) - (_ + _)) _
  rw [add_sub_add_right_eq_sub]
  exact ((h.H_coat _).replay s).sub ((h.H_coat _).replay s)

end Note.OK
end

/-!
## Base corrections in the prelude

Along with the old state we need its continuation through the new
evolution: the old base fields (minus nominal) are replayed with
the freeze, then through-fields added. Here we give these corrections,
their bounds, kinematics, and synchronization. Everything still
parameterized by the flux adjustment.
-/

namespace Start

section

/-- Base flux adjustment. -/
abbrev Fee := Side → FocusingFixedPoint.Sea

-- Prices used for the base.
abbrev room := scalePowerNorm (-0.0012)
abbrev slack := scalePowerNorm (-0.0009)
abbrev sway := scalePowerNorm (-0.0003)

/-- Cost of flux adjustment; stringent except for outer mean. -/
structure Budget (s : Segment) (f : Side → s.Part) : Prop where
  inner : Coat s (f .inner) room
  outer : Coat s (f .outer) slack
  pane : Coat s (Packet.pane (f .outer)) room

/-- Cost of base correction on a segment. -/
structure Small (s : Segment) (a : Base s.tile) : Prop where
  y : Coat s a.y sway
  f : Budget s a.f
  p (e) : Coat s (a.p e) room
  W (e) : Coat s (a.W e) room

theorem Budget.zero : Budget .pre 0 :=
  ⟨(Coat.zero _).mono (by tfast), (Coat.zero _).mono (by tfast), by
    rw [Pi.zero_apply, map_zero]
    exact (Coat.zero _).mono (by tfast)⟩

theorem Budget.coat {s f} (h : Budget s f) (e) : Coat s (f e) slack := by
  cases e
  · exact h.inner.mono (by tfast)
  · exact h.outer

theorem Small.coat {s a} (h : Small s a) (i) : Coat s (a i) sway := by
  cases i with
  | y => exact h.y
  | f e => exact (h.f.coat e).mono (by tfast)
  | pot e => exact (h.p e).mono (by tfast)
  | normal e => exact (h.W e).mono (by tfast)

variable [Capacity] [Notch] (n : Note) (f : Fee)

/-- Old correction. -/
def enter : Base pre.tile :=
  .mk (Notch.yD n) f (fun e => Packet.red (Notch.H n e)) (Notch.W n)

/-- New correction. With axial shift, the lab-frame time derivative
`dt+U dz` takes a reprise to a replay. Thus we use reprise for
area and replay for flux, also subtracting the (primitive) flux
of the common field so the kinematic error replays. -/
def forward (s : Segment) : Base s.tile :=
  .mk (reprise s (Notch.yD n))
    (fun e => replay s (f e) - n.common.flux s)
    (fun e => Packet.red (n.ahead s e).pot)
    (fun e => (n.ahead s e).flux)

/-- On emission tile. -/
def emit : Base timeTile :=
  fun i => emitting (forward n f .full i)

theorem emit_sync : Base.Sync Set.univ (forward n f .full) (emit n f) :=
  fun _ => emitting_sync _ _

theorem forward_kin (s e) :
    (forward n f s).kin e = replay s ((enter n f).kin e) := by
  change _ - (Packet.red (_ - _) + (replay _ _ + Packet.red _)) = replay s (_ - (_ + _))
  erw [show (forward n f s).y = reprise s (Notch.yD n) from rfl, clock_reprise,
    map_sub, red_replay,
    add_comm (replay s (Notch.W n e)), ← add_assoc, sub_add_cancel,
    map_sub, map_add (replay s) (Packet.red _)]
  rfl

theorem emit_kin (e) : (emit n f).kin e = 0 := by
  have h := (emit_sync n f).kin isOpen_univ e
  rw [forward_kin] at h
  refine Pack.ext fun i => TrigonometricField.ext fun x hx => ?_
  exact (h i x (emitting_sub hx) hx trivial).symm.trans
    (replay_last _ _ Set.univ i x (emitting_sub hx) hx trivial)

variable [Params] {n} (h : n.OK)

include h

theorem forward_emit :
    Base.Sync seamTimes (forward n f .pre) (emit n f) := by
  have both : Base.Sync seamTimes (forward n f .pre) (forward n f .full) := by
    intro i
    cases i with
    | y => exact reprise_both _ _ _ _
    | f e => exact (replay_both _ _ _ _).sub h.call.common.flux.seams
    | pot e => exact (h.pot_both e).red
    | normal e => exact h.W_both e
  exact fun i j x hx hx' he => (both i j x hx (emitting_sub hx') he).trans
    (emit_sync n f i j x (emitting_sub hx') hx' trivial)

theorem enter_forward :
    Base.Sync FocusingFixedPoint.seam (enter n f) (forward n f .pre) := by
  intro i
  cases i with
  | y => exact reprise_old _ _
  | f e =>
      refine Packet.Sync.left ?_ ((replay_old _ _).sub h.call.common.flux.empty.symm)
      erw [sub_zero]
      exact .refl
  | pot e => exact (h.pot_seam _ _).red
  | normal e =>
      refine Packet.Sync.left ?_ ((replay_old _ _).add h.call.common.flux.empty.red.symm)
      erw [map_zero, add_zero]
      exact .refl

end

wvariable Notch.Law

section

variable {n : Note} (h : n.OK) {f : Fee} (k : Budget .pre f)
include h k

theorem enter_small : Small .pre (enter n f) where
  y := h.yD_coat.mono (by tfast)
  f := k
  p e := (h.H_coat e).red.mono (by tfast)
  W e := (h.W_coat e).mono (by tfast)

theorem forward_small (s) : Small s (forward n f s) where
  y := (h.yD_coat.reprise s).mono (by tfast)
  p e := (h.ahead_red s e).mono (by tfast)
  W e := (h.ahead_flux s e).mono (by tfast)
  f := by
    have hc := h.call.common.coat_flux (s := s)
    exact {
      inner := (k.inner.replay s).sub (hc.mono (by tfast))
      outer := (k.outer.replay s).sub (hc.mono (by tfast))
      pane := by
        change Coat s (Packet.pane (_ - _)) _
        erw [map_sub, pane_replay]
        exact (k.pane.replay s).sub (hc.pane.mono (by tfast)) }

end

variable {g : 𝓡 → Note} (d : Disc g) (k : ∀ z, ‖z‖ < 1 → (g z).OK)
  {f : 𝓡 → Fee} (df : ∀ e, Disc (fun z => f z e))
include d k df

theorem disc_enter : Disc (fun z => enter (g z) (f z)) := by
  refine Disc.pi fun i => ?_
  cases i with
  | y => exact Notch.rig_yD d k
  | f e => exact df e
  | pot e => exact ((Notch.rig_H d k).apply e).cmap Packet.red
  | normal e => exact (Notch.rig_W d k).apply e

theorem disc_forward (s) : Disc (fun z => forward (g z) (f z) s) := by
  have t : Disc (fun z => (g z).common.flux s) := d.fst.snd.snd.fst.apply s
  refine Disc.pi fun i => ?_
  cases i with
  | y => exact (Notch.rig_yD d k).cmap (reprise s)
  | f e => exact ((df e).cmap (replay s)).sub t
  | pot e => exact (rig_ahead_pot s e d k).cmap Packet.red
  | normal e => exact (((Notch.rig_W d k).apply e).cmap (replay s)).add (t.cmap Packet.red)

theorem disc_emit : Disc (fun z => emit (g z) (f z)) :=
  Disc.pi fun i => ((disc_forward d k df .full).apply i).cmap emitting

end Start

/-! ## The played string force -/

section

variable [Params] [Skyline] [Layout] [ChargingGeometry.Selected] [SkylineLaw]

theorem playString {τ : Tile 𝓡} [FrameCap (τ.prod zTile)] [CellCap (τ.prod zTile)]
    (σ b i) {x} (hx : x ∈ τ.physS.qSlab.dom) :
    τ.deckQ.play (stringVol (τ.prod zTile) σ b i) x = cord σ b i x.2 := by
  have hv := τ.deckQ.dom hx
  rw [stringVol_eq, Deck.play_single, Deck.voice_zero,
    TrigonometricField.pull_apply _ _ hx, TrigonometricField.snd_apply _ hv,
    stringFld_apply _ _ _ hv.2, cord_apply _ _ _ hx.2]
  rfl

end

namespace Start

section
wvariable Capacity SkylineLaw

/-- String-force weights on Pre, packets. -/
def stringPre (n : Note) : FocusingFixedPoint.Bulk :=
  stringVol pre.slab n.stress

/-- String-force weights on emission tile, physical. -/
def stringE (n : Note) : physS.FVol :=
  fun b i => TrigonometricField.snd (stringFld qBand n.stress b i)

theorem stringE_apply (n b i) {x} (hx : x ∈ physS.qSlab.dom) :
    stringE n b i x = cord n.stress b i x.2 :=
  TrigonometricField.snd_apply _ hx

theorem sync_string (n b i) :
    TrigonometricField.Sync seamTimes (FocusingFixedPoint.play (stringPre n b i)) (stringE n b i) :=
  fun _ hx hx' _ => (playString (τ := pre.tile) _ _ _ hx).trans
    (stringE_apply _ _ _ hx').symm

theorem rig_stringPre : RigOn stringPre noteSet :=
  fun _ d _ => stringVol_disc d.fst.fst.snd.snd

theorem rig_stringE : RigOn stringE noteSet := by
  intro g d _
  refine Disc.pi fun b => .pi fun i => ?_
  have e : Disc (fun z => stringFld qBand (g z).stress b i) :=
    (d.fst.fst.snd.snd.smul (.const _)).congr fun _ _ => (stringFld_scale ..).symm
  exact e.cmap TrigonometricField.snd

variable [FarApart] {n : Note}

omit [Skyline] [Layout] [ChargingGeometry.Selected] [SkylineLaw] in
private theorem price_le (h : n.OK) : price n.stress ≤ scalePowerNorm (-2) :=
  (price_small h.call.request.stress).trans (by tfast)

theorem stringE_fit (h : n.OK) (b i) :
    TrackFit .wide (track b i) (stringE n b i) (scalePowerNorm (-2)) := by
  refine (TrackFit.snd (stringFld_real ..) ?_).mono
    ((stringFld_norm ..).trans (price_le h))
  refine ⟨_, fun _ hx =>
    TrigonometricField.rateAt_of_jet hx (by tfast) (stringFld_jet _ _ _ hx) (fun s hs => ?_)⟩
  rw [smul_eq_mul, mul_one]
  exact hs.trans (by tfast)

end

/-! ## Priming the bases with nominal fields -/

section
variable {τ υ : Tile 𝓡} [CellCap (τ.prod zTile)] [CellCap (υ.prod zTile)]

/-- Add in nominal fields. Intended to satisfy base kinematics by themselves. -/
def prime (d : AxisymmetricTransport.Sheet τ) (a : Base τ) : Base τ :=
  .mk (d.oY + a.y) (fun e => d.oF + a.f e) a.p a.W

variable {d : AxisymmetricTransport.Sheet τ} {d' : AxisymmetricTransport.Sheet υ} {a : Base τ}

theorem prime_y (d : AxisymmetricTransport.Sheet τ) (a : Base τ) :
    (prime d a).y - d.oY = a.y := add_sub_cancel_left _ _

theorem prime_f (d : AxisymmetricTransport.Sheet τ) (a : Base τ) (e) :
    (prime d a).f e - d.oF = a.f e := add_sub_cancel_left _ _

theorem prime_real (hd : d.Good) (ha : ∀ i, star (a i) = a i) :
    star (prime d a) = prime d a := by
  funext i
  rw [Pi.star_apply]
  cases i with
  | y => exact (star_add ..).trans (congrArg₂ _ hd.single_oY.real (ha _))
  | f _ => exact (star_add ..).trans (congrArg₂ _ hd.single_oF.real (ha _))
  | pot _ => exact ha _
  | normal _ => exact ha _

theorem prime_sync {a' : Base υ} {s} (h : Base.Sync s a a')
    (hy : Packet.Sync s d.oY d'.oY) (hf : Packet.Sync s d.oF d'.oF) :
    Base.Sync s (prime d a) (prime d' a') := by
  intro i
  cases i with
  | y => exact hy.add (h _)
  | f _ => exact hf.add (h _)
  | pot _ => exact h _
  | normal _ => exact h _

theorem prime_kin [Challenge] [Vacuum] (hd : d.Law) (a : Base τ) (e) :
    (prime d a).kin e = a.kin e := by
  change Packet.dt (_ + _) + U • Packet.dz (_ + _) - (Packet.red (_ + _) + a.W e) = _
  rw [map_add, map_add, smul_add, add_add_add_comm, map_add, hd.kin_o,
    algebraMap_smul, add_assoc (_ + _ • _), add_sub_add_left_eq_sub]
  rfl

theorem disc_prime {a : 𝓡 → Base τ} (h : Disc a) (d : AxisymmetricTransport.Sheet τ) :
    Disc (fun z => prime d (a z)) := by
  refine Disc.pi fun i => ?_
  cases i with
  | y => exact (Disc.const _).add (h.apply _)
  | f _ => exact (Disc.const _).add (h.apply _)
  | pot _ => exact h.apply _
  | normal _ => exact h.apply _

end

/-! ## Assembling the solver inputs -/

section
wvariable Capacity SkylineLaw FocusingFixedPoint.Nominal

/-- Anchor from a Pre base correction and stress. -/
def anchor (n : Note) (a : Base pre.tile) : FocusingFixedPoint.Anchor :=
  (prime FocusingFixedPoint.nominal a, stringPre n)

wvariable Notch

/-- Pre solver input. Use the old correction on the back,
the new correction on the front; `Notch` sets the remaining fields. -/
def blow (n : Note) (f : Fee) : FocusingFixedPoint.Wind :=
  Notch.wind n (anchor n (enter n f)) (anchor n (forward n f .pre))

abbrev back (n : Note) (f : Fee) := (blow n f).back.base

abbrev front (n : Note) (f : Fee) := (blow n f).front.base

/-- Solver base on emission tile from new correction there. -/
def last [AxisymmetricTransport] (n : Note) (f : Fee) : Base timeTile :=
  prime AxisymmetricTransport.emission (emit n f)

end

section
wvariable Capacity SkylineLaw FocusingFixedPoint.NominalLaw LayoutBounds FarApart

theorem anchor_good [Memory.Theory] {n : Note} (h : n.OK)
    {a : Base FocusingFixedPoint.win.tile} (ha : Small .pre a) :
    (anchor n a).Good where
  real := Prod.ext (prime_real FocusingFixedPoint.NominalLaw.law.toGood (fun i => (ha.coat i).real))
    (stringVol_real _)
  fee hx := {
    y := (prime_y FocusingFixedPoint.nominal a).symm ▸ ha.y.box hx
    f_inner := (prime_f FocusingFixedPoint.nominal a .inner).symm ▸ ha.f.inner.box hx
    f_outer := (prime_f FocusingFixedPoint.nominal a .outer).symm ▸ ha.f.outer.box hx
    f_pane := (prime_f FocusingFixedPoint.nominal a .outer).symm ▸ ha.f.pane.box hx
    p e := (ha.p e).box hx
    W e := (ha.W e).box hx }
  weight _ _ _ hx := (stringVol_pays _ _ _ _ _ hx).mono (price_le h)

wvariable Notch.Law

theorem blow_good [Memory.Theory] {n} (h : Note.OK n) {f} (k : Budget .pre f) :
    (blow n f).Good :=
  (Notch.fits h).good (anchor_good h (enter_small h k))
    (anchor_good h (forward_small h k .pre))
    (prime_sync (enter_forward f h) .refl .refl) (fun _ _ => .refl)

end

section
wvariable SkylineLaw FocusingFixedPoint.Nominal Notch.Law

theorem disc_blow {g : 𝓡 → Note} (d : Disc g) (k : ∀ z, ‖z‖ < 1 → (g z).OK)
    {f : 𝓡 → Fee} (df : ∀ e, Disc (fun z => f z e)) : Disc (fun z => blow (g z) (f z)) :=
  have ds := rig_stringPre d k
  have db := disc_prime (disc_enter d k df) FocusingFixedPoint.nominal
  have df' := disc_prime (disc_forward d k df .pre) FocusingFixedPoint.nominal
  (db.prodMk ds).prodMk ((df'.prodMk ds).prodMk ((Notch.rig_boost d k).prodMk (Notch.rig_β d k)))

end

section
wvariable SkylineLaw FocusingFixedPoint.NominalLaw Notch

set_option backward.isDefEq.respectTransparency false in
theorem front_kin (n f e) :
    (front n f).kin e = replay .pre ((back n f).kin e) := by
  change (prime FocusingFixedPoint.nominal _).kin _ =
    replay .pre ((prime FocusingFixedPoint.nominal _).kin _)
  rw [prime_kin FocusingFixedPoint.NominalLaw.law, prime_kin FocusingFixedPoint.NominalLaw.law]
  exact forward_kin n f _ e

end

section
wvariable SkylineLaw FocusingFixedPoint.NominalSync Notch

theorem last_sync (f) {n} (h : Note.OK n) :
    Base.Sync seamTimes (front n f) (last n f) :=
  prime_sync (forward_emit f h)
    (FocusingFixedPoint.NominalSync.sync.oY.mono (Set.subset_univ _))
    (FocusingFixedPoint.NominalSync.sync.oF.mono (Set.subset_univ _))

end

section
variable [Capacity] [Notch] [Challenge] [Vacuum] [AxisymmetricTransport] [BedLaw]

theorem last_kin (n f e) : (last n f).kin e = 0 :=
  (prime_kin BedLaw.law _ e).trans (emit_kin n f e)

end

wvariable Notch.Law AxisymmetricTransport

theorem last_shallow {n} (h : Note.OK n) {f} (k : Budget .pre f) :
    VacuumFeedback.Shallow (last n f) :=
  have he (i) : Packet.Pale .wide (emit n f i) VacuumFeedback.Repair.radius :=
    (((forward_small h k .full).coat i).mono (by tfast)).pale
  { y := (prime_y AxisymmetricTransport.emission _).symm ▸ he .y
    f e := (prime_f AxisymmetricTransport.emission _ e).symm ▸ he (.f e)
    p _ := he _
    W _ := he _ }

end Start

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
