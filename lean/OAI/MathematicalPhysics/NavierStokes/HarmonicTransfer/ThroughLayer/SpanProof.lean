module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.PreludePlus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Central
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FiberEquations.Vacuum
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Stitch

/-!
# Gauge docket and snapshot propagation

We now have both the prepared data (including `PreludePlus`)
and the cylinder solutions. At each call, working with the data from
all stages (`Braid`):

* `initial`, `logbook`: set up the old snapshot and the incoming
  gauge docket respectively.
* `arrived`: old data matched to seed (handoff on Keep).
* `transmit`: conditional propagation of local and kinematic
  compatibility, including through replay.
* `ring`: total traces agree with the air on the ring. For the
  replayed part, use that replay samples exactly at the point used
  to freeze the old air.
* `fit`: gauge reconstruction hypotheses, using synchronization
  from various stages to verify seam anchors.
* `place`: snapshot **after** reconstruction.
* `span`: combine these (including seam synchronization of the
  fresh snapshots with the old).

Step `spanStep` sets up `Register` and gives `Spans`.
Paper II, A14/A16.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Gauge ContinuationToEmission Segment
open scoped FastPack FastEnds

/-! ## The data at a call -/

open Plus Schwarz

section
open Prelude
wvariable PreludeOK PreludePlus BridgeOK

/-- Solver assertions specialized to one call, to work there
without carrying all the solver hypotheses. -/
structure Braid (c : Call) : Prop where
  ok : (Tune.note c).OK
  launch : Supplies (Tune.note c)
  verify : Verify (Tune.note c)
  old : (wind (Tune.note c)).old.Mark (wind (Tune.note c)).ground
  next : FocusingFixedPoint.Merit (wind (Tune.note c)).new
  transfer : FocusingFixedPoint.Transfer (wind (Tune.note c)) (defect (Tune.note c))
  bridge : Solves c

wvariable FocusingFixedPoint.IsFocusingSolution TuneOK

theorem braid {c : Call} (h : c.OK) : Braid c := by
  have k := PreludeOK.supplies _ h.note
  exact ⟨h.note, k, PreludePlus.verify h.note, FocusingFixedPoint.IsFocusingSolution.old k.good,
    (FocusingFixedPoint.IsFocusingSolution.new k.good).toMerit,
      FocusingFixedPoint.IsFocusingSolution.transfer k.good _, BridgeOK.solves _ h⟩

end

/-! ## The docket and the incoming snapshot -/

section
wvariable Notch Prelude Tune FocusingFixedPoint.Nominal FocusingFixedPoint.Solver Vacuum EmissionFeedback
/-- Supply the incoming gauge with the raw potential (replay plus common). -/
abbrev logbook : Register where
  docket c :=
    (fun s => (EmissionFeedback.state s c).wall,
      fun s => EmissionFeedback.base s c, fun e s => ((Tune.note c).ahead s e).pot)

/-- The old snapshot. -/
def initial (n : Note) : Snap .pre :=
  ⟨Plus.old n, back n, vacuum n⟩

end

attribute [local instance] logbook

/-! ## What replay preserves -/

section
variable [Scale]

theorem eval_replay {s : Segment} (p : pre.Part) {x} (hx : x ∈ s.slab.dom) (θ) :
    Packet.eval x θ (replay s p) =
      freezeSpeed x.1 * Packet.eval (location x) θ p := by
  apply (Packet.hasSum_eval ..).unique
  refine ((Packet.hasSum_eval (location x) θ p).mul_left _).congr_fun fun i => ?_
  rw [replay_at _ _ hx, mul_left_comm]

theorem stay {s : Segment} {x} (hx : x ∈ s.slab.dom) (hz : x ∈ drum) :
    location x ∈ opening := by
  refine ⟨um_add (x := x.2) hz ?_, freeze_keep _⟩
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left
    (um_sub (s.norm_freeze hx.1).le (s.norm_le hx.1)) (norm_nonneg _)).trans (by tfast)

/-- Invisibility survives replay since old values are sampled within `opening`. -/
theorem carry {p : pre.Part} (h : Invisible opening p) (s : Segment) :
    Invisible drum (replay s p) := by
  intro x hx hz θ
  have played {s : Segment} {x} (hx : x ∈ s.slab.dom) (p : s.Part) :
      s.tile.deckS.play p ((x, θ), 0) = Packet.eval x θ p :=
    s.tile.deckS.play_eval _ ⟨⟨⟨hx.1, trivial⟩, trivial⟩, trivial⟩ rfl
  have old := h _ (at_location hx) (stay hx hz) θ
  rw [played (at_location hx)] at old
  rw [played hx, eval_replay _ hx, old, mul_zero]

theorem shrink {c : State pre.tile} {a} [Vacuum] (h : c.Local a opening) :
    c.Local a (drum ∩ Prod.fst ⁻¹' FocusingFixedPoint.join) := by
  have m : drum ∩ Prod.fst ⁻¹' FocusingFixedPoint.join ⊆ opening :=
    fun _ hx => ⟨hx.1, Adjacent.keep hx.2⟩
  exact {
    R x hx hz := h.R x hx (m hz)
    pz x hx hz := h.pz x hx (m hz)
    pa x hx hz := h.pa x hx (m hz)
    axial b i x hx hz := h.axial b i x hx (m hz)
    angular b i x hx hz := h.angular b i x hx (m hz)
    mass b i x hx hz := h.mass b i x hx (m hz)
    wx b i x hx hz := h.wx b i x hx (m hz)
    wa b i x hx hz := h.wa b i x hx (m hz)
    wq b i x hx hz := h.wq b i x hx (m hz)
    unit b i x hx hz := h.unit b i x hx (m hz)
    quiet b i x hx hz := h.quiet b i x hx (m hz)
  }

end

/-! ## Vacuum data across segments -/

section
open FiberEquations
variable [Scale] [EmissionCurve] {s : Segment}

theorem Snap.RimData.add {a b : s.Sky} {p q x} (h : RimData a p x) (k : RimData b q x) :
    RimData (a + b) (p + q) x :=
  ⟨(congrArg₂ (· + ·) h.φ k.φ).trans ((Packet.eval _ _).map_add' _ _).symm,
    (congrArg₂ (· + ·) h.r k.r).trans ((Packet.eval _ _).map_add' _ _).symm⟩

theorem rim_inflate [Inflator] [InflateAPI] (p) {x} (hx : x ∈ s.zone Core) :
    Snap.RimData (inflate s p) p x :=
  let ⟨h, k⟩ := inflate_ring s p _ hx.1.1.1 _ hx.2 x.2
  ⟨h, k⟩

variable [Params] [EmissionCurve.Props]

theorem rim_replay (p : SeedPair) (e) (q : TracePair pre.tile)
    (hq : ∀ x ∈ Snap.zone pre inning, Snap.RimData (p.air e) q x)
    {x} (hx : x ∈ s.zone Core) :
    Snap.RimData (p.oldAir s e) (replay s q.pot, replay s q.flux) x := by
  have ht := hx.1.1.1
  obtain ⟨hf, hk⟩ := freezeFace_keep hx.1
  obtain ⟨h, k⟩ := hq _ ⟨⟨hf, hx.2⟩, hk⟩
  have hm : (x, ringH x.1.2) ∈ s.skin.sky.dom :=
    ⟨hx.1, (Core.offset hx.2).trans_lt (by tfast)⟩
  have hv : (Neck.up x).1 ∈ s.slab.dom := ⟨ht, trivial⟩
  have hl : location (Neck.up x).1 = (Neck.up (freezeFace x)).1 := by
    refine Prod.ext rfl ?_
    dsimp [Neck.up, Schwarz.boost, location, freezeFace]
    ring
  constructor
  · change Hold.cloud s (p.air e).φ _ = Packet.eval _ _ (replay s q.pot)
    rw [Hold.cloud_apply s _ hm, eval_replay _ hv, hl]
    exact congrArg (_ * ·) h
  · change Hold.cloud s (p.air e).v.r _ = Packet.eval _ _ (replay s q.flux)
    rw [Hold.cloud_apply s _ hm, eval_replay _ hv, hl]
    exact congrArg (_ * ·) k

end

section
variable [Scale] {s : Segment}

/-- Regularity obligations for a contribution to a flat potential,
with seam value. -/
structure Value (p : FocusingFixedPoint.Sea) (f : s.Part) : Prop where
  real : star f = f
  norm : ‖f‖ ≤ cost 10
  sync : Packet.Sync FocusingFixedPoint.seam p f

theorem Value.add {p : FocusingFixedPoint.Sea} {f g : s.Part} (h : Value p f) (k : Value 0 g) :
    Value p (f + g) :=
  ⟨by rw [star_add, h.real, k.real], um_add h.norm k.norm,
    by simpa only [add_zero] using h.sync.add k.sync⟩

theorem value_total [ExRad] {d : Delta} (h : d.Ready) (s e) :
    Value 0 ((d.total e).pot s) := by
  have k {p : Piece e} (g : p.Good) : Value 0 (p.pot s) :=
    ⟨g.pot.real s, (g.pot_le s).trans (by tfast), fun i x _ hx he => (g.pot.blank s i x hx he).symm⟩
  exact (k (h.low e).toGood).add (k (h.high e).toGood)

end

section
variable [Scale]

theorem seam_sub : FocusingFixedPoint.seam ⊆ seamTimes := fun _ h => Overlap.early h

theorem mem_pre_slab {s : Segment} {x} (hx : x ∈ s.slab.dom)
    (he : x.1 ∈ FocusingFixedPoint.seam) : x ∈ pre.slab.dom :=
  ⟨mem_pre hx.1 (seam_sub he), hx.2⟩

/-- If two packets agree on Keep, their respective extensions to
a segment (agreeing on Overlap) agree on Overlap. -/
theorem lift_seam {s : Segment} {f g : FocusingFixedPoint.Sea} {a b : s.Part}
    (ha : Packet.Sync FocusingFixedPoint.seam f a) (hb : Packet.Sync FocusingFixedPoint.seam g b)
    (hf : Packet.Sync kept f g) : Packet.Sync FocusingFixedPoint.seam a b :=
  ha.symm.trans ((hf.mono (fun _ h => (Overlap.adjacent h).keep)).left hb)
    (fun _ hx _ => mem_pre_slab hx)

end

namespace Braid
open EmissionFeedback

wvariable LayoutBounds Capacity Birth AxisymmetricTransport SkylineLaw Notch
  Prelude Vacuum FocusingFixedPoint.Nominal FocusingFixedPoint.Solver
    Tune EmissionFeedback Meters Shade ElasticDrive.Demand
variable {c : Call} (h : Braid c)
include h

/-! ## Stage metadata -/

theorem seam_state (s : Segment) :
    State.Sync FocusingFixedPoint.seam (Plus.old (Tune.note c)) (EmissionFeedback.state s c) := by
  cases s
  · exact h.transfer.sync
  · exact ⟨fun j => (h.transfer.sync.wall j).left ((h.bridge.pre.wall j).mono seam_sub),
      fun j b i => (h.transfer.sync.layer j b i).left ((h.bridge.pre.layer j b i).mono seam_sub)⟩

theorem seam_base (s : Segment) :
    Base.Sync FocusingFixedPoint.seam (Plus.back (Tune.note c)) (EmissionFeedback.base s c) := by
  cases s
  · exact h.launch.good.sync
  · exact fun j => (h.launch.good.sync j).left ((h.bridge.preBase j).mono seam_sub)

theorem valid (s : Segment) :
    (EmissionFeedback.state s c).Valid (EmissionFeedback.base s c) :=
  (h.bridge.along s).conforms.valid

theorem valid_old : (Plus.old (Tune.note c)).Valid (back (Tune.note c)) :=
  h.old.valid _

theorem ask (s : Segment) :
    Gauge.Ask s (EmissionFeedback.state s c).wall (EmissionFeedback.base s c) :=
  (h.bridge.along s).gauge (h.next.gauge _ h.verify.symbol)

/-- Pre and emission states agree with full on the respective subsegments. -/
theorem aligned : Stitching.Aligned (state .pre c) (emission c) (state .full c) :=
  ⟨h.bridge.pre, h.bridge.emit⟩

/-! ## Verifying that the seam input agrees with the old snapshot -/

section
wvariable Seed EmissionCurve Notch.Concord

theorem notch {x} (hx : x ∈ Snap.zone pre inning) :
    Notch.Match (Tune.note c) x :=
  Notch.agree h.ok hx.1.1.1.1 hx.2 hx.1.2

theorem few (b i) (x) (hx : x ∈ pre.flimsy.qSlab.dom)
    (hz : x.1.1 ∈ Snap.zone pre inning) :
    Snap.Few (initial (Tune.note c)) c.seed.story b i x := by
  let n := Tune.note c
  have matchAt := (h.notch hz).flows b i hx.1.2 hx.2
  have val (j) : FocusingFixedPoint.play ((Prelude.wind n).old.seed j b i) (Short.up x) =
      Notch.read n x.1.1 b i x.1.2 x.2 j := by
    rw [h.verify.starter]
    exact FocusingFixedPoint.stageDeck.play_eval _ (Short.up_mem hx hz.1.1.1.1) rfl
  refine ⟨(val .m).trans matchAt.m, (val .u).trans matchAt.u, ?_,
    (val .wx).trans matchAt.wx, (val .wa).trans matchAt.wa⟩
  refine (congrArg (fun f : StripFld FocusingFixedPoint.win.tile => f (Short.up x))
    (h.old.momentum (Prelude.defect n) b i)).trans ?_
  exact (val .l).trans matchAt.l

wvariable Seed.Law

theorem arrived : (initial (Tune.note c)).Arrive c.cord c.seed where
  valid := h.valid_old
  layer := h.old.layer _
  wired := by
    intro b i x hx
    change FocusingFixedPoint.play ((Prelude.wind (Tune.note c)).back.weight b i) x = _
    rw [h.verify.backString]
    exact playString _ b i hx
  moments := h.old.moments _
  Y := h.old.area _
  complete := h.verify.complete
  clear e := ((Seed.good _ h.ok).vacuum e).mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
  ring e _ hx := ⟨((h.notch hx).φ e).symm, ((h.notch hx).r e).symm⟩
  good := Seed.good _ h.ok
  positive := Seed.k _ h.ok
  w := FocusingFixedPoint.ProfileData.state_noDrift _ _
  wq := FocusingFixedPoint.ProfileData.state_noWq _ _
  pressure := FocusingFixedPoint.ProfileData.state_pressure _ _
  unit := h.old.unit _
  y x hx :=
    (congrArg (Packet.eval (Notch.cyl x) x.2) h.verify.area).trans (h.notch hx).y
  few := h.few

end

/-!
## Propagate cylinder legality

Kinematic compatibility here is for the *base*; as such it
is simply inherited by replay in the core. The rest of local
legality passes by Pre and Bridge transfer.
-/

theorem kin (s e) :
    (base s c).kin e = replay s ((initial (Tune.note c)).a.kin e) := by
  cases s
  · exact h.verify.kin _
  have hp : (base .pre c).kin e = replay .pre ((initial (Tune.note c)).a.kin e) :=
    h.verify.kin e
  have he : (ebase c).kin e = 0 := h.verify.e_kin e
  exact Stitching.sheet.eq_pkt hp he
    ⟨h.bridge.preBase.kin isOpen_early e, h.bridge.emitBase.kin isOpen_univ e⟩
    ⟨replay_both _ _ _ _, (replay_last _ _ _).symm⟩

theorem transmit [ExRad] [Maker] (k : (initial (Tune.note c)).live opening) (s) :
    (fresh c s).live drum := by
  refine ⟨(h.bridge.along s).region (h.transfer.region drum (shrink k.layer)), ?_⟩
  intro e
  change Invisible _ ((base s c).kin e)
  rw [kin h]
  exact carry (k.kin e) s

/-! ## Supplemental data for the fresh snapshot -/

theorem pre_wire (b i) :
    ∀ x ∈ pre.tile.physS.qSlab.dom, (state .pre c).weight b i x = c.cord b i x.2 := by
  intro x hx
  change FocusingFixedPoint.play ((Prelude.wind (Tune.note c)).front.weight b i) x = _
  rw [h.verify.frontString]
  exact playString _ b i hx

theorem wired (s : Segment) :
    ∀ b i, ∀ x ∈ s.tile.physS.qSlab.dom, (state s c).weight b i x = c.cord b i x.2 := by
  cases s
  · exact h.pre_wire
  intro b i x hx
  refine Stitching.cell.point (h.aligned.matchesLayer .weight b i) hx
    (· = c.cord b i x.2) (h.pre_wire b i x) ?_
  intro hm
  change (emission c).weight b i x = _
  rw [h.bridge.weight]
  exact h.verify.e_string b i hm

theorem quiet (s : Segment) (b i) :
    Quiet Set.univ ((state s c).motion b i).w := by
  have hp : Quiet Set.univ ((state .pre c).motion b i).w := by
    rw [h.bridge.before.w]
    unfold Quiet; intros; rfl
  cases s
  · exact hp
  exact Stitching.quiet hp (h.bridge.last.global_law.quiet b i)
    (h.aligned.matchesLayer .w b i)

/-! ## Incoming traces and match in the air -/

theorem signs (s) :
    Signs (base s c) ((Tune.note c).ahead s) := by
  cases s
  · exact h.verify.signs
  constructor
  · intro e
    exact Stitching.sheet.eq_pkt (h.verify.signs.p e) rfl
      ⟨(h.ok.pot_both e).red, (h.verify.e_P e).symm⟩
      ⟨h.bridge.preBase (.pot e), h.bridge.emitBase (.pot e)⟩
  · intro e
    exact Stitching.sheet.eq_pkt (h.verify.signs.W e) rfl
      ⟨h.ok.W_both e, (h.verify.e_W e).symm⟩
      ⟨h.bridge.preBase (.normal e), h.bridge.emitBase (.normal e)⟩

theorem incoming (s e) :
    (docket c).incoming s e = (Tune.note c).ahead s e :=
  Prod.ext rfl ((h.signs s).W e).symm

section
wvariable Notch.Concord Seed.Law InflateAPI Maker

/-- All three summands (replayed / common / correction) agree at the ring;
doesn't need that the docket is valid yet. -/
theorem ring [EmissionCurve.Props] (s e) (x) (hx : x ∈ Snap.zone s Set.univ) :
    Snap.RimData (centralAir c s e) ((fresh c s).q e) x := by
  change Snap.RimData _ ((docket c).trace s e) _
  rw [Docket.trace, h.incoming]
  exact ((rim_replay c.seed e _ (h.arrived.ring e) hx.1).add (rim_inflate _ hx.1)).add
    (rim_inflate _ hx.1)

wvariable Hold.Law

theorem clear (s : Segment) :
    s.Clear (Snap.zone s Set.univ) (centralAir c s) := by
  intro e
  exact ((((Hold.Law.clear h.arrived.good s e).mono (fun _ h => h.1)).add
    (inflate_vac s _)).add (inflate_vac s _)).mono (fun _ h => h.1)

end

/-!
## Construct the gauge docket

Both segments share the anchor on Overlap. This is immediate from
stage synchronization once we account for the raw incoming potential:
the common trial trace there is zero, and so the incoming potential
synchronizes with the one used with the raw defect.
-/

wvariable ExteriorPotential.SliceAPI Notch.Law

theorem anchors (s) :
    Anchors s (state s c).wall (base s c)
      (fun e => ((Tune.note c).ahead s e).pot) where
  jump := ((h.ok.ahead_jump s).mono (by tfast)).symbol.toSig
  fits := (signs h s).p
  flat e :=
    lift_seam
      ((h.seam_state s).wall.flat (h.seam_base s)
        h.valid_old.wall (h.valid s).wall Overlap.openSet e)
      Packet.Sync.zero (h.verify.flat e)
  seam := by
    have raw (e) := (h.seam_state s).wall.raw (h.seam_base s)
      h.valid_old.wall (h.valid s).wall Overlap.openSet e (h.ok.pot_seam s e)
    exact lift_seam (((raw .inner).add ((h.seam_state s).wall .G)).sub (raw .outer))
      ((h.seam_state s).wall .defect) h.verify.complete.pressure

theorem fit : (docket c).Fit where
  ask := h.ask
  anchors := h.anchors
  valid s := (h.valid s).wall
  gap s := (h.bridge.along s).conforms.gap
  wall := h.bridge.pre.wall
  base := h.bridge.preBase
  H := h.ok.pot_both

/-! ## Snapshot after gauge reconstruction -/

wvariable Gauge.Law

theorem potentials (s e) :
    Value ((initial (Tune.note c)).q e).pot ((fresh c s).q e).pot := by
  have pot := h.ok.ahead_pot s e
  have val : Value _ _ := ⟨pot.real, pot.norm.trans (by tfast), h.ok.pot_seam s e⟩
  exact val.add (value_total (Law.ready h.fit) s e)

wvariable Notch.Concord Seed.Law EmissionCurve.Props InflateAPI Hold.Law

theorem place (s) : (fresh c s).Place c.cord (centralAir c s) where
  valid := h.valid s
  layer := (h.bridge.along s).layer
  wired := h.wired s
  moments := (h.bridge.along s).conforms.moments
  Y := (h.bridge.along s).conforms.Y
  complete := Law.complete h.fit s
  clear := h.clear s
  ring := h.ring s
  ask := h.ask s
  real e := (h.potentials s e).real
  small e := (h.potentials s e).norm
  rate := (h.bridge.along s).rate
  quiet := h.quiet s

theorem span : Span c (initial (Tune.note c)) where
  arrive := h.arrived
  place := h.place
  live := h.transmit
  seam s := ⟨h.seam_state s, h.seam_base s, fun e => (h.potentials s e).sync⟩

end Braid

/-! ## Analytic dependence -/

section
variable [Scale] {ι : Type*} [Fintype ι]
  {X Y : ι → Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝓡 (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝓡 (Y i)]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝓡 Z]

-- Two dependent families and a third component (helps instance cost).
theorem disc_triple {f : 𝓡 → ∀ i, X i} {g : 𝓡 → ∀ i, Y i} {h : 𝓡 → Z}
    (df : ∀ i, Disc (fun z => f z i)) (dg : ∀ i, Disc (fun z => g z i))
    (dh : Disc h) : Disc (fun z => (f z, g z, h z)) :=
  (Disc.pi df).prodMk ((Disc.pi dg).prodMk dh)

end

section
wvariable Notch.Law TuneOK

theorem rig_pot (s e) :
    RigOn (fun c => ((Tune.note c).ahead s e).pot) callSet :=
  (rig_ahead_pot s e).comp TuneOK.rig TuneOK.maps

wvariable BridgeOK

theorem rig_docket : RigOn docket callSet := by
  intro g d k
  exact disc_triple
    (fun s => (BridgeOK.state s d k).fst)
    (fun s => BridgeOK.base s d k)
    (Disc.pi fun e => Disc.pi fun s => rig_pot s e d k)

wvariable PreludeOK PreludePlus FocusingFixedPoint.IsFocusingSolution ExteriorPotential.SliceAPI Gauge.Law

theorem rig {g : 𝓡 → Call} (d : Disc g) (k : ∀ z, ‖z‖ < 1 → (g z).OK) (s) :
    Snap.RigSlice (fun z => fresh (g z) s) := by
  have dx := Law.rig (rig_docket d k) (fun z hz => (braid (k z hz)).fit)
  exact ⟨BridgeOK.state s d k, BridgeOK.base s d k, fun e =>
    (rig_pot s e d k).add
      (((dx.apply e).fst.add (dx.apply e).snd).fst.fst.apply s)⟩

end

/-! ## Collect the witnesses for both snapshots and propagation -/

public theorem spanStep : WStep
    (Notch.Law Notch.Concord Seed.Law Hold.Law PreludeOK PreludePlus FocusingFixedPoint.IsFocusingSolution
      TuneOK BridgeOK Gauge.Law EmissionCurve.Props InflateAPI ExteriorPotential.SliceAPI)
    (Register RegisterOK : Spans) := by
  filter_upwards
  intros
  exact ⟨logbook,
    ⟨rig_docket, fun h => (braid h).fit, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun h => ⟨_, (braid h).span⟩, rig⟩⟩

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
