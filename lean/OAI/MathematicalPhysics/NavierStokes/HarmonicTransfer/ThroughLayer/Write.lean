module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.VacuumClosure
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.VacuumOfShortConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SeedStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StateSync
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Segment.Paste
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Resize
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Record the short flight

Horizontal gluing at the through-field fixed point (Paper II A16),
giving fields on the Lab rail. Here we also verify overlap with
the incoming flight and the regular jet.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.ThroughLayer
open Analysis.AsymptoticField Gauge Schwarz FiberEquations
open scoped FastPack FastEnds

/-! ## Agreement of the two exact solutions

The vacuum fields agree on one side, over the whole middle, by the
feedback of Cauchy data. The end solver's overlap lemma then shows
agreement of stories and both sides of the vacuum, cf. Paper II A16.
-/

theorem switch_id {R} [CommRing R] (u v w x : R) :
    u + ((1 - x) * v + x * w) = (1 - x) * (u + v) + x * (u + w) := by ring

theorem ring_id {R} [AddCommGroup R] {through self change globe : R}
    (old : R) (h : through = change + (globe - self)) :
    old + through + self = old + change + globe := by
  rw [h, ← add_assoc, add_assoc, sub_add_cancel]

namespace Segment
variable [Scale] [EmissionCurve] (s : Segment)

theorem mid_sub : s.zone Mid ⊆ s.zone Core :=
  fun _ hx => ⟨hx.1, hx.2.core⟩

theorem mid_step (x : Face) (hx : x ∈ s.zone Mid)
    (u v : 𝓡) (hu : ‖u‖ ≤ ‖K‖⁻¹) (_ : ‖v‖ ≤ ‖K‖⁻¹) :
    x + ((0, u), v) ∈ s.zone Mid := by
  constructor
  · simpa [skin_mem] using hx.1
  · change Mid (x.1.2 + u)
    exact broad_mid (by rw [add_sub_cancel_left]; exact hu.trans (by tfast)) hx.2

theorem agree_mid [CollarLaw] {old through self change globe : s.Sky}
    (hv : s.column.Vacuum (s.zone Core) s.surface (old + through + self))
    (hw : s.column.Vacuum s.skin.dom s.surface (old + change + globe))
    {q : TracePair s.tile} (h : AtRing (scalePowerNorm 0.1) through q)
    (k : AtRing (scalePowerNorm 0.1) (change + (globe - self)) q) :
    s.column.AirEq (s.zone Mid) (old + through + self) (old + change + globe) := by
  refine CollarLaw.ring _ s.mid_sub s.mid_step (hv.mono s.mid_sub)
    (hw.mono (fun _ h => h.1)) ?_
  rintro ⟨⟨t, x⟩, θ⟩ hx
  have ht := (s.skin_mem).mp hx.1
  obtain ⟨h₁, h₂⟩ := h t ht x hx.2 θ
  obtain ⟨k₁, k₂⟩ := k t ht x hx.2 θ
  constructor
  · apply ring_id
    exact h₁.trans k₁.symm
  · apply ring_id
    exact h₂.trans k₂.symm

end Segment

namespace Trial
wvariable Tune Seed Maker Inflator Register EmissionCurve

theorem air_eq (x : Trial) (s) :
    x.air s = x.call.carry s + (fun _ => x.slow.changeAir s) + world x.delta x.ends s := rfl

wvariable Central SkylineLaw Echo InflateAPI CollarLaw

theorem coupled (x : Trial) (h : Ran x)
    (fixed : x.through = x.call.common) (s : Segment) :
    s.Coupled x.ends (x.call.carry s) (centralAir x.call s) (x.air s) where
  core := by
    have hr := h.ring s
    rw [fixed] at hr
    exact s.agree_mid ((h.across s).vacuum .inner) (h.valid.air.vac s .inner)
      ((inflate_ring s _).mono (by tfast)) (hr.mono (by tfast))
  jp := by
    rw [centralAir_eq, s.jp, air_eq, s.jp, h.world.jumpP]
    exact switch_id ..
  jf := by
    rw [centralAir_eq, s.jf, air_eq, s.jf, h.world.jumpF]
    exact switch_id ..

end Trial

/-! ## Writing on a request -/

open ChamberSolution

namespace Segment
variable [Scale] {s : Segment}

theorem real_weaken [EmissionCurve] {a} (h : PairedChord a) :
    Airwise (fun f => star f = f) (s.weakenAir (a s)) := by
  have R {f} (e : star f = f) : star (s.weakenSky f) = s.weakenSky f := by
    refine TrigonometricField.ext fun x hx => ?_
    rw [TrigonometricField.star_apply, weakenSky_apply _ hx, ← TrigonometricField.star_apply, e]
  exact ⟨R (h.φ.real s), R (h.r.real s), R (h.z.real s), R (h.ang.real s)⟩

end Segment

section
wvariable TicketOK Central

def page (s : Segment) (r : Request) :=
  s.paste (center s (turn r).call) (EndPlay.sol (turn r).cue s)

local instance writeShort : Short where
  book := page
  -- keep the height at stronger width than the rest of the layer
  rim s r i := TrigonometricField.build _ ((page s r).rim i).h
  wire r := (turn r).cue.cord
  air s r := (turn r).cue.air s
  jump s r := (turn r).jump s

open Short

variable {r : Request}

theorem wrote_world : ShortWorld where
  witness {r} hr := by
    have ran := TicketOK.ran r hr
    refine ⟨_, ran.inlet, fun _ => rfl, ran.world, ?_⟩
    have e : (turn r).through = Harp.tone r := congrArg Prod.fst (TicketOK.fixed _ hr)
    rw [← e]
    exact ran.tell

wvariable InflateAPI CollarLaw EndPlay.Law

theorem cross (hr : r.OK) (s : Segment) :
    s.Crossed (center s (Harp.call r)) (centralAir (Harp.call r) s)
      (EndPlay.sol (turn r).cue s) (air s r) := by
  let x := turn r
  have h := TicketOK.ran _ hr
  have k := TicketOK.fixed _ hr
  have e : EndPlay.echo x.cue = x.ends := congrArg Prod.snd k
  have c := Trial.coupled x h (congrArg Prod.fst k) s
  rw [← e] at c
  exact (EndPlay.Law.reply h.valid).cross (h.across s) c

wvariable FarApart EmissionCurve.Props
variable [PagesTheory]

theorem joins (hr : r.OK) (s : Segment) :
    s.Pasted (book s r) (center s (Harp.call r)) (EndPlay.sol (turn r).cue s) :=
  s.pasted (cross hr s).belt

wvariable CentralOK

theorem wrote_mid : ShortMid := by
  constructor
  intro r hr s b i x hx hm
  have g := CentralOK.view (Harp.call r) s b i x hx hm.core
  have h := fld_storyEq_iff.mp (joins hr s).mid
  have e j := h.cell j _ ⟨hx.1.1, hm⟩ b i _ hx.1.2 _ hx.2
  exact {
    u := (e .u).trans g.u
    v := (e .v).trans g.v
    w := (e .w).trans g.w
    m := (e .m).trans g.m
    wx := (e .wx).trans g.wx
    wa := (e .wa).trans g.wa
    wq := (e .wq).trans g.wq
    k := (e .k).trans g.k
  }

wvariable HarpOK

section
wvariable LayoutBounds

theorem verify (r : Request) (hr : r.OK) (s : Segment) : Good r s := by
  have mid := CentralOK.run hr.call s
  have ran := TicketOK.ran _ hr
  have ans := EndPlay.Law.reply ran.valid
  have me := (ans.bounds s).markings ans.sung
  have pair := joins hr s
  have m := pair.markings mid.mark me
  have margin (i) (x) (hx : x ∈ s.skin.dom) :
      rim s r i x = ((book s r).rim i).h x :=
    TrigonometricField.build_apply (a := s.skin) ⟨((book s r).rim i).h.reg, _, m.rim i⟩ hx
  exact {
    sound := {
      laws := pair.plays (mid.plays.mono s.mid_sub) (ans.plays s)
      traces i := pair.touch (cross hr s) mid.mark.low me.low m.low
        ((mid.touch i).mono s.mid_sub)
      poised := m.poised.imp (fun _ => trivial) id
      realAir i := Segment.real_weaken (ran.valid.air.chord i)
      height := m.narrow.trans_lt (by tfast)
      rim := m.low.rim
      coefficient b i _ hx := (s.weight_apply (cord r.stress) b i hx).trans
        (cord_apply _ _ _ hx.2)
      quiet := m.quiet
      marker := m.marker
      speed := Scroll.velocity_bound _ floor_short (m.size.trans (by tfast))
      density := ((book s r).norm_cell .m).trans (m.size.trans (by tfast))
    }
    slim := m.size.trans (by tfast)
    valid := cord_valid hr.stress
    height := m.narrow
    narrow := fun i => TrigonometricField.norm_le fun x hx => by
      rw [margin i x hx]
      exact (m.rim i x hx).norm
    height_eq i := TrigonometricField.ext fun _ hx => (weaken_apply _ hx).trans (margin i _ hx)
    wire_jet b i _ hq :=
      (stringFld_jet _ b i hq).mono ((price_small hr.stress).trans (by tfast))
    breeze := ran.valid.norm s
    wind := ran.wind s
    blank _ hx := ran.world.zero s _ hx.1 hx.2
    ends := ⟨_, ans.bounds s, pair.ends⟩
  }

theorem wrote_ok : ShortOK := by
  have rig_cue := TicketOK.rig_cue
  have rig_sol := EndPlay.Law.rig_sol.comp rig_cue
    (fun _ h => (TicketOK.ran _ h).valid)
  have rig_mid s := (CentralOK.rig s).comp Harp.rig_call Harp.maps_call
  have rig_book s : RigOn (book s) requestSet :=
    fun _ d hm => s.paste_disc (rig_mid s d hm) ((rig_sol d hm).apply s)
  refine {
    good := verify
    atmosphere := fun _ hr => (TicketOK.ran _ hr).valid.air
    story := rig_book
    air := fun s => rig_cue.snd.snd.apply s
    wire := rig_cue.fst
    jump := TicketOK.rig_jump
    rim := ?_ }
  intro s _ d hm
  refine Disc.pi fun i => TrigonometricField.disc_iff.mpr fun x hx => ?_
  have k := (Story.disc_iff.mp (rig_book s d hm)).2 (.h i)
  refine (TrigonometricField.disc_iff.mp k x hx).congr fun z hz => ?_
  exact ((congrArg (fun f : s.Ground => f x)
    ((verify _ (hm _ hz) s).height_eq i)).symm.trans (weaken_apply _ hx))

end

/-! ## Seam with the long flight -/

wvariable Seed.Seam TuneOK Incident.ChangeAirLaw

theorem wrote_seam : ShortSeam where
  seam {r} hr s := by
    have ans := EndPlay.Law.reply (TicketOK.ran _ hr).valid
    have mid := (CentralOK.run hr.call s).seam
    have e := fld_storyEq_iff.mp ((joins hr s).seam
      (mid.mono (Set.inter_subset_inter_left _ s.mid_sub)) (ans.init s))
    exact e.trans ((same_old _ s).trans ((Seed.seam _ hr.note).mono overlap_keep))
  play {r} hr s := by
    intro i t ht x a h hh
    let p : Face := ((t, x), a)
    have hp : p ∈ s.skin.dom := (s.skin_mem).mpr ht
    have hph : (p, h) ∈ s.skin.sky.dom := ⟨hp, hh⟩
    have inc : listen (p, h) (r.slow.changeAir s) = Incident.sample (r.slow.change s) t x a h :=
      ((Incident.ChangeAirLaw.good hr.slow).good s).eval hph
    change listen (p, h) (s.weakenAir
      ((seed (Harp.note r)).oldAir s i + r.slow.changeAir s + EmissionCurve.solve i (jump s r))) = _
    rw [listen_weaken hph, listen_add, listen_add, listen_oldAir hph, inc,
      listen_same (Seed.matchAir _ hr.note i) (freezeFace_keep hp) hh]
    rfl

end

public theorem write [PagesTheory] :
    WStep
      (TicketOK InflateAPI CollarLaw EndPlay.Law EmissionCurve.Props CentralOK HarpOK
        Seed.Seam TuneOK Incident.ChangeAirLaw LayoutBounds)
      (Short ShortWorld ShortMid ShortOK : ShortSeam) := by
  filter_upwards
  intros
  exact ⟨writeShort, wrote_world, wrote_mid, wrote_ok, wrote_seam⟩

/-! ## Transmission of the regular jet through feedback

For one coefficient (take real parts), write:

* `b`: bias, `d`: demand plus target variation,
  `u`: boost.
* `q`: what the cylinder reads, also the bore observation
  of the inner cylinder self-field change (`observed`).
* `x`: observation for the vacuum jump change, `r`: incident report.

The through-field tell feeding the cylinder is r + (x − q). Thus
its jet targeting identity becomes exactly what `ShortJet` needs.
-/

open ContinuationToEmission

theorem rearrange [Scale] {q u b d r x : 𝓡}
    (h : q + u = b + (d - (r + (x - q)))) : x + r + u = b + d := by
  linear_combination h

section
wvariable RegisterOK BridgeOK Gauge.Law PhysicalExtension.Laws ExteriorPotential.SliceAPI
open EmissionFeedback

theorem observed {c : Call} (hc : c.OK) {t} (ht : t ∈ timeTile.dom)
    (l : ObsKey degree) :
    observe degree (cgrad Set.univ fun x => ((correction c).total .inner).deep .full (t, x)) 0 l =
      readProbe l ((emission c).wall.flat (ebase c) .inner) t := by
  have b := BridgeOK.solves c hc
  obtain ⟨h, k⟩ := Law.bulk (RegisterOK.fit hc) .full .inner
  rw [RegisterOK.wall, RegisterOK.base] at h k
  have matchFull := (b.emit.wall.flat b.emitBase b.last.conforms.valid.wall
    (b.along _).conforms.valid.wall isOpen_univ .inner).symm
  have ht' := Segment.last_sub_full ht
  rw [correction, k]
  exact PhysicalExtension.bulk_observe ht' (fun i z => by rw [h])
    (b.last.gauge.flat .inner).macro.z ht
      (fun _ _ => matchFull _ _ ⟨ht', trivial⟩ ⟨ht, trivial⟩ trivial) l

end

public theorem reports :
    WStep
      (RegisterOK BridgeOK Gauge.Law PhysicalExtension.Laws
        ExteriorPotential.SliceAPI HarpOK ShortWorld)
      (: ShortJet) := by
  filter_upwards
  intros
  constructor
  intro r hr l t ht hl
  have hc := Request.OK.call hr
  obtain ⟨_, k⟩ := ShortWorld.witness hr
  have read := (BridgeOK.solves _ hc).reads l t ht hl
  rw [Call.target, ← add_sub_assoc, Pi.sub_apply, TrigonometricField.sub_apply,
    show (Harp.call r).common = Harp.tone r from rfl, k.tell l t ht, telling,
    Short.selfChange, observed hc ht, map_sub, map_add, map_sub] at read
  rw [k.jump]
  exact rearrange read

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
