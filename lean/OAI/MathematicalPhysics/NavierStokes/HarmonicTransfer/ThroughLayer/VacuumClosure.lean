module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Central
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schwarz.Feedback
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChangeInIncidentPotentials
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.AirAlgebra
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ThroughLayer.Zone
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.AnalyticDisc.Solve

/-!
# Closing through vacuum

The central through-field and end-jump feedback of Paper II A16.
From through-field trial (over both short solver intervals) solve
on the cylinder. Control jumps on the valley *before* coupling
global vacuum back to it. Splice a jump there with end-jump trial.
Reconstruct globally: get through-field update via Cauchy data.
With that global air also solve on the ends: end-jump update.
Close these together by strict box gain and analytic dependence.

On a request (still no kick). `Harp`: chosen through field.
The ticket records more of this fixed point so we can verify with
it later (e.g., overlap of cylinder and end solutions).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.NormEstimates
open scoped OAI.Analysis.AsymptoticField.StandardScale

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.ThroughLayer

open Analysis.AsymptoticField Gauge Schwarz FiberEquations
open scoped FastPack FastEnds

/-! ## Cylinder estimates and valley preparation -/

abbrev Call.carry [Scale] [Capacity] [Tune] [Seed] (c : Call) := c.seed.oldAir

section
wvariable Central SkylineLaw Tune Seed EmissionCurve Maker Register Inflator

private structure Call.Ready (c : Call) : Prop where
  seed : c.seed.Good c.cord
  carry : AtmosphereOK c.carry
  small (s i) : ‖c.carry s i‖ ≤ cost (-1.86)
  across (s : Segment) : s.Across c.cord c.seed (center s c) (centralAir c s)
  inlet {e : EchoEnd} : e.Valid → Inlet (correction c) e

end

/-!
Core jumps on the valley are the correction jumps up to the small
frozen-air jumps — through-field is common to both sides.
-/

namespace Segment

variable [Scale] (s : Segment)

theorem jp (a b : s.Atmosphere) (f : s.Sky) :
    s.jumpP (a + (fun _ => f) + b) = s.jumpP a + s.jumpP b := by
  rw [s.jumpP_add, s.jumpP_add, s.jumpP_through, add_zero]

theorem jf [EmissionCurve] (a b : s.Atmosphere) (f : s.Sky) :
    s.jumpF (a + (fun _ => f) + b) = s.jumpF a + s.jumpF b := by
  rw [s.jumpF_add, s.jumpF_add, s.jumpF_through, add_zero]

end Segment

private theorem jump_valley [Scale] {a b : 𝓒}
    (h : ‖a + b‖ ≤ cost (-1.82)) (k : ‖a‖ ≤ cost (-1.86)) :
    ‖b‖ ≤ cost (-1.78) := by
  rw [← add_sub_cancel_left a b]
  exact um_sub (h.trans (by tfast)) (k.trans (by tfast))

section
variable [Scale] [Capacity] [Tune] [Seed] [ExRad] [Maker] [Register] [Inflator]

theorem centralAir_eq (s : Segment) (c : Call) :
    centralAir c s = c.carry s + (fun _ => c.common.air s) + (correction c).both s := rfl

variable [EmissionCurve] [PagesTheory] [Params] [EmissionCurve.Props]

private theorem valley {c : Call}
    (h : ∀ s i, ‖c.carry s i‖ ≤ cost (-1.86))
    (k : ∀ s : Segment, s.ValleyBounds (centralAir c s)) :
    ValleySmall (correction c) := by
  intro s x hx
  obtain ⟨oldP, oldF⟩ := Segment.core_jumps (h s) (x := x) ⟨hx.1, hx.2.1⟩
  have p := (k s).jumpP x hx
  have f := (k s).jumpF x hx
  rw [centralAir_eq, s.jp] at p
  rw [centralAir_eq, s.jf] at f
  exact ⟨jump_valley p oldP, jump_valley f oldF⟩
end

section
wvariable Central EmissionCurve Tune Seed Maker Register Inflator SkylineLaw InflateAPI

private theorem across {c : Call} (h : c.OK) (hc : AtmosphereOK c.carry)
    (hs : ∀ s i, ‖c.carry s i‖ ≤ cost (-1.86)) (hd : (correction c).Ready)
    {s : Segment} (hr : CoreRun c s) :
    s.Across c.cord c.seed (center s c) (centralAir c s) := by
  have through := common_winds h.common
  have self := self_winds hd
  have hv : s.zone Valley ⊆ s.zone Core := fun _ hx => ⟨hx.1, hx.2.1⟩
  refine {
    real := hr.mark.real
    realAir := fun i => (((hc.chord i).add through.chord).add (self i).chord).airwise s
    low := hr.mark.low
    dry := hr.dry
    laws := hr.plays.mono hv
    touch := fun i => (hr.touch i).mono hv
    vacuum := fun i =>
      (((hc.vac s i).mono (fun _ h => h.1)).add (through.vac s)).add ((self i).vac s)
    seedStory := hr.seam.mono (Set.inter_subset_inter_left _ hv)
    seedAir := fun i =>
      ((Column.AirEq.refl.add_blank (through.blank s)).add_blank ((self i).blank s)).mono
        Set.inter_subset_right
    rate := hr.rate
    positive := fun _ hx _ _ _ hy _ hq => hr.positive _ _ ⟨⟨hx.1, hy⟩, hq⟩
    small := ?_ }
  intro i
  suffices e : ‖centralAir c s i‖ ≤ cost 10 from
    (air_norm_le.mp e).mono fun _ hf _ _ _ _ => (TrigonometricField.norm_apply_le ..).trans hf
  refine um_add (um_add ((hs s i).trans (by tfast)) ?_) ?_
  · exact max_le ((through.pot s).trans (by tfast)) ((through.vel s).trans (by tfast))
  · exact max_le (((self i).pot s).trans (by tfast)) (((self i).vel s).trans (by tfast))
end

section
wvariable Seed.Law TuneOK Hold.Law RegisterOK Law CentralOK InflateAPI EmissionCurve.Props EndPlay.Law

variable [PagesTheory]

private theorem ready {c : Call} (h : c.OK) : c.Ready := by
  have g : c.seed.Good c.cord := Seed.good _ h.note
  have ha : AtmosphereOK c.carry :=
    ⟨Hold.Law.clear g, Hold.Law.chord g,
      fun s i => ((Hold.Law.far g s).wind i).mono (by tfast)⟩
  have hs : ∀ s i, ‖c.carry s i‖ ≤ cost (-1.86) :=
    fun s => (Hold.Law.far g s).norm
  have hd := Law.ready (RegisterOK.fit h)
  have ax s := across h ha hs hd (CentralOK.run h s)
  exact ⟨g, ha, hs, ax, fun he =>
    ⟨hd, valley hs (fun s => EndPlay.Law.valley g (ax s)), he⟩⟩
end

/-! ## Trial and ticket -/

section
variable [Scale] [Capacity]

abbrev Loop := Common × EchoEnd
abbrev Trial := Request × Loop

def loopSet [EmissionCurve] : Set Loop := {c | c.Valid} ×ˢ endBox
def trialSet [Params] [EmissionCurve] : Set Trial := requestSet ×ˢ loopSet

namespace FastEnds
fast_pair 𝓡 Loop
fast_pair 𝓡 Trial
end FastEnds

namespace Trial

section
variable (x : Trial)
abbrev call : Call := (x.1, x.2.1)
abbrev ends : EchoEnd := x.2.2
abbrev slow := x.call.request.slow
end

theorem rig_call [Params] [EmissionCurve] : RigOn call trialSet :=
  RigOn.id.fst.prodMk RigOn.id.snd.fst

variable [Params] [EmissionCurve]

theorem calls : Set.MapsTo call trialSet callSet :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem ports : Set.MapsTo slow trialSet {y | y.OK} := fun _ h => h.1.slow

variable [ExRad] [Inflator] [Register] [Maker]
variable [Tune] [Seed] [Layout] [Skyline] [ChargingGeometry.Selected] [SkylineLaw] [Echo] [EndPlay]
variable (x : Trial)
abbrev delta := correction x.call
abbrev change : Atmosphere := fun s _ => x.slow.changeAir s
abbrev globe := world x.delta x.ends
abbrev jump := patch x.delta x.ends

def through : Common :=
  echo x.slow.changeAir x.slow.report + feedback x.delta x.ends

def air : Atmosphere := x.call.carry + x.change + x.globe

def cue : EndCue := (x.call.cord, x.call.seed, x.air)

def step : Loop :=
  (x.through, EndPlay.echo x.cue)

end Trial

section
wvariable Central Echo Layout EmissionCurve Inflator Maker Register Tune Seed SkylineLaw

structure Ran (x : Trial) : Prop where
  inlet : Inlet x.delta x.ends
  across (s : Segment) : s.Across x.call.cord x.call.seed (center s x.call) (centralAir x.call s)
  world : WorldFit x.delta x.ends
  wind (s i) : ‖(x.air s i).v‖ ≤ scalePowerNorm 0.001
  valid : x.cue.Valid
  small : x.through.Fits (cost 6) (cost (-1.7))
  ring (s) : AtRing (scalePowerNorm 0.102)
    (x.slow.changeAir s + (x.globe s .inner - x.delta.self .inner s)) (x.through.pair s)
  tell (l) : ∀ t ∈ timeTile.dom,
    x.through.tell l t = x.slow.report l t + telling x.delta x.ends l t

end

class Ticket where
  ends : Request → EchoEnd

variable [Ticket] [Harp]

abbrev turn (r : Request) : Trial :=
  (r, Harp.tone r, Ticket.ends r)

wvariable Central Echo Layout EmissionCurve Inflator Maker Register Tune Seed SkylineLaw EndPlay

class TicketOK : Prop where
  ran : ∀ r ∈ requestSet, Ran (turn r)
  fixed : ∀ r ∈ requestSet, (turn r).step = (turn r).2
  rig_cue : RigOn (fun r => (turn r).cue) requestSet
  rig_jump (s) : RigOn (fun r => (turn r).jump s) requestSet

end

/-!
## End and center updates

On valid inputs we show both output bounds. On the end side
we certify the inputs to `EndPlay`, in particular the global air.
-/

section
variable [Scale] [Capacity]

theorem Common.pair_add (c d : Common) (s) :
    (c + d).pair s = c.pair s + d.pair s :=
  Prod.ext rfl (map_add Packet.red _ _)

namespace Trial
section
variable [Params] [EmissionCurve] {x : Trial}

private theorem change_ok (h : Incident.ChangeAirGood x.slow) :
    AtmosphereOK x.change where
  vac s _ := (h.good s).vacuum
  chord _ := h.clear.chord
  small s _ := (h.wind s).mono (by tfast)

wvariable Central Tune Seed Register Maker Inflator SkylineLaw

private theorem valid (r : x.call.Ready) (h : Incident.ChangeAirGood x.slow)
    (g : WorldFit x.delta x.ends) :
    x.cue.Valid ∧ ∀ s i, ‖(x.air s i).v‖ ≤ scalePowerNorm 0.001 := by
  have small s i : ‖x.call.carry s i + x.change s i‖ ≤ scalePowerNorm 0.001 :=
    um_add ((r.small s i).trans (by tfast)) ((h.norm s).trans (by tfast))
  exact ⟨{
    seed := r.seed
    air := (r.carry.add (change_ok h)).add g.toAtmosphereOK
    norm s i := um_add ((small s i).trans (by tfast))
      (max_le ((g.pot s i).trans (by tfast)) ((g.vel s i).trans (by tfast)))
    init s i := (Column.AirEq.refl.add_blank (h.clear.blank s)).add_blank (g.blank i s)
  }, fun s i => um_add
    ((le_max_right ..).trans (small s i)) ((g.vel s i).trans (by tfast))⟩
end

section
wvariable FeedbackAPI Incident.ChangeAirLaw EchoAPI Central SkylineLaw Tune Seed EmissionCurve
  Maker Register Inflator

private theorem run (x : Trial) (hx : x ∈ trialSet) (r : x.call.Ready) : Ran x := by
  have inlet := r.inlet hx.2.2
  have g := world_fit inlet
  have f := feedback_fit inlet
  have h := Incident.ChangeAirLaw.good (ports hx)
  obtain ⟨v, w⟩ := valid r h g
  refine {
    inlet := inlet
    across := r.across
    world := g
    wind := w
    valid := v
    small := ?_
    ring := ?_
    tell := ?_ }
  · exact (Common.test_fits (Real.exp_pos _).le (Real.exp_pos _).le).disk.add
      (echo_fit h.clear h.slow (h.cost.trans (by tfast))) f.fit
  · intro s
    rw [through, Common.pair_add]
    exact (echo_ring h.clear _ s).add (f.ring s)
  · intro l t ht
    change (echo x.slow.changeAir x.slow.report).tell l t +
        (feedback x.delta x.ends).tell l t = _
    rw [echo_tell, f.tell l t ht]
end

/-! ## Analytic dependence -/

section
wvariable RegisterOK Gauge.Law EmissionCurve

private theorem rig_delta : RigOn delta trialSet :=
  (Law.rig.comp RegisterOK.rig fun _ => RegisterOK.fit).comp rig_call calls

wvariable FeedbackAPI

private theorem rig_jump (s) : RigOn (fun x : Trial => x.jump s) trialSet :=
  fun _ hd hm => patch_disc (rig_delta hd hm) hd.snd.snd s

private theorem rig_globe : RigOn globe trialSet :=
  fun _ hd hm => world_disc (rig_delta hd hm) hd.snd.snd

end

section
wvariable Incident.ChangeAirLaw

private theorem rig_shift : RigOn (fun x : Trial => x.slow.changeAir) trialSet :=
  Incident.ChangeAirLaw.disc.comp RigOn.id.fst.fst ports

private theorem rig_change : RigOn change trialSet :=
  .pi fun s => .pi fun _ => rig_shift.apply s

wvariable RegisterOK Gauge.Law FeedbackAPI

section
wvariable Seed.Law TuneOK Hold.Law SkylineLaw

private theorem rig_cue : RigOn cue trialSet := by
  have seed := Seed.rig.comp (TuneOK.rig.comp rig_call calls) (TuneOK.maps.comp calls)
  have carry := Hold.Law.rig.comp seed (Set.mapsTo_univ ..)
  have air := (carry.add rig_change).add rig_globe
  refine RigOn.prodMk ?_ (seed.prodMk air)
  exact ((show RigOn (fun x : Trial => x.1.stress) trialSet from
    RigOn.id.fst.snd.snd).smul (.const (cord 1))).congr fun x _ => (cord_scale _).symm

end

wvariable EchoAPI

private theorem rig_through (h : ∀ x ∈ trialSet, Inlet x.delta x.ends) :
    RigOn through trialSet := by
  have r := Incident.ChangeAirLaw.report.comp RigOn.id.fst.fst ports
  intro p hd hm
  exact (echo_disc (fun z h => (Incident.ChangeAirLaw.good (ports (hm z h))).clear)
      (rig_shift hd hm) (r hd hm)).add
    (feedback_disc (fun z hz => h _ (hm z hz)) (rig_delta hd hm) hd.snd.snd)
end

end Trial
end

/-! ## Closing the box -/

section
wvariable EndBoxLaw Capacity
open scoped Pointwise

/-- Gain to pay out of both improvements. -/
private abbrev gain := ns (-0.00001)

omit [Params] in
private theorem loopBox : IsBox loopSet :=
  (Common.box (Real.exp_pos _).le (Real.exp_pos _).le).prod EndBoxLaw.box

wvariable Central Tune Seed Maker Register Inflator Echo SkylineLaw EndPlay.Law

private theorem strict (x : Trial) (r : Ran x) :
    x.step ∈ gain • loopSet := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (cpowN_pos _).ne']
  exact ⟨r.small.scale _ (by tfast) (by tfast),
    EndBoxLaw.scale (EndPlay.Law.reply r.valid).fits _ (by tfast)⟩

private theorem solve (run : ∀ x ∈ trialSet, Ran x)
    (cue : RigOn Trial.cue trialSet)
    (jump : ∀ s, RigOn (fun x : Trial => x.jump s) trialSet)
    (thru : RigOn Trial.through trialSet) :
    ∃ _ : Harp, ∃ _ : HarpOK, ∃ _ : Ticket, TicketOK := by
  have rigStep : RigOn Trial.step trialSet :=
    thru.prodMk (EndPlay.Law.rig_echo.comp cue fun _ hx => (run _ hx).valid)
  have hg : ‖gain‖ < 1 := by tfast
  obtain ⟨f, hf, m, he⟩ := loopBox.solve (s := requestSet)
    (fun r v => Trial.step (r, v)) rigStep hg (fun r hr v hv => strict _ (run (r, v) ⟨hr, hv⟩))
  let harp : Harp := ⟨fun r => (f r).1⟩
  let ticket : Ticket := ⟨fun r => (f r).2⟩
  refine ⟨harp, ⟨fun _ hr => (m hr).1, hf.fst⟩, ticket, ?_⟩
  have t : Set.MapsTo (fun r => (r, f r)) requestSet trialSet := fun _ hr => ⟨hr, m hr⟩
  have rig := RigOn.id.prodMk hf
  exact ⟨fun _ hr => run _ (t hr), he,
    cue.comp rig t, fun s => (jump s).comp rig t⟩

end

theorem close [PagesTheory] :
    WStep
      (EndBoxLaw EndPlay.Law Seed.Law TuneOK Hold.Law RegisterOK Gauge.Law CentralOK
        EmissionCurve.Props InflateAPI FeedbackAPI Incident.ChangeAirLaw EchoAPI)
      (Harp HarpOK Ticket : TicketOK) := by
  filter_upwards
  intros
  have run x hx := Trial.run x hx (ready (Trial.calls hx))
  exact solve run Trial.rig_cue Trial.rig_jump
    (Trial.rig_through fun x hx => (run x hx).inlet)

end HarmonicTransfer.ThroughLayer

end

end OAI.MathematicalPhysics.NavierStokes
