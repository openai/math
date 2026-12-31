module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideFlashback
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideTour
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Reading profiles after saturation

Applying `Playback` and the premium decode to `Tour`.
This is the provider file for the exterior rig
(`Process` and its contracts).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Metric Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK

/-! ## Provider: finishing the tour -/

open Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Ray.Layout
open Decoder (organ)
open Board Branching.Stab.Pole SmoothBranching.Stab.Pole
open scoped SmoothBranching.Cx
attribute [local instance 2000] Cx.instNormedSpaceReal

lemma Process.dprofile_eq [Base] [Ray.Layout] [Plan] [Keys] [Album.Base] [Mount] [Process]
    {e : Cal.Env} (r : Request e) [UIdx] :
    Process.dprofile r = fun _ =>
      (board e).variationEnv pulse.K⁻¹ (Process.path e r.point) (Process.response r)
        (actuator r) := rfl

attribute [local instance] makeKit

lemma Board.PressPair.pay {θ : Turf} {B : Board θ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z} {U : Set X} {f df m dm} {p q : Hy (X → Duo TenField)}
    (h : B.PressPair z U f df m dm p) (e : Ev (q = p)) :
    B.PressPair z U f df m dm q where
  setting := h.setting
  pale i := by
    obtain ⟨a,ha,hb,k⟩ := h.pale i
    exact ⟨a,ha,hb,k.front_congr (e.mono fun e => by rw [e])⟩

variable [Base] [Ray.Layout] [Plan] [Keys] [Album.Base] [Mount] [Suit] [Decoder]
variable [Tracks] [Lamp] [Bouquet] [Sprig] [RawE]
variable {e : Cal.Env}

namespace Tour

def reels (e : Cal.Env) : Hy (Cue e → (board e).Ink) :=
  RawE.path e

def dreels (r : Request e) : Hy (Duo (board e).Ink) :=
  RawE.response r

/-- Extra drive paid by the expansion, back in original request units. -/
def tipJar (r : Request e) : Hy (Cx (V e.n)) :=
  (pulse.a ^ 4)⁻¹ • principal r (dreels r false).3

end Tour

open Tour

/-- Profile data. This is just the usual decoding process, applied to the
output of the matching recursion. -/
@[instance_reducible] def makeProcess : Process where
  root e := (organ e).run 0
  path e := fun p => (board e).scroll (organ e) (Suit.beam e).φ (reels e p)
  response {e} r :=
    (board e).dscroll (organ e) (Suit.beam e).φ r.twist (reels e r.point) (dreels r)
  bforce r := r.force + emit r (tipJar r)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeProcess

attribute [local instance] makeProcess

set_option backward.isDefEq.respectTransparency.types false in
lemma no_tip {r : Request e} (k : ¬ r.border) [UIdx] : tipJar r = 0 := by
  simp only [tipJar,Tour.principal,cut,ite_eq_right k,LinearMap.comp_apply,
    LinearMap.zero_apply,smul_zero]

lemma final_paid (r : Request e) [UIdx] :
    finalForce r = r.force + emit r (tipJar r) := by
  rw [finalForce]
  split
  · rfl
  · rw [no_tip ‹_›, map_zero,add_zero]

lemma ask_paid (r : Request e) :
    Ev (rhs r = (rates r).ask (pulse.a ^ 4) (dreels r false).3) := by
  filter_upwards [pulse.a_pos] with _ ha
  change vox (pulse.a ^ 4 • finalForce r) = _
  have eq : emit r (pulse.a ^ 4 • tipJar r) = pulse.a ^ 4 • emit r (tipJar r) :=
    map_smul ((emit r).restrictScalars ℝ) _ _
  rw [final_paid, smul_add, ← eq, tipJar,
    smul_inv_smul₀ (pow_ne_zero _ ha.ne')]
  rfl

variable [Cusp.Engine]

namespace Tour

abbrev RecordMain (e : Cal.Env) :=
  (board e).Session (organ e) (Suit.beam e).φ (rates (e := e) (.nl 0))
    (desk e).kick (⇑(baton e)) (fun p _ => reels e p)

abbrev RecordDub (r : Request e) :=
  (board e).Dub (organ e) (Suit.beam e).φ (styleOf r) (rates r) (Cue e)
    (ribbon r) (reels e r.point) (dreels r)

end Tour

/-- Finished recordings, along with info on columns and the root. -/
structure Retake (e : Cal.Env) : Prop where
  main : RecordMain e
  dub {r : Request e} : Asked r → RecordDub r
  root : (board e).Root (Album.Base.zero e).band.page ((organ e).run 0)
  origin : Ev (reels e 0 = 0)
  fugue : (board e).Fugue (organ e) (melody e) (baton e)
  plays {p : Hy (Cue e)} {z : Hy ℂ} {j : OKey e} : Asked (.nil p z j) →
    Plays (.nil p z j) (wand (.nil p z j))

namespace Tour

variable [Requested] [Lamp.API] [Gear.Climate] [Office]
variable (he : Requested.valid e)
include he

omit [Sprig] [RawE] [Bouquet] in
lemma booth [SilverAPI] {r : Request e} (hr : r.Accepted) :
    (board e).Booth (organ e) (Suit.beam e).φ (styleOf r) (rates r) := by
  have t := Office.ticket he
  have g := affordable_wave (B := board e) t.ready.valid t.lector.basic.reg.bright
  exact ⟨t.seats, (t.sound hr he).amp, (t.pays hr he).1,
    _, t.seats.toAxle, SilverAPI.silver he, t.wears, phase_floor, g.1⟩

variable [BeamSolverAPI]

omit [RawE] [Lamp.API] in
lemma strike_track :
    ((board e).fastSource .straight).FamilyOk pulse.slim 1 (disk e)
      (fun p _ => ((desk e).kick p false).2) := by
  let f : Hy (Cue e →ₗ[ℝ] Duo (board e).Ink) :=
    ⟨⟨(desk e).kick, kick_linear.map_add⟩, kick_linear.map_smul⟩
  have g := ((board e).space_ok .straight).valid
  refine (space_family.mp (g.play_basis (β := pulse.slim) (t := 1)
    (Module.finBasis ℝ (Cue e)) (f := f) ?_ 6)).2.1
  intro i
  exact ((BeamSolverAPI.beams he (.const _)).burst.strike_coeff
    (Office.ticket he).straight).ok

variable [LawAPI] [RegularityAPI] [StateAPI] [RawE.API] [SilverAPI]

lemma record_main : RecordMain e := by
  have f := (Office.ticket he).fugue
  have a := booth he (Request.Good.of_nl (p := 0) (.const _))
  have c := RawE.API.captured he
  exact {
    toBooth := a
    kick := strike_track he
    off := .of_forall (fun _ => rfl)
    col := f.ok 6
    col_zero := .of_forall (map_zero _)
    rate := c.rate }

lemma record_dub {r : Request e} (hr : Asked r) : RecordDub r where
  toBooth := booth he hr.good
  tangent := Bool.eq_true_of_not_eq_false (mt (tangent r).mp hr.linear)
  quiet := quiet hr.linear
  bed := (record_main he).bed.focus (hr.disk.mono fun a => mem_ball_zero_iff.mpr a)
  rate := RawE.API.rates he hr.good hr.linear

lemma retake : Retake e where
  main := record_main he
  dub := record_dub he
  root := (Office.ticket he).tune.root
  origin := (RawE.API.captured he).origin
  fugue := (Office.ticket he).fugue
  plays h := (Office.ticket he).plays_nil h.good

end Tour

namespace Retake

open Process
variable (t : Retake e)
include t

lemma audio : Audio e where
  medium := t.main.play.dispatch.hums.medium
  tracks := t.main.play.dispatch.hums.tracks
  pair_medium h := (t.dub h).play.dispatch.pair.medium

section
open scoped SmoothBranching.Ultra.Grow
variable [Requested] [Lamp.API] [Gear.Climate] [Office] (he : Requested.valid e)
include he

open Engine Classical in
lemma pay {r : Request e} (h : Asked r) :
    (‖tipJar r‖ ≲[pulse.sub] 1) ∧ (Wants r → ‖tipJar r‖ ≲[pulse.sub] pulse.a) := by
  by_cases hp : r.kind = .pin
  · have a := (t.dub h).premium (decide_eq_true hp) (.of_forall rfl)
    have b := (Office.ticket he).principal_bound h.good he a
    have b : ‖Tour.principal r (dreels r false).3‖ ≲[pulse.sub]
        pulse.a ^ (ribbon r).precision := b
    simp only [tipJar,norm_smul]
    by_cases hw : Wants r
    · have s : (ribbon r).precision = 5 :=
        ite_eq_left (show (ribbon r).flash = true from decide_eq_true hw)
      rw [s] at b
      constructor
      · ugrow [pulse.a_pos,pulse.a_sub,b]
      · intro _; ugrow [pulse.a_pos,b]
    · have s : (ribbon r).precision = 4 :=
        ite_eq_right (show ¬ (ribbon r).flash from mt of_decide_eq_true hw)
      rw [s] at b
      exact ⟨by ugrow [pulse.a_pos,b], False.elim ∘ hw⟩
  · have z [UIdx] : tipJar r = 0 := no_tip (Bool.eq_false_iff.mp (h.good.border hp))
    simp only [z,norm_zero]
    exact ⟨.zero, fun _ => .zero⟩

lemma compliant [Sample.API] : Compliant e (Suit.beam e).φ where
  target h := by
    simp only [final_paid]
    exact h.good.ok.append (Request.TargetOK.send he h.good.twist_bound (t.pay he h).1)
  diamond {r} _ i := by
    filter_upwards [(Lamp.API.good he).clear] with _ k z y hy
    rw [final_paid]
    change _ + (emit r (tipJar r) z).uncurry y = _
    exact add_eq_left.mpr (k r.twist (tipJar r) z i hy)
  origin := t.root
  start := by
    filter_upwards [t.origin] with _ h
    change (board e).Start _ _ ((board e).scroll (organ e) (Suit.beam e).φ (reels e 0))
    rw [h]
    exact t.root.start
  roll := t.main.play.roll
  pages := t.main.play.pages
  ahead := ⟨fun p => (organ e).drun 1 0 (baton e p) false, t.main.ahead,
    t.fugue.voiced.mono fun h p _ => h p false⟩
  pair_roll h := (t.dub h).play.roll_pair
  pinned h b :=
    ((t.dub h).play.dispatch.pair.pinned ((pin _).mpr b)).mono
      fun g => g 0 (mem_ball_self (by norm_num))
  pair_ahead {p z j} h := by
    have v := (t.plays h).backing
    refine ⟨(organ e).drun z 0 (wand (.nil p z j)), (t.dub h).ahead ?_ v.ok, ?_⟩
    · exact .of_forall (fun _ => rfl)
    · exact v.voiced.mono fun g => by rintro (_ | _); exact g false; exact g true

lemma premium {r : Request e} (h : Asked r) (hp : r.kind = .pin)
    (hs : Wants r → Solo r (solo r)) :
    Premium r (tipJar r) where
  paid := rfl
  cost := (t.pay he h).1
  cheap := (t.pay he h).2
  flash hw := by
    classical
    have v := (hs hw).backing
    have hl : Ev (∀ i, ((ribbon r).label i).1 = solo r i) := by
      refine .of_forall (fun i => ?_)
      change (styleOf r).feed (solo r) i = _
      simp only [Mode.feed, Mode.channel, (t.dub h).tangent, ite_true]
    refine ⟨(organ e).drun r.twist 0 (solo r), (t.dub h).afterimage
      (decide_eq_true hp) (decide_eq_true hw) hl v.ok, ?_⟩
    intro i
    filter_upwards [v.voiced] with _ k
    cases i
    · exact k false
    · exact k true

end

lemma actor : Actor e := by
  refine ⟨(fun p => (board e).limitsOf (reels e p).2), (fun p => (reels e p).2.2.2),
    t.main.play.radio, (fun _ hp => t.main.play.dispatch.flashes.hears hp), ?_, ?_⟩
  · filter_upwards [t.origin] with _ h i l _ s
    rw [h]
    rfl
  · intro r hr
    have a := t.dub hr
    have b := a.play.dispatch.both
    refine ⟨(fun i => (dreels r i).2.1.2), b.frequency,
      b.hears (p := 0) (.of_forall (mem_ball_self (by norm_num))) a.tangent, fun k => ?_⟩
    filter_upwards [b.pinned ((pin r).mpr k)] with _ h j i l _
    exact congrFun (congrFun (h 0 (mem_ball_self (by norm_num)) j) i) l

lemma ready [Sample.API] [CarouselAPI] [Reduced.ReducedAPI] [Capsule.ForwardAPI] :
    Ready e where
  press := t.main.play.press
  pair_press h := by
    simp only [dprofile_eq]
    exact ((t.dub h).play.press_pair (t.dub h).tangent).pay
      ((ask_paid _).mono fun e => funext fun _ => e)

end Retake

variable [Requested] [Lamp.API] [Gear.Climate] [Office] [BeamSolverAPI]
variable [LawAPI] [RegularityAPI] [StateAPI] [RawE.API] [SilverAPI]

theorem makeActorAPI : Process.ActorAPI where
  actor he := (retake he).actor

variable [Sample.API]

theorem makeProcessAPI : Process.API where
  compliant he := (retake he).compliant he
  audio he := (retake he).audio

theorem makeReadyAPI [CarouselAPI] [Reduced.ReducedAPI] [Capsule.ForwardAPI] :
    Process.ReadyAPI where
  ready he := (retake he).ready

theorem makeMesh : Process.Mesh where
  match_path he _ hp i := (retake he).main.play.edge_root hp i
  match_response he _ h i j := ((retake he).dub h).play.edge_pair (p := 0)
    (.of_forall (mem_ball_self (by norm_num))) i j

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeActorAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeProcessAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeReadyAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeMesh

theorem makePremiumAPI [MoldAPI] [MoldStencilAPI] [CorrectAPI] [Ground.RegAPI] :
    Process.PremiumAPI where
  premium he _ h hp := ⟨_, (retake he).premium he h hp (plays_song he h.good hp)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makePremiumAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
