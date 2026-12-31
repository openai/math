module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.StageDoor
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideTreasury
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Setting up the exterior cell

Provide an Engine desk on the exterior raw data. Here we arrange a
`Board.Handbill` as needed for each accepted request. This completes
Kit, needed by the matching assembly.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology Branching.Ultra SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances

open Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix
set_option genInjectivity false
set_option genSizeOf false

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Ray.Layout
open Decoder (organ)
open Board

variable [Base] [Ray.Layout] [Plan] [Keys] [Album.Base] [Mount] [Suit] [Decoder]
variable {e : Cal.Env}

namespace Tour

/-! ### Low columns -/

def melody (e : Cal.Env) : Cue e →ₗ[ℝ] Laser.Band e.θ :=
  Album.band.comp (Album.Base.beam e)

abbrev Lift (e : Cal.Env) := Hy (Cue e →ₗ[ℝ] Duo (Slow e.θ))

def baton (e : Cal.Env) : Lift e :=
  Classical.epsilon (α := Lift e) ((board e).Fugue (organ e) (melody e))

abbrev Stick (e : Cal.Env) := Hy (Duo (Slow e.θ))

def colVox (r : Request e) : Hy (Duo (Vox e.θ)) := fun i =>
  altoVox (r.column i).band

def Plays (r : Request e) (s : Stick e) :=
  (board e).Motet (organ e) (styleOf r) .base (colVox r) s 0

def wand (r : Request e) : Stick e :=
  if r.kind = .nonlinear then baton e r.point
  else if r.kind = .nil then Classical.epsilon (α := Stick e) (Plays r)
  else 0

omit [Suit] in
lemma idle {r : Request e} (h : r.kind = .control ∨ r.kind = .pin) : Ev (wand r = 0) :=
  .of_forall <| by rcases h with h|h <;> simp [wand,h]

end Tour

open Tour

namespace Ticket

variable [Cusp.Engine] [Gear.Climate] [Tracks] [LawAPI] [RegularityAPI] [StateAPI]
variable (t : Ticket e)
include t

lemma fugue : (board e).Fugue (organ e) (melody e) (baton e) := by
  refine Classical.epsilon_spec (p := (board e).Fugue (organ e) (melody e)) ?_
  exact compose_fugue fun p hp => t.lector.dup t.straight.allowed (t.album.real p hp)

variable {r : Request e}

omit [StateAPI] in
lemma plays_nil {p : Hy (Cue e)} {z : Hy ℂ} {j : OKey e}
    (h : (Request.nil p z j).Accepted) :
    Plays (Request.nil p z j) (wand (Request.nil p z j)) := by
  have m := (t.admits h).allowed
  refine Classical.epsilon_spec (p := Plays (Request.nil p z j)) ?_
  have w : (board e).Stanza z (Cx.map Album.band (Album.Base.echo e z j)) :=
    stanza_of_choir (t.album.nil z (m.unit rfl) j)
  have u := t.lector.stanza rfl m w
  exact u

lemma plays (h : r.Accepted) (k : r.kind.start ≤ 2) : Plays r (wand r) := by
  have cases' : r.kind = .nonlinear ∨ r.kind = .nil := by
    revert k
    cases r.kind <;> decide
  rcases cases' with n|n
  · rw [h.nonlinear n]
    exact t.fugue.motet h.limited
  · obtain ⟨j,g⟩ := h.nil n
    rw [g]
    exact t.plays_nil (g ▸ h)

end Ticket

open Engine

open Branching.Stab.Pole SmoothBranching.Stab.Pole
variable [Lamp] [Sprig] [Bouquet] [Tracks]

namespace Tour

/-! ### Desk and Kit -/

def machine (r : Request e) : Rig (board e).Ink :=
  (board e).rig (organ e) (Suit.beam e).φ (styleOf r) (rates r)

def Solo (r : Request e) (d : Stick e) :=
  (board e).Motet (organ e) (styleOf r) pulse.sub (duet r.song) d (forSong r.song)

def solo (r : Request e) : Stick e := Classical.epsilon (α := Stick e) (Solo r)

open Classical in
def ribbon (r : Request e) : Badge (board e).Ink where
  kick := if r.kind = .nonlinear then (board e).strike (Sprig.data e r.point) else 0
  bgKick := (board e).strike (Sprig.data e r.point)
  col := (board e).alto (styleOf r) (wand r) 0 0
  award := decide (r.kind = .pin)
  flash := decide (Wants r)
  label := (board e).alto (styleOf r) (solo r) 0 0

def desk (e : Cal.Env) : Engine.Desk (GlobalK.key e) (Cue e) (board e).Ink (Request e) where
  view := (board e).port
  base := machine (.nl 0)
  kick := fun p => (board e).strike (Sprig.data e p)
  col := fun p => (board e).alto .straight (baton e p) 0 0
  rig := machine
  badge := ribbon

end Tour

@[instance_reducible] def makeKit : Kit where
  R e := (board e).Ink
  cell e := (Tour.desk e).cell

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeKit

lemma Tour.kick_linear [UIdx] : IsLinearMap ℝ (Tour.desk e).kick := by
  change IsLinearMap ℝ (fun p => (board e).strike (Sprig.data e p))
  constructor
  · intro x y
    rw [map_add]
    funext i
    exact Ink.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl) (add_zero _).symm
  · intro a x
    rw [map_smul]
    funext i
    exact Ink.ext (smul_zero a).symm (Prod.ext (smul_zero a).symm rfl) (smul_zero a).symm

lemma Tour.col_linear [UIdx] : IsLinearMap ℝ (Tour.desk e).col := by
  change IsLinearMap ℝ (fun p => (board e).alto .straight (baton e p) 0 0)
  constructor
  · intro x y
    rw [map_add]
    funext i
    exact Ink.ext rfl (add_zero _).symm (add_zero _).symm
  · intro a x
    rw [map_smul]
    funext i
    exact Ink.ext rfl (smul_zero a).symm (smul_zero a).symm

omit [Suit] [Lamp] in
lemma Tour.quiet {r : Request e} (k : r.kind ≠ .nonlinear) : Ev ((ribbon r).kick = 0) :=
  .of_forall (ite_eq_right k)

variable [Requested] [Lamp.API]
variable [Cusp.Engine] [Gear.Climate]
variable [Office] [BeamSolverAPI] [Sample.API] [MoldAPI] [MoldStencilAPI] [CorrectAPI]
variable [Ground.RegAPI] [LawAPI] [StateAPI] [RegularityAPI]

namespace Tour

variable (he : Requested.valid e) {r : Request e}
include he

lemma handbill (h : r.Accepted) :
    (board e).Handbill (organ e) (Suit.beam e).φ (styleOf r) (rates r) r.cast (Base.show0 e)
      (Bouquet.seed e) (Sprig.data e r.point) (ribbon r) := by
  have t := Office.ticket he
  have m := (t.admits h).allowed
  exact {
    toSoundtrack := t.sound h he
    cost := (t.pays h he).1
    pin := pin r
    beams := BeamSolverAPI.beams he h.limited
    writes := t.atelier.writes m t.tune
    mass := t.lector.mass t.ready t.album.ctrl m
    straight := t.straight
    award := of_decide_eq_true
    kick := fun g => ite_eq_left g
    quiet := quiet
    bed := .of_forall rfl
    low := fun k => ⟨_,_,Motet.mono (t.plays h k) (Budget.base_le _),
      .of_forall (fun _ => rfl),.of_forall rfl⟩
    rest := fun k => (idle k).mono fun h => by
      change (board e).alto (styleOf r) (wand r) 0 0 = 0
      rw [h]
      rfl
  }

lemma plays_song (h : r.Accepted) (hp : r.kind = .pin) (hw : Wants r) :
    Solo r (solo r) := by
  obtain ⟨-, -, _, _, hb⟩ := hw
  exact Classical.epsilon_spec (p := Solo r)
    ((handbill he h).mass.pinned ((pin _).mpr hp) hb)

variable [Reduced.ReducedAPI] [Capsule.ForwardAPI]

theorem prepared :
    (desk e).Prepared (Bouquet.seed e) Request.nl Request.nlRole where
  kickLinear := .of_forall kick_linear
  colLinear := .of_forall col_linear
  kind _ _ := rfl
  rig _ _ := rfl
  kick _ _ := .of_forall rfl
  col _ _ := .of_forall rfl
  runs p χ hp := by
    exact (handbill he (Request.Good.of_nl hp)).runs fun h => by cases h

variable [Plan.API] [TableAPI] [Wick] [BouquetAPI] [DeskAPI]

omit [Reduced.ReducedAPI] [Capsule.ForwardAPI] in
lemma book (h : r.Accepted) (hp : r.kind = .pin) :
    (board e).Playbook (organ e) (styleOf r) (rates r) r.cast (Base.show0 e)
      GlobalK.width GlobalK.width (Bouquet.dev e) (ribbon r) where
  narrow := GlobalK.narrow.tiny
  short := GlobalK.narrow.tiny
  play F y hf hy := by
    have t := Office.ticket he
    obtain ⟨s,p,Z,u,hb,h0,hu⟩ := DeskAPI.playback he (Bouquet.settings he)
      ((le_max_right ..).trans t.album.large.le) (h.pin hp) F hf y hy
    obtain ⟨c,hc,hcu⟩ := t.recover h he hu h0
    have a := Request.TargetOK.send he h.twist_bound hu
    refine ⟨c,F + emit r u,s,p,Z,hc,?_, hf.append (twined_iff.mpr a.force), hb⟩
    filter_upwards [hcu] with _ h
    rw [← h]
    funext i; cases i <;> rfl
  clear _ hw j i := by
    classical
    have w : Wants r := of_decide_eq_true hw
    exact ⟨rfl, (w.2.1 j).mono fun k => k (probe i)⟩
  chosen _ hw := by
    classical
    have w : Wants r := of_decide_eq_true hw
    obtain ⟨p,Z,hb⟩ := w.2.2
    refine ⟨r.force,r.song,solo r,p,Z,twined_iff.mpr h.ok.force,hb,?_,plays_song he h hp w⟩
    filter_upwards [w.1] with _ ha
    refine ⟨?_,?_,rfl⟩
    · change vox r.act = _
      rw [ha]
      rfl
    · funext i; cases i <;> rfl

theorem task (h : r.Accepted) (l : r.kind ≠ .nonlinear) :
    (desk e).Task (Bouquet.seed e) r.point r r.cast (Bouquet.exchange r) where
  limited := h.limited
  kind := l
  bg := rfl
  kick := .of_forall rfl
  runs := (handbill he h).runs fun hp => ⟨_,_,_,book he h hp,rfl⟩

end Tour

theorem makeKitAPI [Reduced.ReducedAPI] [Capsule.ForwardAPI] [Engine.API]
    [Plan.API] [TableAPI] [Wick] [BouquetAPI] [DeskAPI] :
    letI := makeKit
    Kit.API :=
  letI := makeKit
  ⟨fun he => Engine.API.builds (Tour.prepared he),
    fun he _ h l => Engine.API.responds (Tour.prepared he) (Tour.task he h l)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeKitAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
