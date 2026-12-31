module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.InsideQuill
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalKRawE
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabDeskLatch

/-!
# Setting up the exterior cell

Provide an Engine desk on the exterior raw data. Here we arrange a
`Board.Handbill` as needed for each accepted request. This completes
Kit, needed by the matching assembly.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Filter Topology Ultra
open scoped ContDiff
open scoped FastInstances

open GlobalK Next Wedge EAlg
open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix
set_option genInjectivity false
set_option genSizeOf false

namespace Board
open scoped Ultra.UPar

variable {θ : Turf} {B : Board θ}

/-! ### Collect geometry and tunings -/

lemma affordable_pitch (h : θ.Valid) (τ) :
    0 ≤ pitch θ τ ∧ pitch θ τ ≤ B.gain := by
  unfold gain baseDrop pitch Turf.prominence
  push_cast
  split <;> constructor <;> upar at h.tower

lemma phase_floor : -1 ≤ B.phaseShine := by
  unfold phaseShine
  have : 0 < θ.α := Frame.common_pos _
  linarith

lemma affordable_wave (t : θ.Valid) (h : Cusp.Bright θ B.S.r) :
    B.baseDrop ≤ B.waveShine ∧ B.waveShine ≤ B.gain := by
  have hw : 0 < B.S.r.mean ∧ B.S.r.mean < 0.011 := by
    unfold Frame.Rates.mean
    constructor
    · linarith only [h.valid.α_pos 0, h.valid.α_pos 1]
    · linarith only [h.valid.α_small 0, h.valid.α_small 1]
  have hn := abs_lt.mp h.near
  unfold Turf.Splan at hn
  have hw' : 0 < θ.α ∧ θ.α < 0.01 :=
    ⟨Frame.common_pos _, Frame.common_small h.valid.large⟩
  have hd := B.drop_large t
  unfold waveShine Frame.Rates.m gain phaseShine
  unfold baseDrop at *
  constructor
  · linarith only [hn.1,hw.2,hw'.1,hd]
  · linarith only [hn.2,hw.1,hw'.2,hd]

lemma seating [Cusp.Engine] {j : Beam} (w : Ray.Wears B.fleet j) (a : B.Axle)
    (u : B.τ.Basic) (west : ∀ x ∈ B.D, sp x ∈ Ha.ki)
    (l : Disjoint (closure B.fleet.collision) B.τ.setup.locus) : B.Seating j.φ where
  toAxle := a
  sample := ⟨u.studio.setup,u.shrink⟩
  pitch τ := (affordable_pitch u.valid τ).2
  wave := (affordable_wave u.valid u.reg.bright).2
  cube {x} hx := by
    have h : rad (sp x) ≤ 0.133 := west x hx
    exact mem_closedBall_zero_iff.mpr ((norm_le_rad _).trans (h.trans (by norm_num)))
  clear i := l.mono_left (fun _ hx => subset_closure (Ray.Fleet.mem_collision hx))
  phase x hx := by
    have h := (w.lane hx.2.1).2
    rwa [Ray.amp_small, one_mul] at h
    exact hx.2.2.le.trans (by norm_num)

end Board

open Port.Control Ray.Layout
open Decoder (organ)
open Board

section
variable [Base] [Ray.Layout] [Plan] [Keys] [Album.Base] [Mount] [Suit] [Decoder]
variable [Cusp.Engine] [Gear.Climate] [Tracks]

/-- Supplies uniform through a campaign. -/
structure Ticket (e : Cal.Env) : Prop where
  seats : (board e).Seating (Suit.beam e).φ
  wears : Ray.Wears (board e).fleet (Suit.beam e)
  lector : (board e).Lector (organ e) (Base.show0 e)
  atelier : (board e).Atelier
  tune : (board e).Tuned (organ e) (Album.Base.zero e).band.page
  ready : (board e).τ.Ready
  album : Album.Good e
  decodes : (board e).Decodes (Suit.beam e).φ

class Office [Requested] : Prop where
  ticket {e} : Requested.valid e → Ticket e

theorem makeOffice [Requested] [Decoder.API] [BeamDecoderAPI]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [StoryAPI] [RenderBaseAPI]
    [Plan.API] [Mount.API] [Optics.Threats] [World]
    [LatchAPI] [PaletteAPI] [Album.Media] [StateAPI] [StageAPI] [StationAPI] :
    Office := by
  refine ⟨?_⟩
  intro e he
  have t := Decoder.API.tuned he
  have m := Plan.good he
  have a := Mount.API.axle he
  have f := World.valid he
  have w := f.safe.jacket.toWears
  have y := RenderBaseAPI.rendered he
  have v := m.vocal y
  have b : (board e).τ.Basic := y.bare.deck.duet.play.toBasic
  have r := b.reg.bright.valid
  have west : ∀ x ∈ (board e).D, sp x ∈ Ha.ki := by
    intro x hx
    have g : (Plan.mold e).f x < 1 := hx.1
    exact (m.cap _ (g.le.trans (by norm_num))).le.trans (by norm_num)
  have s := seating w a b west f.locus
  exact {
    seats := s
    wears := w
    lector := ⟨⟨a,r,m.venue_pos,m.box_venue,st_valid⟩,rfl,v,fun {x} => west x,y.bare.k,b,_,t⟩
    atelier := atelier_of_vocal s.toTheatre b.valid r v
    tune := t
    ready := y.bare.ready
    album := Album.Media.good he
    decodes := BeamDecoderAPI.decodes he }

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Exterior.makeOffice

end

namespace Tour

/-! ### Rates for a request -/

variable {θ : Turf} {B : Board θ} {z : Hy ℂ}

section
variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
variable {f : Hy (Cx (Ground R))}

def vox (f : Cx (Ground R)) : Duo (Sp → R) := fun i => (f (Duo.key i)).uncurry

lemma signal_hi (h : Request.Spun B.P z f) (hP : 0 < B.P) (hz : ‖z‖ ≐ 1)
    (x : Hy Sp) (i) :
    AllJetAt pulse.sub (1 * B.fee z x) (vox f i) x :=
  (h.jet_fare hP hz (Bound.const ‖Duo.key i‖) x).mono (.of_ev_eq
    (.of_forall (one_mul _).symm))

abbrev Vivid (B : Board θ) (z : ℂ) (M : ℝ) (f : Cx (Ground R)) :=
  B.VolumeKnob z M (vox f)

lemma signal_lo (h : Request.Spun B.P z f) (hP : 0 < B.P) (hz : Ev (z ≠ 0))
    {M : Hy ℝ} (m : Ev (1 ≤ M)) : Ev (Vivid B z M f) := by
  filter_upwards [hz,h.profile,h.twist,m] with _ e p t m
  intro i x
  refine (Ha.Profile.twist_allJet p hP t e _ (Duo.key i) x).mono ?_
  unfold fee
  ugrow [m]

lemma signal_echo {P : ℝ} (h : Request.Spun P z f) :
    Ev (Repeats z (tx P 0) Set.univ (vox f)) :=
  h.twist.mono fun g x _ => by
    let u (y : Sp) : Cx R := (f.at (y 0)).at (sp y)
    change Turns z (Duo.ofCx (u x)) (Duo.ofCx (u (x + tx P 0)))
    refine turns_ofCx.mpr (Cx.ext fun w => ?_)
    change f w _ _ = f (w * z) _ _
    rw [Pi.add_apply, tx_zero, g, sp_add, sp_tx, add_zero]

end

abbrev FSrc := Cx (Ground (Ten ℝ))
abbrev ASrc := Cx (Ground Reduced.Param)

/-- Normalize the target fields. -/
def Priced (B : Board θ) (z : Hy ℂ) (f : Hy FSrc) (g : Hy ASrc) (c : Hy ℝ) :=
  c ≲[pulse.sub] 1 ∧ Ev (1 ≤ c) ∧
    B.VolumeKnob z c (vox f) ∧ B.VolumeKnob z c (vox g)

def tag (B : Board θ) (z : Hy ℂ) (f : Hy FSrc) (g : Hy ASrc) : Hy ℝ :=
  Classical.epsilon (α := Hy ℝ) (Priced B z f g)

lemma priced {f : Hy FSrc} {g : Hy ASrc} (hf : Request.Spun B.P z f) (hg : Request.Spun B.P z g)
    (hP : 0 < B.P) (hz : ‖z‖ ≐ 1) : Priced B z f g (tag B z f g) := by
  refine Classical.epsilon_spec (p := Priced B z f g) ?_
  have k : Tests (.flat Set.univ (B.fee z)) pulse.sub 1
      (fun y => ((vox f false y, vox f true y), (vox g false y, vox g true y))) :=
    tests_flat.mpr fun x _ =>
      ((signal_hi hf hP hz x _).prodMk (signal_hi hf hP hz x _)).prodMk
        ((signal_hi hg hP hz x _).prodMk (signal_hi hg hP hz x _))
  obtain ⟨c,hc,p,t⟩ := k.tight (wide_sub _).loose
  simp only [mul_one] at t
  have j := fun x => tests_flat.mp t x (.of_forall (Set.mem_univ _))
  refine ⟨c,hc,p,?_,?_⟩
  · rintro (_|_) x
    exact (j x).fst.fst
    exact (j x).fst.snd
  · rintro (_|_) x
    exact (j x).snd.fst
    exact (j x).snd.snd

section
variable [Keys] {e : Cal.Env}

def styleOf (r : Request e) : Mode :=
  ⟨decide (r.kind ≠ .nonlinear), decide (r.kind = .pin), r.twist⟩

lemma tangent (r : Request e) : (styleOf r).tangent = false ↔ r.kind = .nonlinear :=
  decide_eq_false_iff_not.trans not_not

lemma pin (r : Request e) : (styleOf r).pin = true ↔ r.kind = .pin :=
  decide_eq_true_iff

end
end Tour

variable [Base] [Ray.Layout] [Plan] [Keys] [Album.Base] [Mount] [Suit] [Decoder]
variable {e : Cal.Env}

namespace Tour

def rates (r : Request e) : Rates :=
  ⟨vox r.force, vox r.act, tag (board e) r.twist r.force r.act⟩

end Tour

namespace Ticket
open Tour

variable [Cusp.Engine] [Gear.Climate] [Tracks]
variable {r : Request e} (t : Ticket e) (h : r.Accepted)
include t h

lemma admits : (board e).ModeReady (styleOf r) := by
  have u : Real.exp (-2 * (board e).τ.γ * (board e).P) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) t.ready.gamma.le) t.seats.P_pos.le
  refine ⟨?_,?_,h.twist_bound.1,?_⟩
  · intro a
    rw [h.nonlinear ((tangent r).mp a)]
    rfl
  · exact fun hp => h.unit (mt (pin r).mpr (by simp [hp]))
  · by_cases g : r.kind = .pin
    · exact (h.pin g).mono fun k => k.2.1.1
    · exact (h.unit g).mono fun k => u.trans_eq k.symm

lemma pays : Priced (board e) r.twist r.force r.act (rates r).cost :=
  priced h.ok.force h.ok.act t.seats.P_pos h.twist_bound

omit [Suit] [Decoder] [Cusp.Engine] [Gear.Climate] [Tracks] t in
lemma off : Ev (∀ x, sp x ∈ Ha.cube → x ∉ (board e).τ.setup.locus →
    ∀ i, (rates r).act i x = 0) :=
  h.ok.locus.mono fun k x hc ho i => by
    by_contra g
    exact ho (k (Duo.key i) ⟨subset_tsupport _ g,hc⟩)

lemma sound : (board e).Soundtrack (organ e) (Suit.beam e).φ (styleOf r) (rates r) r.cast where
  seats := t.seats
  amp := ⟨t.seats.toTheatre, t.admits h, by
    have a := t.seats.toAxle
    obtain ⟨-,p,f,g⟩ := t.pays h
    have n := (t.admits h).allowed.echo_ne
    refine ⟨⟨p,g,f⟩,?_,?_⟩
    · filter_upwards [p,signal_lo h.ok.force a.P_pos n p,signal_lo h.ok.act a.P_pos n p]
      exact fun _ h f g => ⟨.of_forall h,g,f⟩
    · filter_upwards [signal_echo h.ok.act,signal_echo h.ok.force,off h]
      exact fun _ g f off => ⟨fun i x hx =>
        off x (a.chip_cube hx) (Set.disjoint_left.mp a.chip_off hx) i,g,f⟩,
    ⟨_,t.tune⟩,t.decodes⟩
  credits := {
    tangent := tangent r
    off := (off h).mono fun off j i x hx =>
      off x (t.seats.cube (t.seats.fleet_core.diamond i hx))
        (Set.disjoint_left.mp (t.seats.clear i) hx) j
    force := by rintro (_|_) <;> exact .of_forall rfl }

omit h in
lemma straight : (board e).ModeReady .straight :=
  t.admits (Request.Good.of_nl (p := 0) (.const _))

end Ticket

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

variable [Sprig]

namespace Tour

/-! ### Desk and Kit -/

def machine (r : Request e) : Rig (board e).Ink :=
  (board e).rig (organ e) (Suit.beam e).φ (styleOf r) (rates r)

def ribbon (r : Request e) : Badge (board e).Ink where
  kick := if r.kind = .nonlinear then r.gain • (board e).strike (Sprig.data e) else 0
  bgKick := r.gain • (board e).strike (Sprig.data e)
  col := (board e).alto (styleOf r) (wand r) 0

def desk (e : Cal.Env) : Engine.Desk (GlobalK.key e) (Cue e) (board e).Ink (Request e) where
  view := (board e).port
  base := machine (.nl 0)
  kick := fun p => p.1 • (board e).strike (Sprig.data e)
  col := fun p => (board e).alto .straight (baton e p) 0
  rig := machine
  badge := ribbon

end Tour

@[instance_reducible] def makeKit : Kit where
  R e := (board e).Ink
  cell e := (Tour.desk e).cell

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Exterior.makeKit

lemma Tour.kick_linear [UIdx] : IsLinearMap ℝ (Tour.desk e).kick where
  map_add x y := add_smul x.1 y.1 _
  map_smul a x := mul_smul a x.1 _

lemma Tour.col_linear [UIdx] : IsLinearMap ℝ (Tour.desk e).col := by
  change IsLinearMap ℝ (fun p => (board e).alto .straight (baton e p) 0)
  constructor
  · intro x y
    rw [map_add]
    funext i
    exact Prod.ext rfl (add_zero _).symm
  · intro a x
    rw [map_smul]
    funext i
    exact Prod.ext rfl (smul_zero a).symm

omit [Suit] in
lemma Tour.quiet {r : Request e} (k : r.kind ≠ .nonlinear) : Ev ((ribbon r).kick = 0) :=
  .of_forall (ite_eq_right k)

variable [Requested] [Bouquet]
variable [Cusp.Engine] [Gear.Climate] [Tracks]
variable [Office] [BeamSolverAPI] [Sample.API] [MoldAPI] [MoldStencilAPI] [CorrectAPI]
variable [Ground.RegAPI] [LawAPI] [StateAPI] [RegularityAPI]

namespace Tour
variable (he : Requested.valid e) {r : Request e}
include he

lemma handbill (h : r.Accepted) :
    (board e).Handbill (organ e) (Suit.beam e).φ (styleOf r) (rates r) r.cast (Base.show0 e)
      (Bouquet.seed e) (Sprig.data e) (ribbon r) := by
  have t := Office.ticket he
  have m := (t.admits h).allowed
  exact {
    toSoundtrack := t.sound h
    cost := (t.pays h).1
    pin := pin r
    beams := BeamSolverAPI.beams he
    writes := t.atelier.writes m t.tune
    mass := t.lector.mass t.ready t.album.ctrl m
    straight := t.straight
    gain := by
      have p : Ev (‖r.point.1‖ ≤ ‖r.point‖) := .of_forall (le_max_left _ _)
      change r.point.1 ≲[(board e).ω.slim] 1
      ugrow [p,h.limited]
    kick := fun g => ite_eq_left g
    quiet := quiet
    bed := .of_forall rfl
    low := fun k => ⟨_,_,Motet.mono (t.plays h k) (Budget.base_le _),
      .of_forall (fun _ => rfl),.of_forall rfl⟩
    rest := fun k => (idle k).mono fun h => by
      change (board e).alto (styleOf r) (wand r) 0 = 0
      rw [h]
      rfl
  }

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
    rw [← Request.cast_nl]
    exact (handbill he (Request.Good.of_nl hp)).runs fun h => by cases h

theorem task (h : r.Accepted) (l : r.kind ≠ .nonlinear) :
    (desk e).Task (Bouquet.seed e) r.point r r.cast (Bouquet.exchange r) where
  limited := h.limited
  kind := l
  bg := rfl
  kick := .of_forall rfl
  runs := (handbill he h).runs fun _ =>
    ⟨_,_,_,GlobalK.narrow.tiny,GlobalK.narrow.tiny,rfl⟩

end Tour

theorem makeKitAPI [Reduced.ReducedAPI] [Capsule.ForwardAPI] [Engine.API] :
    letI := makeKit
    Kit.API :=
  letI := makeKit
  ⟨fun he => Engine.API.builds (Tour.prepared he),
    fun he _ h l => Engine.API.responds (Tour.prepared he) (Tour.task he h l)⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Exterior.makeKitAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior
