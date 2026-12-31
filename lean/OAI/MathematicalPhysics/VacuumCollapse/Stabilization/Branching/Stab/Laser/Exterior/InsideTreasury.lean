module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.InsideQuill
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalKRawE
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.GlobalK.IVPoleFeed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

open scoped Names

open_stabilization_methods

/-!
# Supplies for setting up the exterior cell

Geometry, and pricing the through columns and targets. The border
credit in a desk uses a normalization (principal per unit credit)
so these columns have bounded cost even at the base budget.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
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

namespace Board
open scoped SmoothBranching.Ultra.UPar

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

open Branching.Stab.Port.Control SmoothBranching.Stab.Port.Control Ray.Layout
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

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Exterior.makeOffice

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

lemma signal_flat {z : ℂ} {f : Cx (Ground R)} (hP : 0 < B.P)
    (hp : ∀ w, Ha.Profile ⊤ (f w)) (ht : Cx.Twist B.P z f) (hz : z ≠ 0)
    {M : ℝ} (hm : 1 ≤ M) : Vivid B z M f := by
  intro i x
  refine (Ha.Profile.twist_allJet hp hP ht hz _ (Duo.key i) x).mono ?_
  unfold fee
  ugrow [hm]

lemma signal_lo (h : Request.Spun B.P z f) (hP : 0 < B.P) (hz : Ev (z ≠ 0))
    {M : Hy ℝ} (m : Ev (1 ≤ M)) : Ev (Vivid B z M f) := by
  filter_upwards [hz,h.profile,h.twist,m] with _ e p t m using signal_flat hP p t e m

lemma signal_echo {P : ℝ} (h : Request.Spun P z f) :
    Ev (Repeats z (tx P 0) Set.univ (vox f)) :=
  h.twist.mono fun g => signal_repeats g

end

abbrev FSrc := Cx (Ground (Ten ℝ))
abbrev ASrc := Cx (Ground Reduced.Param)

section
variable [Keys] {e : Cal.Env}

def styleOf (r : Request e) : Mode :=
  ⟨decide (r.kind ≠ .nonlinear), decide (r.kind = .pin), r.twist⟩

lemma tangent (r : Request e) : (styleOf r).tangent = false ↔ r.kind = .nonlinear :=
  decide_eq_false_iff_not.trans not_not

lemma pin (r : Request e) : (styleOf r).pin = true ↔ r.kind = .pin :=
  decide_eq_true_iff

end

abbrev Rows (d : ℕ) := Credit d →ₗ[ℝ] Duo TenField

def offer {d : ℕ} (f : Hy FSrc) (g : Hy ASrc) (L : Hy (Rows d)) (c : Hy ℝ) : Rates d :=
  ⟨vox f, vox g, c, L.comp (c⁻¹ • LinearMap.id)⟩

/-- The same subpower price sets the target cost and the exchange
rate for credit columns. -/
def Priced (B : Board θ) (z : Hy ℂ) (f : Hy FSrc) (g : Hy ASrc)
    (L : Hy (Rows B.nCols)) (c : Hy ℝ) :=
  c ≲[pulse.sub] 1 ∧ B.Loud z (offer f g L c)

def price (B : Board θ) (z : Hy ℂ) (f : Hy FSrc) (g : Hy ASrc)
    (L : Hy (Rows B.nCols)) : Hy ℝ :=
  Classical.epsilon (α := Hy ℝ) (Priced B z f g L)

set_option synthInstance.maxSize 256 in
lemma priced {f : Hy FSrc} {g : Hy ASrc} {L : Hy (Rows B.nCols)}
    (hf : Request.Spun B.P z f) (hg : Request.Spun B.P z g)
    (hP : 0 < B.P) (hz : ‖z‖ ≐ 1)
    (h : ∀ (e : Credit B.nCols) (x : Hy Sp) i,
      AllJetAt pulse.sub (1 * B.fee z x) (L e i) x) :
    Priced B z f g L (price B z f g L) := by
  refine Classical.epsilon_spec (p := Priced B z f g L) ?_
  let b := Module.finBasis ℝ (Credit B.nCols)
  have k : Tests (.flat Set.univ (B.fee z)) pulse.sub 1
      (fun y i => (vox g i y, vox f i y, fun j => L (b j) i y)) :=
    tests_flat.mpr fun x _ => .pi fun i =>
      (signal_hi hg hP hz x i).prodMk
        ((signal_hi hf hP hz x i).prodMk (.pi fun j => h _ _ _))
  obtain ⟨c,hc,hp,t⟩ := k.tight (wide_sub _).loose
  simp only [mul_one] at t
  have u := fun i x => (tests_flat.mp t x (.of_forall (Set.mem_univ _))).apply i
  refine ⟨c,hc,hp,fun i x => (u i x).fst, fun i x => (u i x).snd.fst, fun j i x => ?_⟩
  change AllJetAt .base _ (L (c⁻¹ • b j) i) x
  simp only [map_smul]
  refine (((u i x).snd.snd.apply j).const_smul (c := c⁻¹) .rfl).mono (.of_ev_eq ?_)
  filter_upwards [hp] with _ h
  rw [inv_mul_cancel_left₀ (zero_lt_one.trans_le h).ne', one_mul]

end Tour

variable [Base] [Ray.Layout] [Plan] [Keys] [Album.Base] [Mount] [Suit] [Decoder]
variable {e : Cal.Env}
open Branching.Stab.Pole SmoothBranching.Stab.Pole
open scoped SmoothBranching.Cx
attribute [local instance 2000] Cx.instNormedSpaceReal

namespace Tour

variable [Lamp]

def cut (r : Request e) : Credit e.n →ₗ[ℝ] Cx (V e.n) :=
  if r.border then Cx.pairEquiv.symm.toLinearMap else 0

def emit (r : Request e) : Hy (Cx (V e.n) →ₗ[ℂ] FSrc) :=
  (Lamp.source e).send (Base.show0 e).P r.twist

def meter (r : Request e) : Hy (Rows e.n) :=
  let play : FSrc →ₗ[ℝ] Duo TenField := ⟨⟨vox,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  play.comp (((emit r).restrictScalars ℝ).comp (cut r))

def deposit (r : Request e) : Hy ℝ := price (board e) r.twist r.force r.act (meter r)

/-- Actual force coordinates paid for by the desk credits. -/
def principal (r : Request e) : Hy (Credit e.n →ₗ[ℝ] Cx (V e.n)) :=
  (cut r).comp ((deposit r)⁻¹ • LinearMap.id)

def rates (r : Request e) : Rates (board e).nCols :=
  offer r.force r.act (meter r) (deposit r)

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
    · exact (h.pin g).mono fun k => k.2.2.1.1
    · exact (h.unit g).mono fun k => u.trans_eq k.symm

omit h in
lemma straight : (board e).ModeReady .straight :=
  t.admits (Request.Good.of_nl (p := 0) (.const _))

variable [Lamp]

omit [Suit] [Decoder] [Cusp.Engine] [Gear.Climate] [Tracks] t in
lemma off : Ev (∀ x, sp x ∈ Ha.cube → x ∉ (board e).τ.setup.locus →
    ∀ i, (rates r).act i x = 0) :=
  h.ok.locus.mono fun k x hc ho i => by
    by_contra g
    exact ho (k (Duo.key i) ⟨subset_tsupport _ g,hc⟩)

variable [Requested] [Lamp.API] (he : Requested.valid e)
include he

lemma pays : Priced (board e) r.twist r.force r.act (meter r) (deposit r) :=
  priced h.ok.force h.ok.act t.seats.P_pos h.twist_bound fun c =>
    signal_hi (f := emit r (cut r c)) (Request.TargetOK.send he h.twist_bound
      (c := cut r c) (.const _)).force t.seats.P_pos h.twist_bound

lemma minimum : Ev (1 ≤ deposit r) := (t.pays h he).2.limit

lemma recover {u : Hy (Cx (V e.n))}
    (hu : ‖u‖ ≲[pulse.sub] 1) (z : r.border = false → Ev (u = 0)) :
    ∃ c : Hy (Credit e.n), ‖c‖ ≲[pulse.sub] 1 ∧ Ev (principal r c = u) := by
  have f := t.pays h he
  let g := (Cx.pairEquiv (E := V e.n)).toLinearMap.toContinuousLinearMap
  refine ⟨deposit r • g u, ?_, ?_⟩
  · simp only [norm_smul]
    have b : Ev (‖g u‖ ≤ ‖g‖ * ‖u‖) := .of_forall (g.le_opNorm _)
    ugrow [b,f.1,hu]
  · change Ev (cut r ((deposit r)⁻¹ • (deposit r • g u)) = u)
    by_cases hr : r.border
    · filter_upwards [t.minimum h he] with _ hi
      rw [cut, ite_eq_left hr, inv_smul_smul₀ (zero_lt_one.trans_le hi).ne']
      exact Cx.pairEquiv.symm_apply_apply _
    · filter_upwards [z (Bool.eq_false_iff.mpr hr)] with _ hz
      rw [hz,cut,ite_eq_right hr]
      rfl

lemma principal_bound {x : Hy (Credit e.n)} {A : Hy ℝ}
    (hx : ‖x‖ ≲[pulse.sub] A) : ‖principal r x‖ ≲[pulse.sub] A := by
  let g := (cut r).toContinuousLinearMap
  have b : Ev (‖principal r x‖ ≤ ‖g‖ * ‖(deposit r)⁻¹‖ * ‖x‖) :=
    .of_forall (by intro; rw [mul_assoc, ← norm_smul]; exact g.le_opNorm _)
  ugrow [b,t.minimum h he,hx]

lemma sound : (board e).Soundtrack (organ e) (Suit.beam e).φ (styleOf r) (rates r) r.cast where
  seats := t.seats
  amp := ⟨t.seats.toTheatre, t.admits h, by
    have a := t.seats.toAxle
    have p := t.minimum h he
    have n := (t.admits h).allowed.echo_ne
    have j := Lamp.API.good he
    refine ⟨(t.pays h he).2,?_,?_,?_⟩
    · filter_upwards [p,signal_lo h.ok.force a.P_pos n p,signal_lo h.ok.act a.P_pos n p,
        n,j.profile,j.twist]
      exact fun _ h f g n p k => ⟨.of_forall h,g,f, fun c =>
        signal_flat (f := emit r (Tour.principal r (Module.finBasis ℝ (Credit (board e).nCols) c)))
          a.P_pos (p _ _) (k _ n _) n le_rfl⟩
    · filter_upwards [signal_echo h.ok.act,signal_echo h.ok.force,off h]
      exact fun _ g f off => ⟨fun i x hx =>
        off x (a.chip_cube hx) (Set.disjoint_left.mp a.chip_off hx) i,g,f⟩
    · filter_upwards [n,j.twist] with _ n k c
      exact signal_repeats (k _ n (principal r c)),
    ⟨_,t.tune⟩,t.decodes⟩
  credits := {
    tangent := tangent r
    off := (off h).mono fun off j i x hx =>
      off x (t.seats.cube (t.seats.fleet_core.diamond i hx))
        (Set.disjoint_left.mp (t.seats.clear i) hx) j
    force := by rintro (_|_) <;> exact .of_forall rfl
    clear := (Lamp.API.good he).clear.mono fun k c j i => k _ (principal r c) (Duo.key j) i }

end Ticket

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
