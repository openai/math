module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Finish
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserHousing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics.ShutterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Solar.High
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.RankOcclusion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DeskSight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteContinuation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.FillVelocity
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cuff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# The stable station

First we lock the allocator; then we conclude the laser campaign. On the final arc we have
**joint** rank:

* Shoot detuning outputs. The tightened rack has the same
  detuning derivatives.
* Within the detuning kernel, shoot allocator outputs (using
  variations just before the allocator lock).
* Within the resulting joint kernel, shoot optical outputs.

In addition we have the required qualification for allocator outputs at **all unit twists**.
Thus we are again in position to use physical rank, and transport
access along the arc. And at full power the intrinsic shrinking
plays are stable.

See Hn, Ho, Xo.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open scoped Ultra.UPar

/-!
## Locking the allocator

Move inside the detuning zero locus, to lock also the allocator coordinates.
Readings are additive (on regular fields). See Hn.
-/

section

open Set Ultra EAlg
open scoped FastInstances Weyl.Fast

namespace Ha.Setup

local notation "Field" => Ground (Ten ℝ)

variable {s : Setup} {k : ℕ∞}

theorem Smooth.readA_sensor_bound (h : s.Smooth k) (pos : 0 < s.span)
    (n : ℤ) (i : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Field) (r : ℝ), 0 ≤ r →
      (∀ z ∈ s.sensors, ‖u.uncurry z‖ ≤ r) → ‖s.readA u n i‖ ≤ C * r := by
  have compact : IsCompact (window s.span n) := isCompact_window
  obtain ⟨B, b⟩ := compact.exists_bound_of_continuousOn
    (h.recvA i).cd.continuous.continuousOn
  let c := Fintype.card SymIx * |B| + 1
  have cp : 0 < c := by unfold c; positivity
  refine ⟨(s.span / 2) * c, by positivity, ?_⟩
  intro u r hr hu
  rw [mul_assoc, mul_comm]
  apply sample_bound pos
  intro t ht x hx
  change ‖s.recvA i t x ⬝ᵥ u t x‖ ≤ c * r
  by_cases z : s.recvA i t x = 0
  · rw [z, zero_dotProduct, norm_zero]; exact mul_nonneg cp.le hr
  have bd : ‖s.recvA i t x‖ ≤ B := by simpa using b _ (tx_mem_window.mpr ⟨ht, hx⟩)
  have ud : ‖u t x‖ ≤ r := by
    have hm : tx t x ∈ s.sensors :=
      mem_iUnion.mpr ⟨i, Or.inr (tx_mem_footprint hx z)⟩
    simpa using hu _ hm
  refine (norm_dotProduct_le_card ..).trans (mul_le_mul ?_ ud (norm_nonneg _) cp.le)
  exact (mul_le_mul_of_nonneg_left (bd.trans (le_abs_self _)) (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem Smooth.readA_sub {u v : Field} (h : s.Smooth k)
    (hu : Continuous u.uncurry) (hv : Continuous v.uncurry) :
    s.readA (u - v) = s.readA u - s.readA v := by
  funext n
  exact eq_sub_of_add_eq <| by
    rw [← h.readA_add, sub_add_cancel]
    · exact fun _ _ => (hu.sub hv).continuousAt
    · exact fun _ _ => hv.continuousAt

theorem field_continuous {u : Field} {m : ℕ} (hu : (Ground.Iso m univ).mem u)
    (le : 1 ≤ m) : Continuous u.uncurry :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((Ground.Iso_class (k := 0) (Ground.Iso_of_le hu.choose_spec le)
      isOpen_univ).at trivial).continuousAt

open Stab.Laser in
theorem Smooth.jets_readA {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T : Set P} {u : P → Field} {du : P → P → Field} {m : ℕ}
    (h : s.Smooth k) (pos : 0 < s.span) (n : ℤ) (i : ℕ)
    (hT : IsOpen T) (hm : 1 ≤ m) (hu : Jets (Ground.Iso m univ) T u du) :
    Jets .ofNorm T (fun p => s.readA (u p) n i) (fun p v => s.readA (du p v) n i) := by
  let S : Submodule ℝ Field := {
    carrier := {u | Continuous u.uncurry}
    add_mem' := fun hx hy => Continuous.add hx hy
    smul_mem' := fun a _ hx => Continuous.const_smul hx a
    zero_mem' := continuous_const
  }
  obtain ⟨C, hp, hb⟩ := h.readA_sensor_bound pos n i
  refine hu.map_on hT S
    (fun p h => field_continuous (hu.mem p h) hm)
    (fun p h v => field_continuous (hu.mem' p h v) hm)
    (fun x => s.readA x n i) hp
    (fun a x _ => congrArg (fun f => f n i) (readA_smul s a x))
    (fun hx hy => congrArg (fun f => f n i) (h.readA_sub hx hy))
    (fun x _ c hx => hb x c (Ground.Iso_valid.nonneg hx)
      fun _ _ => Gauge.cube_apply hx trivial)

theorem Smooth.little_readA {u : Hy Field} {r : Hy ℝ}
    (h : s.Smooth k) (pos : 0 < s.span) (n : ℤ) (i : ℕ)
    (hu : ∀ z : Hy (V 4), Ev (z ∈ s.sensors) → ‖u.uncurry z‖ ≺₀ r) :
    s.readA u n i ≺₀ r := by
  obtain ⟨C, hp, hb⟩ := h.readA_sensor_bound pos n i
  intro ε he
  have ev : Ev (∀ z ∈ s.sensors, ‖u.uncurry z‖ ≤ ε/C * |r|) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz => by
      simpa only [abs_norm] using hu z hz (div_pos he hp)
  filter_upwards [ev] with _ hu
  have g := hb u _ (by positivity) hu
  rwa [← mul_assoc, mul_div_cancel₀ ε hp.ne', Real.norm_eq_abs] at g

end Ha.Setup

namespace Stab.Laser

open Port.Control.Base (show0)
open Album.Base

/-! On the incoming frame, the explicit allocator correction xi still
comes from the base modulation columns. It changes of course with
parameter restrictions, but doesn't itself require the PDE
continuation through the chamber. -/

variable [Keys] [Port.Control.Base] [Album.Base]
variable [CutD] [FixM] [Next.East] {e : Cal.Env}

/-- The explicit allocator correction on an arc.
Used throughout for validity of allocator inputs. -/
structure Allocated (e : Cal.Env) (a : Arc e (Album e.θ)) : Prop where
  fn : Ev (∀ p, (show0 e).east.Valid (show0 e).P (a.fn p).xi)
  vel : Ev (∀ p v, (show0 e).east.Valid (show0 e).P (a.vel p v).xi)
  nil (p : Hy (Cue e)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev ((show0 e).east.ValidTwist (show0 e).P z⁻¹ (Cx.map Album.xi (a.nil p z i)))

namespace Door

theorem frame_allocated (h : Album.Pictures e)
    (h₀ : (show0 e).east.Valid (show0 e).P (zero e).xi) :
    Allocated e (frame e) where
  fn := .of_forall (by
    intro _ p
    exact h₀.add ((h.scene ((CutD.tilt e).fn p)).valid.smul pulse.σ))
  vel := .of_forall (by
    intro _ p v
    exact (h.scene ((CutD.tilt e).vel p v)).valid.smul pulse.σ)
  nil _ z hz i := by
    filter_upwards [hz] with _ hz
    change (show0 e).east.ValidTwist (show0 e).P z⁻¹
      (pulse.σ • Cx.map Album.xi (echo e z i))
    rw [← IsScalarTower.algebraMap_smul ℂ]
    exact (h.reel z hz i).valid.smul _

end Door
end Stab.Laser

namespace Stab.Laser.Door

open Port.Control.Base (show0)
open Album.Base

variable [Keys] [Port.Control.Base] [Optics.Booth] [Keys.Index]

/-- The allocator block reads the nonredundant cells; thus at its zero the
whole allocator output is muted. -/
theorem ring_eq_zero {e : Cal.Env} (a : Album e.θ)
    (setup : (show0 e).east.RightE ⊤ (show0 e).P)
    (valid : (show0 e).east.Valid (show0 e).P a.xi)
    (per : Function.Periodic a.v (show0 e).P)
    (bell0 : bell e a = 0) :
    ring e a = 0 := by
  obtain ⟨_, _, ht⟩ := setup.timed
  have g : (show0 e).east.Valid (show0 e).P (ring e a) :=
    (setup.periodic.readA_valid ht per).add valid

  have h (i : Keys.onodes e) : ring e a i.val.1 i.val.2 = 0 := by
    obtain ⟨j, rfl⟩ := (Keys.okey e).surjective i
    exact congrFun bell0 j
  exact g.eq_of_cell Ha.Setup.valid_zero setup.periodic fun n i hi => h ⟨(n, i), hi⟩

/-- The allocator reading of a variation with explicit coordinate scaled
exactly, and sensor field scaled to leading order. -/
theorem bell_little {e : Cal.Env} (setup : (show0 e).east.RightE ⊤ (show0 e).P)
    {a b : Hy (Album e.θ)}
    (ha : Ev (Continuous a.v.uncurry)) (hb : Ev (Continuous b.v.uncurry))
    (xi : Ev (a.xi = pulse.σ • b.xi))
    (low : ∀ z : Hy (V 4), Ev (z ∈ (show0 e).east.sensors) →
      ‖(a.v - pulse.σ • b.v).uncurry z‖ ≺₀ pulse.σ)
    (i : OKey e) (x : Hy ℝ) (eq : Ev (bell e b i = x)) :
    bell e a i - pulse.σ * x ≺₀ pulse.σ := by
  let s := (show0 e).east
  let n := (Keys.okey e i).val.1
  let j := (Keys.okey e i).val.2
  intro ε hε
  have r := setup.smooth.little_readA setup.periodic.span_pos n j low hε
  filter_upwards [r, ha, hb, xi, eq] with _ r ha hb xi eq
  have hc : Continuous (pulse.σ • b.v).uncurry := hb.const_smul pulse.σ
  rw [setup.smooth.readA_sub ha hc, Ha.Setup.readA_smul] at r
  rw [← eq]
  change |s.readA a.v n j + a.xi n j - pulse.σ * (s.readA b.v n j + b.xi n j)| ≤ _
  rw [xi, mul_add]
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_right_eq_sub]
  exact r

open Asymptotics

variable [Album.Base] [CutD] [FixM] [Next.East]

def chime (e : Cal.Env) : Hy (Cue e → V (Keys.o e)) :=
  fun p => bell e ((frame e).fn p)

def dchime (e : Cal.Env) : Hy (Cue e → Cue e → V (Keys.o e)) :=
  fun p v => bell e ((frame e).vel p v)

variable [Piano]

structure Threshold (e : Cal.Env) : Prop where
  valid : e.θ.Valid
  cut : CutD.Good e
  pics : Album.Pictures e
  track : Album.Track e
  setup : (show0 e).east.RightE ⊤ (show0 e).P
  alloc : Allocated e (frame e)
  init : ring e (zero e) = 0
  origin : Ev ((frame e).fn 0 = zero e)
  periodic (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4)) :
    Ev (Function.Periodic ((frame e).fn p).v (show0 e).P)
  jets : ∃ k, 1 ≤ k ∧ Ev (Jets (Ground.Iso k univ) (Metric.ball 0 4)
    (fun p => ((frame e).fn p).v) (fun p v => ((frame e).vel p v).v))
  nil (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1))
    (i : OKey e) (w : ℂ) :
    Ev (Continuous ((frame e).nil p z i w).v.uncurry)
  low (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4)) (s : Sting e) (hs : s.Good)
    (z : Hy (V 4)) (hz : Ev (z ∈ (show0 e).east.sensors)) :
    ‖(((frame e).grad p s).v -
      (((Album.guide e).pre (CutD.tilt e)).grad p s).v).uncurry z‖ ≺₀ pulse.σ

variable {e : Cal.Env}

private theorem continuous_picture (f : Threshold e) {b : Hy (Album e.θ)}
    (h : Album.Steady b) : Ev (Continuous b.v.uncurry) := by
  have tower := f.valid.tower
  have big : 1 ≤ e.θ.xt / 20 := by unfold Turf.xt; upar at tower
  exact h.v.mem.mono fun m => Ha.Setup.field_continuous m big

theorem Threshold.echo (f : Threshold e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i j : OKey e) (w : ℂ) :
    bell e ((frame e).nil p z i w) j - pulse.σ * (if j = i then w.re else 0)
      ≺ pulse.σ := by
  refine Little.strict (bell_little f.setup (f.nil p hp z hz i w)
    (continuous_picture f (f.pics.nil z hz i w (.const _))) (.of_forall rfl)
    ?_ _ _ (hz.mono fun hz => f.track.alloc z hz i j w))
    (pulse.σ_pos.mono fun h => h.ne')
  intro x hx
  have h1 := f.low p hp (.nil z i false) hz x hx
  have h2 := f.low p hp (.nil z i true) hz x hx

  let d : Hy (Cx (Ground (Ten ℝ))) :=
    Cx.map Album.v ((frame e).nil p z i) - pulse.σ • Cx.map Album.v (Album.Base.echo e z i)
  change ‖d.re.uncurry x‖ ≺₀ pulse.σ at h1
  change ‖d.im.uncurry x‖ ≺₀ pulse.σ at h2
  change ‖(d w).uncurry x‖ ≺₀ pulse.σ
  rw [little_iff_isLittleO, isLittleO_norm_left] at h1 h2 ⊢
  have eq [UIdx] : d w = w.re • d.re - w.im • d.im := congrArg (fun f => f w) d.pair_self.symm
  simp only [eq]
  exact (h1.const_smul_left w.re).sub (h2.const_smul_left w.im)

theorem Threshold.siren (f : Threshold e) :
    Siren 4 (fun p => p.2.2.1) (chime e) (dchime e) := by
  obtain ⟨k, hk, jet⟩ := f.jets
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [f.cut.map.jets, jet] with _ hj h
    refine Jets.pi_ofNorm fun i => ?_
    let key := (Keys.okey e i).val
    have hd := hj.mono (Metric.ball_subset_ball (by norm_num : (4 : ℝ) ≤ 5))
    have read := f.setup.smooth.jets_readA f.setup.periodic.span_pos key.1 key.2
      Metric.isOpen_ball hk h
    let L : Cue e →ₗ[ℝ] ℝ :=
      pulse.σ • ((LinearMap.proj key.2).comp ((LinearMap.proj key.1).comp (Album.xi.comp (beam e))))
    have wx := Jets.ofNorm_affine ((zero e).xi key.1 key.2) L univ
    exact read.add_gauge (wx.comp hd (fun _ _ => trivial)) Gauge.ofNorm_valid
  · filter_upwards [f.origin] with _ o
    funext i
    simp only [chime, bell, o, f.init]
    rfl
  · intro p v hp hv
    apply Little.strict _ (pulse.σ_pos.mono fun h => h.ne')
    rw [little_iff_isLittleO, isLittleO_norm_left, isLittleO_pi]
    intro i
    have hp' : Ev (‖p‖ < 5) := hp.mono fun h => h.trans (by norm_num)
    have cont : Ev (Continuous ((frame e).vel p v).v.uncurry) := by
      filter_upwards [hp, jet] with _ hp h
      exact Ha.Setup.field_continuous (h.mem' _ (mem_ball_zero_iff.mpr hp) v) hk
    let w : Hy (Cue e) := (CutD.tilt e).vel p v
    have β := f.pics.real w (f.cut.map.safe p v hp' hv)
    refine (bell_little f.setup cont (continuous_picture f β) (.of_forall rfl)
      (f.low p hp (.tangent v) hv) i (v.2.2.1 i) ?_).littleO
    filter_upwards [f.cut.other, hp'] with _ o hp
    exact (f.track.o w i).trans
      (congrArg (fun x => x.1 i) ((o p (mem_ball_zero_iff.mpr hp)).2 v))

def Click (e : Cal.Env) (t : Tilt e) : Prop :=
  t.Good 3 4 ∧
    Ev (∀ p ∈ Metric.ball 0 3, chime e (t.fn p) = 0 ∧
      (∃ y, t.fn p = p + (0, 0, y, 0)) ∧
      ∀ v, ∃ y, t.vel p v = v + (0, 0, y, 0))

@[instance_reducible]
public def makeDoor : Door where
  tilt e :=
    letI : Nonempty (Tilt e) := ⟨.id⟩
    Classical.epsilon (Click e)

private theorem Threshold.grace_aux [Door] (f : Threshold e)
    (hc : Click e (tilt e)) : Grace e := by
  obtain ⟨gt, ev⟩ := hc
  have gt5 : (tilt e).Good 3 5 :=
    (Tilt.Good.id (by norm_num : (4 : ℝ) ≤ 5)).comp gt
  have sr := f.siren
  refine {
    map := gt
    input := f.cut.map.comp gt5
    other := ?_
    origin := ?_
    mute := ?_
    silent := ?_
    surj := ?_
    nil := fun p hp => f.echo _ (gt.lt p hp)
  }
  · filter_upwards [ev, gt5.maps, f.cut.other] with _ ec mt other p hp
    have eq := other _ (mt hp)
    obtain ⟨_, ⟨y, h⟩, hv⟩ := ec p hp
    refine ⟨(congrArg Prod.snd eq.1).trans ?_,
      fun v => (congrArg Prod.snd (eq.2 _)).trans ?_⟩
    · simp [h]
    · obtain ⟨_, hy⟩ := hv v
      simp [hy]
  · filter_upwards [f.origin, gt.origin] with _ g h
    exact (congrArg (frame e).fn h).trans g
  · intro p hp
    filter_upwards [ev, hp, f.alloc.fn, f.periodic _ (gt.lt p hp)] with _ g h a per
    exact ring_eq_zero _ f.setup (a _) per (g p (mem_ball_zero_iff.mpr h)).1
  · intro p hp
    filter_upwards [ev, hp, gt.jets, gt.maps, sr.jets] with i g h j m sj v
    have h := mem_ball_zero_iff.mpr h
    have jet := sj.comp j m
    change dchime e ((tilt e).fn p) ((tilt e).vel p v) = 0
    have eq : chime e ∘ (tilt e).fn =ᶠ[nhds p] fun _ => 0 :=
      (Metric.isOpen_ball.eventually_mem h).mono fun p hp => (g p hp).1
    exact (congrFun (jet.fderiv_eq p h).symm v).trans (by
      rw [eq.fderiv_eq, fderiv_const_apply]; rfl)
  · intro p hp
    have sur := (sr.trim_o (s := 3) (by norm_num) (by norm_num)).surj
    filter_upwards [sur, gt.lt p hp] with _ g h
    exact g _ (mem_ball_zero_iff.mpr h)

theorem Threshold.grace (f : Threshold e) : letI := makeDoor; Grace e := by
  let := makeDoor
  refine f.grace_aux ?_
  have ex : ∃ t, Click e t := (f.siren.trim_o (by norm_num) (by norm_num)).tilt
  exact Classical.epsilon_spec ex

end Stab.Laser.Door
end

section
namespace Stab.Laser

open Set Ultra Cal
open scoped FastInstances Weyl.Fast

namespace Door

open Port.Control.Base (show0)
open Album.Base
open Next

variable [Port.Control.Base] [Requested] [Keys] [Optics.Booth] [Keys.Index]
  [Album.Base] [CutD] [FixM] [East] [Piano]

variable [Tracks] [Ray.Layout] [Ray.Layout.Suit] [East.API]
  [CutD.API] [Album.Media] [Album.Film] [Album.Disc]
  [SiteCore] [SiteData] [Stage] [Cusp.Engine] [StoryAPI] [LatchAPI]
  [Port.Control.RenderBaseAPI]

theorem threshold {e : Env} (he : Requested.valid e) : Threshold e := by
  have f := base_deck he
  have v := f.duet.play.valid
  have big : 1 ≤ East.order e.θ := by unfold East.order; upar at v.tower
  have st := f.duet.union.studio
  have pass := East.passage he
  have xi : (zero e).xi = (show0 e).xi := congrArg Run.xi (Album.good he).base
  have u : (zero e).v = (show0 e).v := congrArg Run.v (Album.good he).base
  refine {
    valid := v
    cut := CutD.good he
    pics := Album.pictures he
    track := Album.track he
    setup := st.setup
    alloc := frame_allocated (Album.pictures he) (by rw [xi]; exact st.valid)
    init := by rw [ring, xi, u]; exact f.cues.muted
    origin := East.origin he
    periodic := fun p hp => (pass.passport p hp).mono fun a => a.periodic
    jets := ⟨_, big, pass.jets⟩
    nil := fun p hp z hz i w => (pass.nil p hp z hz i).mono fun g =>
      Ha.Setup.field_continuous (g w).1.iso big
    low := ?_
  }
  intro p hp s hs z hz
  have zone : Ev (z ∈ East.zone (show0 e).cap) := hz.mono fun hz => by
    obtain ⟨l, r⟩ := st.setup.supp (Or.inl hz)
    exact ⟨lt_trans (by norm_num) l, r.trans (lt_of_lt_of_le (by norm_num) st.radius.1)⟩
  have g := ((East.scope he).grad p hp s hs).low z zone
  simpa only [Arc.grad_map, jnorm_zero] using g.2

attribute [local instance] makeDoor

public theorem makeAPI : API where
  grace he := (threshold he).grace

end Door
end Stab.Laser
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Stab.Laser.Door.makeDoor SmoothBranching.Stab.Laser.Door.makeAPI

section
namespace Stab.Laser

open Ultra Set Cal Filter
open Port.Control.Base (show0)
open Optics Optics.Booth
open scoped Topology FastInstances Weyl.Fast

namespace Finale
open SmoothBranching.Extensions

section Performance

/-! ## Conditions at one station -/

variable [Port.Control.Base] [Booth] {e : Env}

abbrev run (e : Env) (a : Album e.θ) : Run e.θ :=
  a.run (show0 e).toRun

variable [Tracks]

/-- An undetuned column (using base rack). -/
structure Line (e : Env) (a d : Album e.θ) : Prop where
  hit (c : Cmd) (k : Hb.Knob → ℝ) (hk : ∀ i, i ∉ c.job.knobs → k i = 0) :
    (run e a).Hit c (d.band.tape, d.xi, k) d.band.song d.v
  detuning : (run e a).dtune (cmd e).rack d.band.u = 0

variable [Keys] [Keys.Index] [Cusp.Engine]

/-- Post-allocator-lock conditions with velocities at that point. -/
structure Showcase (e : Env) (a : Album e.θ) (vel : Cue e → Album e.θ) (power : ℝ) :
    Prop where
  prize : Prize (run e a).toTake (cmd e).rack power
  shielded : (run e a).Shielded
  union : (run e a).Union ⊤ e.θ.pitch
  muted : Door.ring e a = 0
  reach (y : V (Keys.o e)) : ∃ d, Line e a d ∧ Door.bell e d = y
  move (v : Cue e) : Line e a (vel v)
  silent (v : Cue e) : Door.bell e (vel v) = 0
  span {c : Cmd} : (run e a).Poised c → ∀ z : ℂ, ‖z‖ = 1 → (run e a).Sweeps z

section
variable [SiteCore] [SiteData]
variable {a : Album e.θ} {power : ℝ} {vel : Cue e → Album e.θ} {site : Site} {c : Cmd}
variable (photo : Portrait e (show0 e) (cmd e) a vel site c) (po : (run e a).Poised c)
include photo po

omit photo po [SiteCore] [SiteData] [Cusp.Engine] [Tracks] in
theorem read_bell {d : Album e.θ} {b : Meter → ℝ}
    (h : Door.bell e d = fun j => b (.alloc (Keys.okey e j)))
    {i : ℤ × ℕ} (hi : Meter.alloc i ∈ (run e a).board c) (k : Hb.Knob → ℝ) :
    (run e a).doutputs c d.band.u d.v d.xi k (.alloc i) = b (.alloc i) := by
  have hi' := (alloc_mem_board _ _ i).mp hi
  obtain ⟨j, hj⟩ := (Keys.okey e).surjective ⟨i, hi'⟩
  have hj' := congrFun h j
  unfold Door.bell at hj'
  rw [hj] at hj'
  exact hj'

omit [Keys.Index] [Cusp.Engine] in
/-- From the old to the tightened detuning rack. -/
theorem retune {u : Entry} {g : Song e.θ} {dv : Ground (EAlg.Ten ℝ)}
    (hh : (run e a).Hit c u g dv)
    (f : Code.Node → ℝ) (hf : (run e a).dtune (cmd e).rack g.u = fun i => f i.val) :
    (run e a).dtune c.rack g.u = fun i => f i.val := by
  funext j
  let i : (cmd e).rack.nodes := ⟨j, by
    change j.val ∈ (cmd e).job.c.nodes
    rw [← photo.job]
    exact j.2⟩
  exact (photo.transfer ((hh.clean_u po).of_le (by unfold MR.depth; omega)) hh.periodic_u
    i j rfl).symm.trans (congrFun hf i)

theorem Showcase.within (h : Showcase e a vel power) (b : Meter → ℝ) :
    ∃ u g dv, (run e a).Hit c u g dv ∧
      (run e a).dtune c.rack g.u = 0 ∧
      ∀ i ∈ (run e a).board c, (run e a).doutputs c g.u dv u.2.1 u.2.2 i = b i := by
  -- Shoot allocator outputs.
  obtain ⟨d, hd, hb⟩ := h.reach (fun j => b (.alloc (Keys.okey e j)))
  have h₁ := hd.hit c 0 (by intros; rfl)
  -- Shoot optical outputs within the allocator lock.
  let y := (run e a).doutputs c d.band.u d.v d.xi 0
  obtain ⟨v, k, hk, rank⟩ := photo.rank (b - y)
  have h₂ := (h.move v).hit c k hk
  refine ⟨_, _, _, h₁.add h₂ po, ?_, fun i hi => ?_⟩
  · rw [h₁.dtune_add h₂ po, retune photo po h₁ 0 hd.detuning,
      retune photo po h₂ 0 (h.move v).detuning]
    exact zero_add _
  · rw [h₁.doutputs_add h₂ po hi]
    change y i + (a.run (show0 e).toRun).doutputs c (vel v).band.u _ _ k i = b i
    by_cases ho : i ∈ board c.job ∅
    · rw [rank i ho, Pi.sub_apply, add_sub_cancel]
    cases i with
    | alloc j =>
      exact (congrArg₂ (· + ·) (read_bell hb hi 0)
        (read_bell (b := 0) (h.silent v) hi k)).trans (add_zero _)
    | pin => simp only [Run.board, pin_mem_board] at hi ho; exact (ho hi).elim
    | row r => simp only [Run.board, row_mem_board] at hi ho; exact (ho hi).elim

theorem Showcase.joint (h : Showcase e a vel power) : (run e a).Joint c := by
  classical
  intro d b
  -- First shoot detuning outputs.
  let f (i : Code.Node) := if hi : i ∈ c.job.c.nodes then d ⟨i, hi⟩ else 0
  obtain ⟨p, g, tape, loop, hf⟩ := h.prize.detune (fun i => f i)
  obtain ⟨dv, h₁⟩ := po.loop_hit tape loop
  let y := (run e a).doutputs c g.u dv 0 0
  obtain ⟨_, _, _, h₂, hd, hb⟩ := h.within photo po (b - y)
  refine ⟨_, _, _, h₁.add h₂ po, ?_, fun i hi => ?_⟩
  · rw [h₁.dtune_add h₂ po, hd, add_zero, retune photo po h₁ f hf]
    exact funext fun i => dite_eq_left i.2
  · rw [h₁.doutputs_add h₂ po hi, hb i hi, Pi.sub_apply]
    exact add_sub_cancel (y i) _

omit po

/-- An actual console, still to be given access. -/
structure Mounted (e : Env) (f : Cyl.Fabric) (power : ℝ) (s : Console e.θ) : Prop where
  fabric : s.site.g = f
  p : s.site.p = (show0 e).site.p
  latch : Latch e true s
  built : Page.Built e.θ s.tape
  stable : power = 1 → s.Stable

def fabric (e : Env) (a : Album e.θ) :=
  Ha.plant (show0 e).site.g (show0 e).u (show0 e).v a.band.u a.v

theorem Showcase.mount [ActAPI] (h : Showcase e a vel power) (hk : (show0 e).k = 0) :
    ∃ s, Mounted e (fabric e a) power s := by
  let s : Console e.θ := ⟨⟨run e a, site⟩, c⟩
  have deck : Decking e true s.toShow :=
    ⟨⟨photo.story, h.prize.on, h.union, h.shielded⟩,
     ⟨hk, h.muted, photo.hem, photo.witness, photo.marks⟩⟩
  have po := deck.poised photo.keyed
  exact ⟨s, photo.g, photo.p,
    ⟨deck, photo.keyed, ⟨h.prize.circle, h.joint photo po, h.span po⟩⟩,
    h.prize.tape, h.prize.stable⟩

end

/-! ## Twisted rank

At each unit twist we will have one column per allocator output.
On sustained columns the complex-linear readout (`notes`) is computed
just by reading two real probes on each cell.
-/

def tone (e : Env) (d : Cx (Album e.θ)) (j : Keys.onodes e) : ℂ :=
  ⟨Door.ring e (d 1) j.val.1 j.val.2, Door.ring e (d (-Complex.I)) j.val.1 j.val.2⟩

abbrev Lasts (e : Env) (a : Album e.θ) (z : ℂ) (d : Cx (Album e.θ)) : Prop :=
  (run e a).Sustained z (Cx.map (Band.tape.comp Album.band) d)
    (Band.wind z (Cx.map Album.band d)) (Cx.map Album.v d) (Cx.map Album.xi d)

section
variable {a : Album e.θ} {z : ℂ} {c : Cmd} (po : (run e a).Poised c)
include po
omit [Keys] [Booth] [Keys.Index] [Cusp.Engine]

theorem tone_eq {d : Cx (Album e.θ)} (h : Lasts e a z d) :
    tone e d =
      (run e a).notes (Keys.onodes e) (Cx.map Album.v d, Cx.map Album.xi d) := by
  funext j
  let x := (run e a).notes (Keys.onodes e) (Cx.map Album.v d, Cx.map Album.xi d) j
  have hv (w : ℂ) : Door.ring e (d w) j.val.1 j.val.2 = (w * x).re :=
    h.playsOut po w _ j.2
  change tone e d j = x
  rw [tone, hv, hv]
  simp

theorem sweeps (hz : ‖z‖ = 1) {d : Keys.onodes e → Cx (Album e.θ)}
    (h : ∀ i, Lasts e a z (d i)) {r : ℂ}
    (hl : Run.Loud (fun i => r • tone e (d i))) :
    (run e a).Sweeps z := by
  intro b
  have hs := Run.sweep_of_loud po hz (C := Keys.onodes e) rfl
    (fun i => (h i).smul po r)
  simp only [← Prod.smul_mk, map_smul, ← tone_eq po (h _)] at hs
  obtain ⟨_, _, hs, hb⟩ := hs hl b
  exact ⟨_, _, _, _, hs, hb⟩

end

omit [Port.Control.Base] [Booth] [Tracks] [Keys] [Keys.Index] [Cusp.Engine] in
theorem nearComplex {x : ℂ} {y : Hy ℂ} (hr : y.re - pulse.σ * x.re ≺ pulse.σ)
    (hi : y.im - pulse.σ * x.im ≺ pulse.σ) :
    Near (𝓝 x) ((pulse.σ⁻¹ : ℝ) * y) := by
  have go {x : ℝ} {y : Hy ℝ} (h : y - pulse.σ * x ≺ pulse.σ) :
      Near (𝓝 x) (pulse.σ⁻¹ * y) := by
    refine tendsto_sub_nhds_zero_iff.mp
      (h.little.littleO.tendsto_div_nhds_zero.congr' ?_)
    filter_upwards [pulse.σ_pos] with _ hσ
    field_simp
  let z : Hy ℂ := (pulse.σ⁻¹ : ℝ) * y
  have zr : Near (𝓝 x.re) z.re := by simpa [z] using go hr
  have zi : Near (𝓝 x.im) z.im := by simpa [z] using go hi
  simpa only [Near, Complex.re_add_im] using zr.ofReal.add (zi.ofReal.mul_const Complex.I)

variable [Album.Base] [CutD] [FixM] [Next.East] [Door]

omit [Tracks] [Cusp.Engine] in
theorem loud (g : Door.Grace e)
    (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) :
    Ev (Run.Loud (fun i => ((pulse.σ⁻¹ : ℝ) : ℂ) •
      tone e ((Door.arc e).nil p z ((Keys.okey e).symm i)))) := by
  apply Run.Loud.of_near
  rintro i
  obtain ⟨i, rfl⟩ := (Keys.okey e).surjective i
  apply tendsto_pi_nhds.mpr
  rintro j
  obtain ⟨j, rfl⟩ := (Keys.okey e).surjective j
  simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Equiv.apply_eq_iff_eq]
  apply nearComplex
  · simpa only [tone, Door.bell, apply_ite Complex.re, Complex.one_re, Complex.zero_re]
      using g.nil p hp z hz i j 1
  · simpa only [tone, Door.bell, apply_ite Complex.im, Complex.one_im, Complex.zero_im,
      Complex.neg_re, Complex.I_re, neg_zero] using g.nil p hp z hz i j (-Complex.I)

/-! ## Delivery on the arc -/

variable [Piano] [SiteCore] [SiteData]

structure Season (e : Env) : Prop where
  base : Decking e false (show0 e)
  start : SiteGood e false (show0 e).site
  same : run e (Album.Base.zero e) = (show0 e).toRun
  alloc : Allocated e (Door.frame e)
  fixed : Fixed (show0 e).toTake ((Piano.arc e).pre (CutD.tilt e)) (FixM.arc e) 4.5
  gold : FixM.Gold e
  pass : Next.Passage (show0 e).toRun (Door.frame e) 4
  moon (p : Hy (Cue e)) (hp : Ev (‖p‖ < 4)) : Solar.Moonlit e ((Door.frame e).fn p)
  grace : Door.Grace e

namespace Season

variable (s : Season e)
include s

theorem valid : e.θ.Valid := s.base.duet.play.valid

theorem eastward {w : Run e.θ} {d : Album e.θ} (h : Next.Route w d) :
    w.Eastward d.band.u d.v d.xi := by
  have v := s.valid
  obtain ⟨r, hr⟩ := h.iso
  have o : e.θ.xt / 20 ≤ Next.East.order e.θ := by
    unfold Next.East.order Turf.xt Turf.pitch Turf.sound Turf.cash
    upar at v.tower
  exact ⟨⟨r, Ground.Iso_of_le hr o⟩, h.per, h.canon, h.variation⟩

theorem union {a : Album e.θ} (h : Next.Passport (run e a)) :
    (run e a).Union ⊤ e.θ.pitch :=
  let ⟨r, hr⟩ := h.iso
  ⟨s.base.duet.union.cipher, h.studio, h.pairing, h.periodic, h.canon,
    ⟨r, Ground.Iso_of_le hr (Nat.le_add_right _ _)⟩, h.per⟩

theorem line (q : Hy (Cue e)) (hq : Ev (‖q‖ < 4)) :
    Ev (∀ v, Line e ((Door.frame e).fn q) ((Door.frame e).vel q v)) := by
  have hq' := hq.mono fun h => lt_trans h (by norm_num : (4:ℝ) < 4.5)
  filter_upwards [s.alloc.vel, s.gold.vel q hq', s.pass.vel q hq, s.fixed.loop q hq']
    with _ a g p l v
  exact ⟨fun _ _ k => ⟨(g v).1, a q v, k, l v, (p v).2, s.eastward (p v).1⟩, (g v).2⟩

theorem lasts (q : Hy (Cue e)) (hq : Ev (‖q‖ < 4))
    (z : Hy ℂ) (hz : Ev (‖z‖ = 1)) (i : OKey e) :
    Ev (Lasts e ((Door.frame e).fn q) z ((Door.frame e).nil q z i)) := by
  have hq' := hq.mono fun h => lt_trans h (by norm_num : (4:ℝ) < 4.5)
  filter_upwards [s.alloc.nil q z hz i, s.gold.nil q hq' z hz i,
    s.pass.nil q hq z hz i, s.fixed.wind q hq' z hz i] with _ a g p w
  exact ⟨g, a, w, fun v => (p v).2, fun v => s.eastward (p v).1⟩

theorem twisted (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) :
    Ev (∀ z : ℂ, ‖z‖ = 1 → ∀ c,
      (run e ((Door.arc e).fn p)).Poised c → (run e ((Door.arc e).fn p)).Sweeps z) := by
  refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
  have sust : Ev (∀ i, Lasts e ((Door.arc e).fn p) z ((Door.arc e).nil p z i)) :=
    eventually_all.mpr (s.lasts _ (s.grace.map.lt p hp) z hz)
  filter_upwards [loud s.grace p hp z hz, sust, hz] with _ hl hs hz c po
  exact sweeps po hz (fun i => hs _) hl

theorem showcase (p : Hy (Cue e)) (hp : Ev (‖p‖ < 3)) :
    Ev (Showcase e ((Door.arc e).fn p) ((Door.arc e).vel p) p.1) := by
  let q : Hy (Cue e) := (Door.tilt e).fn p
  have hq : Ev (‖q‖ < 4) := s.grace.map.lt p hp
  have hq' := hq.mono fun h => lt_trans h (by norm_num : (4:ℝ) < 4.5)
  have m := s.moon q hq
  filter_upwards [s.gold.prize q hq', s.pass.passport q hq, m.armorE, m.armorI,
    s.grace.mute p hp, s.grace.silent p hp, s.grace.surj p hp, s.line q hq,
    s.twisted p hp, s.grace.map.power, hp] with _ prize pass east west mute silent surj
    line span pow hp
  rw [← pow p (by simpa using hp)]
  exact {
    prize := prize
    shielded := ⟨west mute, east⟩
    union := s.union pass
    muted := mute
    reach := fun y => let ⟨v, hv⟩ := surj y; ⟨_, line v, hv⟩
    move := fun _ => line _
    silent := silent
    span := fun po z hz => span z hz _ po }

end Season

end Performance

/-! ## Back to ordinary arcs -/

variable [Keys] [Port.Control.Base] [SiteCore] [SiteData] {e : Env}

def disk (e : Env) : Set (Cue e) := Metric.ball 0 2

omit [Port.Control.Base] [SiteCore] [SiteData] in
theorem zero_mem : (0 : Cue e) ∈ disk e := Metric.mem_ball_self (by norm_num)

theorem roll
    (base : Story e false (show0 e))
    {a : Cue e → Album e.θ} {d : Cue e → Cue e → Album e.θ}
    (ha : run e (a 0) = (show0 e).toRun)
    (u : Jets (Ground.Iso (e.θ.sound - 1000) univ) (disk e)
      (fun p => (a p).band.u) (fun p v => (d p v).band.u))
    (v : Jets (Ground.Iso (Next.East.order e.θ) univ) (disk e)
      (fun p => (a p).v) (fun p w => (d p w).v)) :
    fabric e (a 0) = (show0 e).site.g ∧
      ∀ p ∈ disk e, TendsCOn e.zone.U (𝓝[disk e] p) (fun q => fabric e (a q))
        (fabric e (a p)) Cyl.X := by
  have eu : (a 0).band.u = (show0 e).u := congrArg (fun r => r.u) ha
  have ev : (a 0).v = (show0 e).v := congrArg Run.v ha
  constructor
  · rw [fabric, eu, ev, Ha.plant_self]
  intro p hp
  let n := e.zone.U
  have hv : e.θ.Valid := base.legit.farm.turf
  have hd : n ≤ e.θ.display := by
    change 100 * e.θ.M ≤ e.θ.S / _ / _
    upar at hv.tower
  have low : n + 1 ≤ e.θ.sound - 1000 ∧ n + 1 ≤ Next.East.order e.θ := by
    change 100 * e.θ.M + 1 ≤ _ ∧ 100 * e.θ.M + 1 ≤ _
    unfold Next.East.order Turf.pitch Turf.sound Turf.cash
    upar at hv.tower
  have cont (q : Hy (Cue e)) (hq : Near (𝓝 p) q) :
      TendsCOn n uf (fun _ => fabric e (a q)) (fabric e (a p)) Cyl.X := by
    unfold fabric
    rw [← eu, ← ev]
    refine Ha.tendsCOn_plant (WithTop.coe_le_coe.mpr le_top) (fun x hx => ?_)
      (u.approach_iso zero_mem low.1 tendsto_const_nhds)
      (v.approach_iso zero_mem low.2 tendsto_const_nhds)
      (u.approach_iso hp low.1 hq)
      (v.approach_iso hp low.2 hq)
    exact ((base.display.contDiffAt hx).of_le (by exact_mod_cast hd)).tendsCAt
  intro x hx
  exact TendsCAt.of_near (cont p tendsto_const_nhds x hx).contDiffAt
    (fun q hq => cont q (hq.tendsto.mono_right nhdsWithin_le_nhds) x hx)

variable [Tracks] [Cusp.Engine]

structure Walk (e : Env) (f : Cue e → Cyl.Fabric) : Prop where
  origin : f 0 = (show0 e).site.g
  cont (p : Cue e) (hp : p ∈ disk e) :
    TendsCOn e.zone.U (𝓝[disk e] p) f (f p) Cyl.X
  mount (p : Cue e) (hp : p ∈ disk e) : ∃ s, Mounted e (f p) p.1 s

theorem Season.walk [ActAPI] [Booth] [Keys.Index] [Album.Base] [CutD] [FixM] [Piano]
    [Next.East] [Door] [Requested] [ShutterAPI]
    (s : Season e) (he : Requested.valid e) :
    ∃ f, Walk e f := by
  obtain ⟨t, ht, photo⟩ := ShutterAPI.shoot he
  let a := (Door.arc e).pre t
  have hm : Ev (∀ p ∈ disk e, ∃ r, Mounted e (fabric e (a.fn p)) p.1 r) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ?_
    have hp' : Ev (‖p‖ < 2) := hp.mono fun h => by simpa [disk] using h
    filter_upwards [photo p hp', s.showcase _ (ht.lt p hp'), ht.power, hp]
      with _ photo showcase pow hp
    obtain ⟨_, _, h⟩ := photo
    rw [← pow p hp]
    exact showcase.mount h s.base.cues.k
  have origin : Ev (run e (a.fn 0) = (show0 e).toRun) := by
    filter_upwards [s.grace.origin, ht.origin] with _ h g
    change run e ((Door.arc e).fn (t.fn 0)) = _
    rw [g, h]
    exact s.same
  have g := s.grace.map.comp ht
  have g' : ((Door.tilt e).comp t).Good 2 4.5 :=
    (Tilt.Good.id (by norm_num : (4:ℝ) ≤ 4.5)).comp g
  have ju := (s.fixed.pre g').u_jets
  have jv := (s.pass.pre g).jets
  obtain ⟨i, hm, origin, ju, jv⟩ := (hm.and (origin.and (ju.and jv))).exists
  let : UIdx := i
  have h := roll s.base.duet.story (a := a.fn) (d := a.vel) origin ju jv
  exact ⟨_, h.1, h.2, hm⟩

/-- Along this ordinary arc we have the required qualification. Thus access transports.
At full power, take also the shrinking stability conclusion. -/
theorem Walk.finish [SiteBridge] [SiteIntro] [AccessAPI] [SightAPI] [Stab.Stage] [StoryAPI]
    [LatchAPI] {f : Cue e → Cyl.Fabric}
    (w : Walk e f) (start : SiteGood e false (show0 e).site) :
    ∃ s, Rendered e true s ∧ s.Stable := by
  have post (p : Cue e) (hp : p ∈ disk e) :
      Cal.Stage e.zone (show0 e).site.p (f p) ∧ Qualified e.zone (show0 e).site.p (f p) := by
    obtain ⟨_, h⟩ := w.mount p hp
    obtain ⟨d, r⟩ := h.latch.gain
    rw [← h.p, ← h.fabric]
    exact ⟨d.stage, r⟩
  let endpt : Cue e := (1, 0)
  have hp : endpt ∈ disk e := by norm_num [disk, endpt, Prod.norm_def]
  have hx := qualifiedAccess_constant start.header.farm.proper e.farm.anchor
    (convex_ball _ _).isPreconnected (fun p hp => (post p hp).1)
    (fun p hp => (post p hp).2) w.cont zero_mem hp
  obtain ⟨s, h⟩ := w.mount _ hp
  have access : QualifiedAccess e.zone e.farm.anchor s.site.p s.site.g := by
    rw [h.p, h.fabric]
    exact hx.mp (by rw [w.origin]; exact start.heart.access)
  obtain ⟨dwell, rank⟩ := h.latch.gain
  have fit : Fitted e true s :=
    ⟨h.latch, .of_marks h.latch.deck.duet.story.posture
      (.of_access dwell rank access) h.latch.deck.cues.marks⟩
  exact ⟨_, fit.bare.rendered h.built, h.stable rfl⟩

open Ray.Layout

public theorem makeFinish
    [SiteBridge] [SiteIntro] [AccessAPI] [SightAPI] [ActAPI]
    [Stab.Stage] [StoryAPI] [LatchAPI]
    [Booth] [Keys.Index] [Ray.Layout] [Suit]
    [Album.Base] [Piano] [CutD] [FixM] [Next.East] [Door]
    [Requested] [Port.Control.RenderBaseAPI] [Album.Media] [Album.Film]
    [FixM.API] [FixM.Crown] [Next.East.API] [Solar.Night] [Door.API] [ShutterAPI] :
    Finish where
  stable {e} he := by
    have deck := base_deck he
    have same := (Album.good he).base
    have season : Season e :=
      { base := deck
        start := (Port.Control.RenderBaseAPI.rendered he).bare.good
        same := same
        alloc := Door.frame_allocated (Album.pictures he) (by
          have xi : (Album.Base.zero e).xi = (show0 e).xi := congrArg Run.xi same
          rw [xi]
          exact deck.duet.union.studio.valid)
        fixed := FixM.fixed he
        gold := FixM.gold he
        pass := Next.East.passage he
        moon := Solar.Night.east he
        grace := Door.grace he }
    obtain ⟨_, walk⟩ := season.walk he
    exact walk.finish season.start

end Finale
end Stab.Laser
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stab.Laser.Finale.makeFinish

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
