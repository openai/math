module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail.Splice
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fix
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Album.Film
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Weld.Weld
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBConvert
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Extension
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserHousing
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail

open scoped Names

open_stabilization_methods

/-!
# Passage to the expanding chamber

Here we implement `East` and `East.API`. This has two steps.

## Messages from the first continuation

We will run a second exterior stage to extend the arc into the
expanding chamber. Here we record the data available for starting it,
building on `Landing` (first stage, in shrinking chamber).

* Context: `Pilot`.
* The field to extend: `sent`, with variations. This is **after**
  correction of the periodic solution (invoking `FixM`), not the
  original exterior-stage solution. It satisfies exact equations and
  periodicity (twisted for some variations).
* Comparison: on the annulus `strait`, the field matches that first
  exterior-stage solution (at reparametrized argument), up to
  negligible errors through high orders. Same for the variations.
  The field remains close to the base, with power savings at low order.
* Geometry in the overlap, including compatibility for transfer of
  WKB waves (`Weld.Crossing`).
* Preparation of the second stage: intake of the actual corrected
  field, switched; continuation vessel `galleon`.

## Second continuation

Take a galleon and run it. This is our second exterior
stage. The data are now exact on the initial side, so the collar
residuals forcing the equation are zero, and we get the expanding
member of the solution pair (likewise for variations). We also
canonicalize on the expanding side.

The verification will be ordinary (not ultraproduct) on much of the
route. Note some changes of procedure:
* From the expanding deck we work initially with the clipped equation.
  We only pass to the orthodox one after projecting and extending the
  equations to the closed domain.
* We start with the match of the solutions on the thinner rim and
  invoke `Coupling` to obtain it at full width; this uses the trail
  systems, here with trail terms zero.

Results: `makeEast`, `provideEast`.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

section
open SmoothBranching.Extensions

open Ray.Layout
open Port.Control.Base (show0)
open Wizard Deck Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior _root_.Filter SmoothBranching.World

def strait : Set Sp := {x | rad (sp x) ∈ Ioo 0.122 0.133}

theorem open_strait : IsOpen strait :=
  isOpen_Ioo.preimage (continuous_rad.comp continuous_sp)

def straitE : Set Sp := {x | radF (sp x) ∈ Ioo 0.122 0.133}

theorem switch_strait : MapsTo switchF straitE strait := by
  intro x hx
  have belt : OnBelt (radF (sp x)) :=
    ⟨lt_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩
  change rad (sp (switchF x)) ∈ Ioo 0.122 0.133
  rw [rad_switchF belt]
  exact hx

theorem ship (u : State) (x) :
    (across u).uncurry x = pass x (u.uncurry (switchF x)) := by
  simp [uncurry_apply, across]

theorem ship_velocity (u v : State) (x) :
    (dAcross u v).uncurry x =
      fderiv ℝ (pass x) (u.uncurry (switchF x)) (v.uncurry (switchF x)) := by
  simp [uncurry_apply, dAcross]

theorem ki_strait : strait ⊆ sp ⁻¹' ki := fun _ hx => hx.2.le

theorem larger [Keys] {e : Cal.Env} {p : Hy (Cue e)} (hp : CueIn 4 p) :
    CueIn 4.5 p := smaller (by norm_num) hp

/-- Exact shrinking-side data needed by the overlap argument. -/
structure Comes (i : Setup) (P : ℝ) (u : State) : Prop where
  iso : (Iso 100 univ).mem u
  periodic : Function.Periodic u P
  good (t x) (hx : x ∈ ki) : Reduced.Good (u t x)
  eqn (t x) (hx : x ∈ ki) : i.shrink.F u t x = 0

structure Along (i : Setup) (u du : State) : Prop where
  iso : (Iso 100 univ).mem du
  eqn (t x) (hx : x ∈ ki) : i.shrink.dF u du t x = 0

theorem lower_iso {n k : ℕ} (le : n ≤ k) {u : State} (hu : (Iso k univ).mem u) :
    (Iso n univ).mem u :=
  let ⟨_, ha⟩ := hu; ⟨_, Iso_of_le ha le⟩

theorem u_shift {θ : Turf} {P : ℝ} {s s' : Song θ}
    (he : Song.shift P 1 s = s') (t) : s.u (t+P) = s'.u t := by
  subst s'
  change _ = s.u (t + ((1:ℤ):ℝ) * P)
  rw [Int.cast_one, one_mul]

theorem iso_jb {n k : ℕ} (le : n+1 ≤ k) {u : State} (hu : (Iso k univ).mem u) :
    JB univ n 1 u.uncurry :=
  let ⟨M, hM⟩ := lower_iso le hu
  JB.of_iso ⟨M, .of_forall hM, Budget.bound_base.mpr (.const M)⟩

theorem iso_cd {n k : ℕ} (le : n+1 ≤ k) {u : State} (hu : (Iso k univ).mem u) :
    ContDiff ℝ n u.uncurry :=
  let ⟨_, hc⟩ := (iso_jb le hu).cd.exists
  contDiff_iff_contDiffAt.mpr fun _ => hc _ trivial

theorem pale {f : Hy TenField} {b} {n} {U : Set Sp}
    (hc : Ev (ContDiff ℝ (n : ℕ) f))
    (hf : ∀ x : Hy Sp, Ev (x ∈ U) → jnorm n f x ≺[b] 1) :
    ∃ B : Hy ℝ, B ≺[b] 1 ∧ JB (closure U) n B f := by
  obtain ⟨B, hB, _, bound⟩ := b.uniform_little (· ∈ U) (jnorm n f)
    (fun _ => 1) (fun x hx => (hf x hx).little)
  refine ⟨B, hB, fun x hx => ⟨hc.mono (·.contDiffAt), Budget.bound_base.mpr ?_⟩⟩
  refine Bound.of_le (.of_forall (jnorm_nonneg ..)) ?_
  filter_upwards [bound, hc, hx] with _ bound hc hx
  refine (isClosed_le hc.continuous_jnorm continuous_const).closure_subset_iff.mpr ?_ hx
  intro y hy
  have h := bound y hy
  rw [abs_one, mul_one] at h
  exact (le_abs_self _).trans h

section

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]
  [Procedure] [West] [Tracks] [Piano] [CutD] [FixM]

structure Pilot (e : Cal.Env) : Prop extends Landing e where
  union : (show0 e).Union ⊤ e.θ.pitch
  identify : West.arc e = ashore e
  piano : Piano.Good e
  pictures : Album.Pictures e
  incline : (CutD.tilt e).Good 5 5.3
  origin : Ev ((FixM.arc e).fn 0 = (Album.Base.zero e).band)
  fixed : Fixed (show0 e).toTake ((Piano.arc e).pre (CutD.tilt e)) (FixM.arc e) 4.5

theorem pilot [Requested] [LandingAPI] [Piano.API] [Album.Film] [FixM.API]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [Port.Control.RenderBaseAPI] [StoryAPI] [LatchAPI]
    {e : Cal.Env} (he : Requested.valid e) : Pilot e where
  toLanding := LandingAPI.landed he
  union := (Port.Control.RenderBaseAPI.rendered he).bare.deck.duet.union
  identify := LandingAPI.identify _
  piano := Piano.good he
  pictures := Album.pictures he
  incline := FixM.API.tilt he
  origin := FixM.origin he
  fixed := FixM.fixed he

def sent (e : Cal.Env) := (FixM.arc e).map Band.u

namespace Pilot
open scoped SmoothBranching.Ultra.UPar

variable {e : Cal.Env} (h : Pilot e)
include h

theorem tilt : (CutD.tilt e).Good 4 5.4 :=
  have sub : disc e 4 ⊆ disc e 5 := Metric.ball_subset_ball (by norm_num)
  ⟨h.incline.jets.mono (·.mono sub),
    h.incline.maps.mono (·.mono sub (Metric.ball_subset_ball (by norm_num))),
    h.incline.origin, h.incline.power.mono (fun a _ hp => a _ (sub hp)),
    fun _ _ hp => h.incline.safe _ _ (smaller (by norm_num) hp)⟩

theorem tilted {p : Hy (Cue e)} (hp : CueIn 4 p) :
    CueIn 6 ((CutD.tilt e).fn p) :=
  smaller (by norm_num) (h.tilt.lt _ hp)

theorem expand : Expanding (show0 e).toRun (east e) :=
  h.wizard.expanding

theorem reserve : East.reserve e.θ + 2000 ≤ e.θ.sound := by
  have bound : (3 * e.θ.L + 2000) * 1000 ≤ e.θ.S := by upar at h.valid.tower
  have pay : 3 * e.θ.L + 2000 ≤ e.θ.cash := (Nat.le_div_iff_mul_le (by decide)).2 bound
  have enough : e.θ.cash ≤ e.θ.sound := by unfold Turf.cash Turf.sound; omega
  unfold East.reserve Turf.pitch
  rw [add_assoc]
  exact (Nat.add_le_add_left pay _).trans_eq (Nat.sub_add_cancel enough)

theorem later : East.order e.θ + 100 ≤ keepLevel (East.reserve e.θ) := by
  unfold keepLevel East.reserve East.order W
  upar at h.valid.tower

theorem reaches : 100 ≤ East.order e.θ := by
  unfold East.order
  upar at h.valid.tower

theorem weld_sound : West.target e.θ + 1 ≤ e.θ.sound - 1000 :=
  Nat.le_sub_of_add_le <| calc
    _ ≤ fathom e + 1 := by unfold fathom; have := fuel_le (West.target e.θ); omega
    _ ≤ _ := h.through_sound

theorem weld_one : 1 ≤ West.target e.θ := h.run.high

theorem sound : 100 ≤ e.θ.sound :=
  (le_trans (by omega) h.reserve)

/-! ## Crossing -/

theorem in_zone : strait ⊆ West.zone (Fill.rim e) := by
  intro x hx
  have hh : 2 < (Fill.rim e).f x :=
    lt_of_not_ge fun hlow => (h.grown.small x hlow).not_ge hx.1.le
  exact ⟨hx.2, lt_trans (by norm_num) hh⟩

theorem in_west : strait ⊆ (west e).active :=
  h.in_zone.trans h.zone_active

theorem ref_strait : EqOn (west e).u.uncurry (show0 e).u.uncurry strait :=
  h.base_zone.mono h.in_zone

theorem strait_apron : closure (east e).apron ⊆ straitE :=
  fun _ hx => (h.expand.apron _ hx).1

theorem strait_collar : (east e).collar ⊆ straitE :=
  (swathe _).trans (subset_closure.trans h.strait_apron)

theorem radius_open {x} (hx : x ∈ (east e).collar) :
    radF (sp x) ∈ Ioo 0.123 0.133 :=
  ⟨((show (east e).active ⊆ East.zone (show0 e).cap from h.expand.zone.subset) hx.1).1,
    (h.strait_collar hx).2⟩

theorem radius_closed {x} (hx : x ∈ (east e).collar) :
    radF (sp x) ∈ Icc 0.123 0.133 :=
  Ioo_subset_Icc_self (h.radius_open hx)

theorem inner_radius {x} (hx : x ∈ (east e).collar) :
    radF (sp x) ∈ Ico 0.114 0.134 :=
  let ⟨ha,hb⟩ := h.radius_open hx
  ⟨le_trans (by norm_num) ha.le, hb.trans (by norm_num)⟩

theorem east_ref :
    EqOn (east e).u.uncurry (across (show0 e).u).uncurry (east e).collar :=
  fun _ hx =>
    (h.expand.reference hx.1).trans (h.union.pairing.rim _ _ (h.radius_closed hx))

theorem crossing :
    Weld.Crossing (west e) (east e) (West.target e.θ) (fuel (East.target e.θ)) where
  west := ⟨_, _, h.firm, by have := h.weld_one; unfold fuel W; omega⟩
  east := ⟨_, _, h.expand.equipped.2⟩
  levels := by
    unfold fuel W East.target West.target
    upar at h.valid.tower
  radius _ := h.radius_open
  goes _ hx := h.in_west (switch_strait (h.strait_collar hx))
  period := h.expand.period.trans h.shrink.period.symm
  width _ hx := (h.wizard.sky.compat _ (h.inner_radius hx)).1
  phase _ hx := (h.wizard.sky.compat _ (h.inner_radius hx)).2
  shrinking := h.shrink.rate
  expanding := h.expand.rate
  compatible := by
    rw [h.expand.setup]
    unfold Ha.Compatible
    rw [h.shrink.localS]
    exact h.union.cipher.compatible
  quiet := h.shrink.locus
  sliced x hx := by
    have ha := closure_mono (swathe _) hx
    unfold switched
    rw [h.ref_strait (switch_strait (h.strait_apron ha))]
    exact (h.expand.apron _ ha).2
  reference := by
    intro x hx
    rw [h.east_ref hx, ship, ship, h.ref_strait (switch_strait (h.strait_collar hx))]

theorem clear_clean :
    Ev ((east e).active ∩ East.clean e ⊆
      (east e).beam.clear (2 * fuel (East.target e.θ)) pulse.K) := by
  have lo := (show 10^9 ≤ 100 * W by decide).trans h.expand.equipped.2.large
  have hi := (Nat.le_add_right _ 3).trans h.crossing.levels
  obtain ⟨B, hb⟩ := eventually_atTop.mp (h.wizard.sky.gap lo hi)
  filter_upwards [pulse.huge.const_lt B] with _ hK x hx
  have ha : x ∈ East.zone (show0 e).cap := h.expand.zone ▸ hx.1
  refine or_iff_not_imp_left.mpr fun hn => lt_of_not_ge fun hu => ?_
  exact (hb _ hK.le x (le_trans (by norm_num) ha.1.le) (not_lt.mp hn) hu).not_gt hx.2

theorem lap_strait : Weld.lap (east e) ⊆ strait := by
  intro x hx
  exact switchF_switchI hx.1 ▸ switch_strait (h.strait_collar hx.2)

theorem link (a : Hy (Album e.θ))
    (ha : Ev ((show0 e).Eastward a.band.u a.v a.xi))
    (hc : (west e).Column (fuel (West.target e.θ)) (westCol (wand e) a)) :
    Weld.Link (west e) (east e) (West.target e.θ) (westCol (wand e) a) (eastCol a) where
  bound := hc.bound.lower (fuel_le _)
  col := by
    filter_upwards [ha] with _ he x hx
    have eq : a.v.uncurry x = (dAcross (show0 e).u a.band.u).uncurry x :=
      he.variation.rim _ _ (h.radius_closed hx)
    have hi := switch_strait (h.strait_collar hx)
    change a.v.uncurry x = (dAcross _ (wand e a)).uncurry x
    rw [eq, ship_velocity, ship_velocity, h.ref_strait hi, h.shrink.column a (h.in_zone hi)]

/-! ## The corrected field -/

variable {p : Hy (Cue e)} {s : Lance e}

theorem start : Ev ((sent e).fn 0 = (show0 e).u) :=
  h.origin.mono fun he => (congrArg Band.u he).trans h.base

theorem sent_poly (hp : CueIn 4 p) :
    (sent e).fn p ≲g[pulse.poly, Iso e.θ.sound univ] 1 :=
  (h.fixed.base p (larger hp)).poly

theorem lance_poly (hp : CueIn 4 p) (hs : s.Fair) :
    hit (sent e) p s ≲g[pulse.poly, Iso e.θ.sound univ] 1 := by
  cases s with
  | tangent v => exact (h.fixed.vel p (larger hp) v hs).poly
  | nil z i w => exact (h.fixed.nil p (larger hp) z hs.1 i w hs.2).poly

theorem comes (hp : CueIn 4 p) :
    Ev (Comes (show0 e).setup (show0 e).P ((sent e).fn p)) := by
  filter_upwards [h.fixed.on p (larger hp)] with _ ho
  refine ⟨lower_iso h.sound ho.sound, ho.periodic.u, ho.studio.good, ?_⟩
  intro t x hx
  have eq := ho.eqn t hx
  rw [h.take_F, h.on.shrink] at eq
  exact eq

theorem spin (hp : CueIn 4 p) (hs : s.Safe) :
    Ev (∀ t, hit (sent e) p s (t + (show0 e).P) =
      hit (sent e) p (spinBy .west s) t) := by
  cases s with
  | tangent v =>
    exact (h.fixed.loop p (larger hp)).mono fun hl => u_shift (hl v).2.1
  | nil z i w =>
    filter_upwards [h.fixed.wind p (larger hp) z hs i] with _ hw
    exact u_shift (congrArg (fun a : Cx (Song e.θ) => a w) hw.2.1)

theorem joints :
    Ev (Jets (Iso (e.θ.sound - 1000) univ) (disc e 4) (sent e).fn (sent e).vel) :=
  h.fixed.u_jets.mono (·.mono (Metric.ball_subset_ball (by norm_num)))

theorem iso_lance (hp : CueIn 4 p) (hs : s.Safe) :
    Ev ((Iso 100 univ).mem (hit (sent e) p s)) := by
  cases s with
  | tangent v =>
    filter_upwards [h.joints, in_disc.mpr hp] with _ j hp
    exact lower_iso (by have := h.reserve; omega) (j.mem' _ hp v)
  | nil z i w =>
    have fair : Lance.Fair (.nil z i (unit w)) := ⟨hs, unit_ok _⟩
    filter_upwards [(h.lance_poly hp fair).mem] with _ hw
    let L := ((sent e).nil p z i).toLinear
    change (Iso 100 univ).mem (L w)
    rw [← unit_id w, map_smul]
    exact Iso_valid.smul_mem _ (lower_iso h.sound hw)

section

variable [LawAPI]

private theorem along_song {b : Band e.θ} {a : Song e.θ}
    (hb : (b.take (show0 e).toTake).On)
    (play : (b.take (show0 e).toTake).Plays a)
    (zero : a.force = 0)
    (iso : (Iso 100 univ).mem a.u) :
    Along (show0 e).setup b.u a.u := by
  refine ⟨iso, fun t x hx => ?_⟩
  have eq := (play.1.tune hb.toBasic).eqn t trivial hx
  rw [zero] at eq
  change (b.take (show0 e).toTake).dF _ _ _ = 0 at eq
  rw [h.take_dF, h.on.shrink] at eq
  exact eq

theorem along (hp : CueIn 4 p) (hs : s.Safe) :
    Ev (Along (show0 e).setup ((sent e).fn p) (hit (sent e) p s)) := by
  have ho := h.fixed.on p (larger hp)
  have hi := h.iso_lance hp hs
  cases s with
  | tangent v =>
    filter_upwards [ho, hi, h.fixed.loop p (larger hp)] with _ ho hi hl
    exact h.along_song ho (hl v).2.2 (congrArg Drive.force (hl v).1) hi
  | nil z i w =>
    filter_upwards [ho, hi, h.fixed.wind p (larger hp) z hs i] with _ ho hi hw
    exact h.along_song ho (hw.2.2 w) (congrArg (fun a => Drive.force (a w)) hw.1) hi

end

/-! ## Comparison with the first exterior solution -/

private theorem comparison {b c old new : Hy (Band e.θ)} {u : Hy State}
    (haveShadow : Shadow b c)
    (housed : Ev (Band.Housed c new))
    (landed : Ev (Landed e old new u)) :
    Negl pulse strait (West.target e.θ) (b.u - u).uncurry := by
  obtain ⟨B, hb, hk⟩ := haveShadow.small
  have j : JB univ (West.target e.θ) B (b.u - c.u).uncurry :=
    JB.of_iso ⟨B, hb.mono (fun ht => Iso_of_le ht h.weld_sound), .rfl⟩
  intro x hx
  have hstrict : B ≺[pulse.poly] 1 := by
    rcases hk with hz|hs
    · intro hh
      obtain ⟨_, hn, he⟩ := ((hh.nz (.of_forall one_ne_zero)).and hz).exists
      exact hn he
    · exact hs
  refine (Wisp.pay (j x (.of_forall trivial)) hstrict).germ ?_
  filter_upwards [housed, landed, hx] with _ hc hl hx
  have eq := (hc.u.mono ki_strait).trans (hl.active.mono h.in_west)
  exact EventuallyEq.rfl.sub (near_eq open_strait eq hx)

theorem agree (hp : CueIn 4 p) :
    Negl pulse strait (West.target e.θ)
      ((sent e).fn p - (brig e).arc.fn ((CutD.tilt e).fn p)).uncurry := by
  have hpiano := h.piano.fn _ (h.tilt.lt _ hp)
  rw [h.identify] at hpiano
  exact h.comparison (h.fixed.base _ (larger hp)) hpiano (h.fn (h.tilted hp))

private theorem housed_grad {q : Hy (Cue e)} (hq : CueIn 5.4 q) (hs : s.Fair) :
    Ev (Band.Housed (hit (Piano.arc e) q s) (hit (ashore e) q s)) := by
  rw [← h.identify]
  cases s with
  | tangent v => exact h.piano.vel q hq v hs
  | nil z i w => exact h.piano.nil q hq z hs.1 i w hs.2

private theorem shadow_grad (hp : CueIn 4 p) (hs : s.Fair) :
    Shadow (hit (FixM.arc e) p s) (hit ((Piano.arc e).pre (CutD.tilt e)) p s) := by
  cases s with
  | tangent v => exact h.fixed.vel p (larger hp) v hs
  | nil z i w => exact h.fixed.nil p (larger hp) z hs.1 i w hs.2

theorem agree_grad (hp : CueIn 4 p) {s : Sting e} (hs : s.Good) :
    Negl pulse strait (West.target e.θ)
      ((sent e).grad p s -
        (brig e).arc.grad ((CutD.tilt e).fn p) ((CutD.tilt e).change p s)).uncurry := by
  have shadow := h.shadow_grad hp (fair hs)
  have hok := h.tilt.change p hp s hs
  have housed := h.housed_grad (h.tilt.lt _ hp) (fair hok)
  simp only [hit_point, Arc.grad_pre] at shadow
  simp only [hit_point] at housed
  simp only [sent, Arc.grad_map]
  exact h.comparison shadow housed (h.grad (h.tilted hp) hok)

/-- Proximity to the base field with power savings. -/
theorem proximity (hp : CueIn 4 p) :
    ∃ B : Hy ℝ, B ≺[pulse.sub] 1 ∧
      JB (closure strait) 1 B ((sent e).fn p - (show0 e).u).uncurry := by
  apply pale
  · have le : 1+1 ≤ e.θ.sound := le_trans (by decide) h.sound
    exact (h.sent_poly hp).mem.mono fun hm => (iso_cd le hm).sub (iso_cd le h.on.sound)
  · intro x hx
    let u : Hy State := (brig e).arc.fn ((CutD.tilt e).fn p)
    have h1 : Wisp pulse.sub 1 1 (u - (west e).u).uncurry x := by
      obtain ⟨cd, hh⟩ := (h.run.atCue _ (h.tilted hp)).haze.one x (hx.mono (h.in_west ·))
      exact ⟨by simp only [Nat.cast_one]; exact cd, hh⟩
    have h2 : Wisp pulse.sub 1 1 ((sent e).fn p - u).uncurry x :=
      let ha := Wisp.lower (h.agree hp x hx) h.weld_one
      ⟨ha.1, fun hb => ha.2 (hb.mono pulse.sub_le)⟩
    refine ((h2.add h1).germ ?_).2
    filter_upwards [hx] with _ hx
    filter_upwards [open_strait.mem_nhds hx] with y hy
    change (_ - u.uncurry y) + (u.uncurry y - (west e).u.uncurry y) = _
    rw [h.ref_strait hy, sub_add_sub_cancel]
    rfl

end Pilot
end

/-! ## Switching the actual field -/

open scoped _root_.ContDiff

def dr := grad (fun z : Sp => radF (sp z))

def Vent (z : Sp) (q : Ten ℝ) :=
  (Cone.ofSlice (switchMat z q)).temporal (dr z)

section
open SmoothBranching.Cone.Extensions

variable {z Δ : Sp} {q : Ten ℝ}

theorem Vent.eventually (hv : Vent z q) (hp : Ha.Portal z q) :
    ∀ᶠ p in 𝓝 (z, q), Vent p.1 p.2 := by
  have hr : ContDiffAt ℝ ∞ (fun x : Sp => radF (sp x)) z :=
    (contDiff_radF.comp contDiff_sp).contDiffAt
  have hc : ContinuousAt dr z :=
    continuousAt_pi.mpr fun i => (hr.pd i (m := 0) (by simp)).continuousAt
  have ht := (switchMat_cd.continuous.tendsto (z, q)).cone_ofSlice hp.sliced
    (hp.eventually.mono fun _ hp => hp.sliced.isSymm)
  exact ht.eventually_temporal (hc.tendsto.comp (continuous_fst.tendsto _)) hv

theorem sp_still (hs : sp Δ = 0) (z : Sp) : sp (z+Δ) = sp z := by
  rw [sp_add, hs, add_zero]

theorem dr_add (hs : sp Δ = 0) (z) : dr (z+Δ) = dr z := by
  funext i
  unfold dr grad pd
  rw [← fderiv_comp_add_right]
  simp only [sp_still hs]

theorem Vent.back (hs : sp Δ = 0) (hv : Vent (z+Δ) q) : Vent z q := by
  unfold Vent at hv
  rw [switchMat_congr (sp_still hs z), dr_add hs] at hv
  exact hv

end

theorem nat_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := by norm_cast; exact le_top

def passer (z : Sp × Ten ℝ) := fderiv ℝ (pass z.1) z.2

theorem passer_cd {z q} (h : Ha.Portal z q) : ContDiffAt ℝ ∞ passer (z, q) := by
  apply ContDiffAt.fderiv (n := ∞) _ contDiffAt_snd (by simp)
  exact h.pass_cd.comp ((z, q), q) (f := fun a => (a.1.1, a.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

def fasten (Δ : Sp) (u : State) (x : Sp) := (x+Δ, u.uncurry (switchF x))

/-- Proof that the portal persists in a uniform neighborhood,
using a time translation to a bounded region. -/
structure View (Δ : Hy Sp) (z : Sp) (q : Ten ℝ) (x : Hy Sp) (u : Hy State) : Prop where
  still : Ev (sp Δ = 0)
  near : Near (𝓝 (z, q)) (fasten Δ u x)
  base : Ha.Portal z q

namespace View

variable {Δ : Hy Sp} {z : Sp} {q : Ten ℝ} {x : Hy Sp} {u : Hy State}
  (h : View Δ z q x u)
include h

theorem vent (hv : Vent z q) :
    Ev (Vent x (u.uncurry (switchF x))) :=
  (h.still.and (h.near.ev (hv.eventually h.base))).mono fun ⟨hs, hv⟩ => hv.back hs

theorem portal :
    Ev (Ha.Portal x (u.uncurry (switchF x))) := by
  filter_upwards [h.still, h.near.ev h.base.eventually] with _ hs hp
  exact ⟨hp.good, by rw [← switchMat_congr (sp_still hs x)]; exact hp.sliced⟩

variable {b : Budget} {n : ℕ} {v : Hy State} {A : Hy ℝ}

theorem translation : JetAt b n 1 (·+Δ) x := by
  have ht : Swing b n (·+Δ) x := by
    simpa only [Swing, add_sub_add_right_eq_sub] using!
      (swing_id (b := b) (n := n) (x := x))
  exact follow ht (.of_near contDiffAt_id h.near.fst)

theorem switching : Swing b n switchF x := by
  have ht : JetAt b n 1 (fun y => switchF (y+Δ)) x :=
    follow (swing h.translation) (.of_near
      (contDiff_switchF.contDiffAt.of_le (nat_top _)) h.near.fst)
  refine (swing ht).congr ?_
  filter_upwards [h.still] with _ hs
  simp only [switchF_add hs, sub_sub_sub_cancel_right, EventuallyEq.rfl]

theorem input (hu : JetAt b n 1 u.uncurry (switchF x)) :
    JetAt b n 1 (fasten Δ u) x :=
  h.translation.prodMk (follow h.switching hu)

theorem field (hu : JetAt b n 1 u.uncurry (switchF x)) :
    JetAt b n 1 (across u).uncurry x := by
  refine (follow (swing (h.input hu)) (.of_near (h.base.pass_cd.of_le (nat_top _)) h.near)).congr ?_
  filter_upwards [h.still] with _ hs
  exact Eventually.of_forall fun y => by rw [ship, ← pass_congr (sp_still hs y)]; rfl

theorem velocity (hu : JetAt b n 1 u.uncurry (switchF x))
    (hv : JetAt b n 1 v.uncurry (switchF x)) :
    JetAt b n 1 (dAcross u v).uncurry x := by
  have hh := follow (swing (h.input hu))
    (.of_near ((passer_cd h.base).of_le (nat_top n)) h.near)
  have hd := hh.clm_apply (follow h.switching hv) (.const _)
  simp only [mul_one] at hd
  refine hd.congr ?_
  filter_upwards [h.still] with _ hs
  exact Eventually.of_forall fun y => by rw [ship_velocity, ← pass_congr (sp_still hs y)]; rfl

theorem drift (hd : AtCost n A (v-u).uncurry (switchF x)) (hs : A ≺ 1) :
    View Δ z q x v where
  still := h.still
  base := h.base
  near := by
    have hn : Near (𝓝 0) (v.uncurry (switchF x) - u.uncurry (switchF x)) :=
      near_nhds_iff.mpr (by
        simp only [dist_zero_right]
        exact (Budget.bound_base.mp hd.val).trans_strict hs)
    have hu : Near (𝓝 q) (u.uncurry (switchF x)) := h.near.snd
    exact h.near.fst.prodMk (by simpa only [zero_add, sub_add_cancel] using hn.add hu)

theorem near_field (hu : AtCost n 1 u.uncurry (switchF x))
    (hd : AtCost n A (v-u).uncurry (switchF x)) (hs : A ≺ 1) :
    AtCost n A (across v - across u).uncurry x := by
  have hv : AtCost n 1 v.uncurry (switchF x) := by
    simpa only [sub_add_cancel] using!
      (show AtCost n 1 (v-u+u).uncurry (switchF x) from
        (hd.mono (Budget.bound_base.mpr hs.bound)).add hu)
  have hh : AtCost n A (fun y => fasten Δ v y - fasten Δ u y) x := by
    simp only [fasten, Prod.mk_sub_mk, sub_self]
    exact JetAt.zero.prodMk (follow h.switching hd)
  have h' := h.drift hd hs
  have he := hh.comp_sub (h'.input hv) (h.input hu) (fun _ hy =>
    JetAt.of_near (h.base.pass_cd.of_le (nat_top _)) (h'.near.of_segment h.near hy)) (.const _)
  simp only [one_mul] at he
  refine he.congr ?_
  filter_upwards [h.still] with _ hs
  refine Eventually.of_forall fun y => ?_
  change (across v).uncurry y - (across u).uncurry y = _
  rw [ship, ship, ← pass_congr (sp_still hs y)]
  rfl

end View

theorem pass_jets (x : Sp) :
    Jets .ofNorm {q | Ha.Portal x q} (pass x) (fun q => fderiv ℝ (pass x) q) := by
  refine .of_contDiffOn ?_ ?_ (fun _ _ => rfl)
  · exact isOpen_iff_mem_nhds.mpr fun q h =>
      (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (Ha.Portal.eventually h)
  · intro q h
    have j := Ha.Portal.pass_cd h
    exact ((j.comp q (f := fun v => (x, v)) (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)).contDiffWithinAt

/-! ### Twisted periodicity when switching -/

section

theorem ship_back {P : ℝ} {u v : State}
    (he : ∀ t, v (t + P) = u t) (x : Sp) :
    u.uncurry (switchF (x + tx P 0)) = v.uncurry (switchF x) := by
  rw [switchF_add (sp_tx _ _)]
  simp only [uncurry_apply, Pi.sub_apply, sp_sub, sp_tx, sub_zero]
  rw [← he]
  rw [show tx P (0 : V 3) 0 = P from rfl, sub_add_cancel]

theorem ship_jump {P : ℝ} {u : State} (hp : Function.Periodic u P) :
    Function.Periodic (across u).uncurry (tx P 0) := by
  intro x
  rw [ship, ship, ship_back hp, pass_congr (sp_still (sp_tx _ _) x)]

theorem ship_jump_velocity {P : ℝ} {u v w : State} (hp : Function.Periodic u P)
    (he : ∀ t, w (t+P) = v t) (x : Sp) :
    (dAcross u v).uncurry (x + tx P 0) = (dAcross u w).uncurry x := by
  rw [ship_velocity, ship_velocity, ship_back hp, ship_back he, pass_congr (sp_still (sp_tx _ _) x)]

def velocity (u : State) : State →ₗ[ℝ] TenField where
  toFun v := (dAcross u v).uncurry
  map_add' v w := by
    funext x
    simp only [Pi.add_apply, ship_velocity]
    exact map_add (_ : Ten ℝ →L[ℝ] Ten ℝ) (v.uncurry _) (w.uncurry _)
  map_smul' c v := by
    funext x
    rw [Pi.smul_apply, ship_velocity, ship_velocity]
    exact map_smul (_ : Ten ℝ →L[ℝ] Ten ℝ) c (v.uncurry _)

variable [Keys] {e : Cal.Env}

theorem unspin (a : Arc e State) (p : Hy (Cue e)) {s : Lance e} (hs : s.Safe) :
    (spinBy .east s).Safe ∧
      Ev (hit a p (spinBy .west (spinBy .east s)) = hit a p s) := by
  cases s with
  | tangent => exact ⟨trivial, .of_forall rfl⟩
  | nil z i w =>
    refine ⟨hs, Ev.mono (show Ev (‖z‖ = 1) from hs) ?_⟩
    intro _ hz
    change a.nil p z i (w * z⁻¹ * z) = _
    rw [inv_mul_cancel_right₀ (norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero))]
    rfl

variable [FixM]

/-- Incoming arc for the second stage, before trimming. -/
def forward (e : Cal.Env) : Arc e TenField where
  fn p := (across ((sent e).fn p)).uncurry
  vel p v := velocity ((sent e).fn p) ((sent e).vel p v)
  nil p z i := Cx.map (velocity ((sent e).fn p)) ((sent e).nil p z i)

theorem forward_hit (p : Hy (Cue e)) (s : Lance e) [UIdx] :
    hit (forward e) p s = (dAcross ((sent e).fn p) (hit (sent e) p s)).uncurry := by
  cases s <;> rfl

end

theorem in_closure {a r : ℝ}
    (hc : closure {w : V 3 | radF w ∈ Ioo a r} = {w | radF w ∈ Icc a r})
    {x : Sp} (hx : radF (sp x) ∈ Icc a r) :
    x ∈ closure {y | radF (sp y) ∈ Ioo a r} := by
  have m : MapsTo (tx (x 0)) {w : V 3 | radF w ∈ Ioo a r} {y | radF (sp y) ∈ Ioo a r} := by
    intro w hw
    simpa using hw
  simpa only [tx_sp] using m.closure
    ((txCLE 3).continuous.comp (continuous_const.prodMk continuous_id')) (x := sp x)
    (by rw [hc]; exact hx)

theorem rim_strait : Ha.overlap ⊆ closure straitE :=
  fun _ hx => in_closure (closure_radF_ring (by norm_num) (by norm_num) (by norm_num))
    ⟨le_trans (by norm_num) hx.1, hx.2⟩

theorem closure_ki : closure strait ⊆ sp ⁻¹' ki :=
  closure_minimal ki_strait (isClosed_le (continuous_rad.comp continuous_sp) continuous_const)

theorem switch_closure : MapsTo switchF (closure straitE) (closure strait) :=
  switch_strait.closure continuous_switchF

theorem jump_apron {d : Deck} {q b} (h : d.Firm q b) (x : Sp) :
    x + d.jump ∈ closure d.apron ↔ x ∈ closure d.apron := by
  let g := Homeomorph.addRight d.jump
  change x ∈ g ⁻¹' (closure d.apron) ↔ _
  suffices g ⁻¹' d.apron = d.apron by rw [g.preimage_closure, this]
  ext y
  change y + d.jump ∈ d.apron ↔ _
  simp only [Deck.apron, Deck.field, mem_ofPred_eq, mem_preimage, sp_jump]
  rw [h.echo]

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]
  [Procedure] [West] [Tracks] [Piano] [CutD] [FixM]

namespace Pilot
open SmoothBranching.Ultra.Extensions

variable {e : Cal.Env} (h : Pilot e)
include h

variable {x : Hy Sp} {p : Hy (Cue e)}

theorem ref_cost : JB univ 1 1 (show0 e).u.uncurry :=
  iso_jb (le_trans (by decide) h.sound) h.on.sound

theorem view {U : Set Sp} (hs : U ⊆ closure straitE)
    (hc : IsClosed U) (hp : ∀ z, z + (west e).jump ∈ U ↔ z ∈ U)
    (ht : ∀ z ∈ U, Sliced (switched (show0 e).u z))
    (hx : Ev (x ∈ U)) :
    ∃ Δ, ∃ z ∈ U, View Δ z ((show0 e).u.uncurry (switchF z)) x (show0 e).u := by
  have cover : closure straitE ⊆ sp ⁻¹' {x | 0.122 ≤ radF x} :=
    closure_minimal (fun _ hx => hx.1.le)
      (isClosed_le continuous_const (continuous_radF.comp continuous_sp))
  obtain ⟨K, hk, hku, hfold⟩ := Folds.of_compact h.period
    (isCompact_le_radF (by norm_num) (by norm_num)) (hs.trans cover) hc hp
  obtain ⟨m, hm⟩ := ev_exists.mp (hx.mono (hfold _))
  obtain ⟨z, hz, hxz⟩ := hk.exists_near hm
  have still : Ev (sp (m • (west e).jump) = 0) := by
    apply Ev.of_forall
    intro
    change m • sp ((west e).jump) = (0 : V 3)
    unfold Deck.jump
    rw [sp_tx, smul_zero]
  refine ⟨_, z, hku hz, still, hxz.prodMk ?_,
    h.on.studio.good _ _ (closure_ki (switch_closure (hs (hku hz)))), ht z (hku hz)⟩
  have cd := iso_cd (show 1 + 1 ≤ _ from le_trans (by decide) h.sound) h.on.sound
  have per : Function.Periodic (show0 e).u.uncurry (west e).jump :=
    jump_periodic (h.shrink.period.symm ▸ h.on.periodic.u)
  refine ((hxz.map (continuous_switchF.tendsto z)).map (cd.continuous.tendsto _)).congr ?_
  exact still.mono fun he => by rw [switchF_add he, (per.zsmul m).sub_eq]

theorem apron_view (hx : Ev (x ∈ (east e).apron)) :
    ∃ Δ z q, View Δ z q x (show0 e).u := by
  have hj : (west e).jump = (east e).jump := by
    unfold Deck.jump; rw [h.shrink.period, h.expand.period]
  obtain ⟨_, _, _, hv⟩ := h.view (h.strait_apron.trans subset_closure) isClosed_closure
    (by rw [hj]; exact jump_apron h.expand.equipped.2)
    (fun _ hz => (h.expand.apron _ hz).2)
    (hx.mono fun hx => subset_closure hx)
  exact ⟨_, _, _, hv⟩

theorem view_sent (hp : CueIn 4 p) (hx : Ev (x ∈ closure straitE))
    {Δ z q} (hv : View Δ z q x (show0 e).u) :
    View Δ z q x ((sent e).fn p) :=
  let ⟨_, hs, hb⟩ := h.proximity hp
  hv.drift (hb _ (hx.mono (switch_closure ·))) hs.strict

theorem straight (hx : Ev (x ∈ (east e).apron)) : Ev (x ∈ closure straitE) :=
  hx.mono fun hx => subset_closure (h.strait_apron (subset_closure hx))

theorem visible (hp : CueIn 4 p) (hx : Ev (x ∈ (east e).apron)) :
    ∃ Δ z q, View Δ z q x ((sent e).fn p) :=
  let ⟨_, _, _, hv⟩ := h.apron_view hx
  ⟨_, _, _, h.view_sent hp (h.straight hx) hv⟩

theorem tunnel (hp : CueIn 4 p) : Ev (Tunnel ((sent e).fn p)) := by
  have hb := h.union.pairing.tunnel
  have he : Ev (∀ y ∈ Ha.overlap,
      Sliced (switched ((sent e).fn p) y) ∧ Vent y (((sent e).fn p).uncurry (switchF y))) := by
    refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    obtain ⟨_, z, hz, hv⟩ := h.view rim_strait
      (isClosed_Icc.preimage (continuous_radF.comp continuous_sp))
      (by intro; simp only [Ha.overlap, mem_ofPred_eq, sp_jump]) hb.sliced hy
    have hw := h.view_sent hp (hy.mono (rim_strait ·)) hv
    exact (hw.portal.mono fun hw => hw.sliced).and
      (hw.vent (hb.out z hz))
  exact he.mono fun he => ⟨fun _ hr => (he _ hr).1, fun _ hr => (he _ hr).2⟩

theorem forward_jets (hx : Ev (x ∈ (east e).apron)) :
    Ev (Jets .ofNorm (disc e 4) (fun p => (forward e).fn p x)
      (fun p v => (forward e).vel p v x)) := by
  have hi : Ev (∀ p ∈ disc e 4, Ha.Portal x (((sent e).fn p).uncurry (switchF x))) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp =>
      let ⟨_, _, _, hv⟩ := h.visible (in_disc.mp hp) hx
      hv.portal
  filter_upwards [h.joints, hi] with _ j hi
  change Jets _ _ (fun p => (across _).uncurry x) (fun p v => (dAcross _ _).uncurry x)
  simp only [ship, ship_velocity]
  exact (pass_jets x).comp (jets_eval j (switchF x)) hi

theorem through : East.reserve e.θ + 13 + 1 ≤ e.θ.sound :=
  le_trans (by omega) h.reserve

theorem east_jump : (east e).jump = tx (show0 e).P 0 := by
  unfold Deck.jump; rw [h.expand.period]

theorem forward_flight :
    Flight (East.reserve e.θ + 13) (east e).apron (east e).jump .east 4 (forward e) where
  fn _ hp _ hx :=
    let ⟨_, _, _, hv⟩ := h.visible hp hx
    hv.field (Billed.poly (U := univ) h.through (h.sent_poly hp) _ (.of_forall trivial))
  lance _ hp _ hs _ hx := by
    obtain ⟨_, _, _, hv⟩ := h.visible hp hx
    simp only [forward_hit]
    exact hv.velocity
      (Billed.poly (U := univ) h.through (h.sent_poly hp) _ (.of_forall trivial))
      (Billed.poly (U := univ) h.through (h.lance_poly hp hs) _ (.of_forall trivial))
  echo _ hp := by
    simp only [h.east_jump]
    exact (h.comes hp).mono fun hc x _ => ship_jump hc.periodic x
  twist p hp s hs := by
    obtain ⟨hs', he⟩ := unspin (sent e) p hs.safe
    filter_upwards [h.comes hp, h.spin hp hs', he] with _ hc hh he x _
    rw [he] at hh
    rw [forward_hit, forward_hit, h.east_jump]
    exact ship_jump_velocity hc.periodic hh x
  point _ hx := h.forward_jets hx

theorem east_intake :
    Intake (east e) (East.reserve e.θ) .east 4 (forward e) where
  radius := by norm_num
  flight := h.forward_flight
  near := by
    refine ⟨(across (show0 e).u).uncurry, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨_, _, _, hv⟩ := h.apron_view hx
      exact hv.field (h.ref_cost _ (.of_forall trivial))
    · intro x hx
      rcases hx with hx|hx
      · exact (h.expand.switched x hx).symm
      · change (east e).hem x • (across _).uncurry x = _
        rw [hem_one hx.1, one_smul, h.east_ref hx]
    · filter_upwards [h.start] with _ hz
      change EqOn (across ((sent e).fn 0)).uncurry _ _
      rw [hz]
      exact fun _ _ => rfl
    · intro p hp
      obtain ⟨B, hB, hb⟩ := h.proximity hp
      refine ⟨B, hB, fun x hx => ?_⟩
      obtain ⟨_, _, _, hv⟩ := h.apron_view hx
      exact hv.near_field (h.ref_cost _ (.of_forall trivial))
        (hb _ ((h.straight hx).mono (switch_closure ·))) hB.strict

end Pilot

/-! ## Second voyage, using Weld to transmit certificates -/

def galleon (e : Cal.Env) : Vessel e where
  d := east e
  n := East.target e.θ
  incline := CutD.tilt e
  M := eastCol
  raw := forward e
  rep p := Weld.warp pulse.K ((brig e).wake ((CutD.tilt e).fn p))

namespace Pilot

variable {e : Cal.Env} (h : Pilot e)
include h

open Album.Base

theorem zero_v : (zero e).v = (show0 e).v :=
  congrArg Stab.Run.v h.album

theorem zero_xi : (zero e).xi = (show0 e).xi :=
  congrArg Stab.Run.xi h.album

variable {p : Hy (Cue e)}

theorem valid_dial :
    Ev ((east e).setup.Valid (east e).P ((galleon e).dial.fn p)) := by
  apply Ev.of_forall
  intro
  change Setup.Valid _ _ (zero e + pulse.σ • beam e ((CutD.tilt e).fn p)).xi
  rw [h.expand.setup, h.expand.period, map_add, map_smul, h.zero_xi]
  exact h.union.studio.valid.add ((h.pictures.scene _).valid.smul _)

theorem twist_xi {s : Lance e} (hs : s.Safe) :
    Ev (∀ z, (hit (galleon e).col p s).1 (z + (show0 e).east.reps (show0 e).P) =
      (hit (galleon e).col p (spinBy .east s)).1 z) := by
  cases s with
  | tangent v =>
    exact .of_forall (h.pictures.scene ((CutD.tilt e).vel p v)).valid.1
  | nil z i w =>
    exact (show Ev (‖z‖ = 1) from hs).mono fun hz => (h.pictures.reel z hz i).valid.shift w

theorem west_start :
    Ev ((west e).Rested (west e).active ((brig e).wake ((CutD.tilt e).fn 0))) := by
  filter_upwards [h.run.origin, h.tilt.origin] with _ ho hi
  rw [hi]
  exact ho.2 h.shrinking

private theorem link_fn (hp : CueIn 4 p) :
    Weld.Link (west e) (east e) (West.target e.θ)
      ((brig e).col.fn ((CutD.tilt e).fn p)) ((galleon e).col.fn p) :=
  h.link (beam e ((CutD.tilt e).fn p)) (.of_forall (h.pictures.scene _).east)
    (h.run.column (h.tilted hp))

private theorem eastward {s : Lance e} (hs : s.Safe) :
    Ev (let a := hit ((Album.line e).pre (CutD.tilt e)) p s
        (show0 e).Eastward a.band.u a.v a.xi) := by
  cases s with
  | tangent v => exact .of_forall (h.pictures.scene ((CutD.tilt e).vel p v)).east
  | nil z i w =>
    exact (show Ev (‖z‖ = 1) from hs).mono fun hz => (h.pictures.reel z hz i).east w

private theorem link_grad (hp : CueIn 4 p) {s : Sting e} (hs : s.Good) :
    Weld.Link (west e) (east e) (West.target e.θ)
      ((brig e).col.grad ((CutD.tilt e).fn p) ((CutD.tilt e).change p s))
      ((galleon e).col.grad p s) := by
  have he := h.eastward (p := p) (fair hs).safe
  have hc := h.run.grad_col (h.tilted hp) (h.tilt.change p hp s hs)
  simp only [Vessel.col, Arc.grad_map] at hc ⊢
  simp only [hit_point, Arc.grad_pre] at he
  change Weld.Link _ _ _ (westCol (wand e)
    ((Album.line e).grad ((CutD.tilt e).fn p) ((CutD.tilt e).change p s)))
    (eastCol (((Album.line e).pre (CutD.tilt e)).grad p s))
  simp only [Arc.grad_pre]
  exact h.link _ he hc

variable [PanelAPI] [RegAPI] [Micro.ParaPhysAPI]

theorem galleon_rigged : (galleon e).Rigged 4 (East.reserve e.θ) .east where
  equip := h.expand.equipped
  incline := ⟨_, h.tilt⟩
  columns := h.wizard.east_col
  zero := h.zero_xi.trans h.expand.dial.symm
  valid _ _ := h.valid_dial
  twist p _ s hs := by
    filter_upwards [h.twist_xi (p := p) hs] with _ he z
    rw [Vessel.dial_hit, Vessel.dial_hit, Pi.smul_apply, Pi.smul_apply]
    rw [show (galleon e).d = east e from rfl, h.expand.setup, h.expand.period, he]
  radius := by norm_num
  pack := h.east_intake.packup h.expand.equipped.2

private theorem send (hp : CueIn 4 p) :
    Weld.Sends (west e) (east e) (West.target e.θ) pulse
      ((brig e).dial.fn ((CutD.tilt e).fn p), (brig e).arc.fn ((CutD.tilt e).fn p))
      ((brig e).wake ((CutD.tilt e).fn p)) ((brig e).col.fn ((CutD.tilt e).fn p))
      ((sent e).fn p) ((galleon e).input.fn p) ((galleon e).col.fn p) where
  cert := (h.run.atCue _ (h.tilted hp)).cert h.shrinking
  link := h.link_fn hp
  small x hx := h.agree hp x (hx.mono (h.lap_strait ·))
  trace := h.galleon_rigged.pack.trace hp

theorem galleon_primed [Weld.API] : (galleon e).Primed 4 (East.reserve e.θ) .east where
  toRigged := h.galleon_rigged
  echo _ hp := (h.run.atCue _ (h.tilted hp)).echo.mono
    (fun he => (Weld.cross h.crossing).echo he _)
  zero_rep := h.west_start.mono fun h0 => (Weld.cross h.crossing).rested h0 _
  cert _ hp := (Weld.cross h.crossing).cert (h.send hp)
  twin p hp s hs := by
    refine (Weld.cross h.crossing).twin (h.send hp)
      (h.run.wake_twin h.shrinking (h.tilted hp) (h.tilt.change p hp s hs))
      (h.link_grad hp hs) (fun x hx => h.agree_grad hp hs x (hx.mono (h.lap_strait ·))) ?_
    filter_upwards [h.galleon_rigged.pack.trace_lance hp (fair hs).safe] with _ hh
    rw [← hit_point, Vessel.input_hit, ← hit_point, ← forward_hit]
    exact hh
  pair p q hp hq hd :=
    let hs := h.send hp
    (Weld.cross h.crossing).pair hs.cert hs.link.bound
      (h.run.wake_pair _ _ (h.tilted hp) (h.tilted hq) (tilt_close h.tilt hp hq hd))

end Pilot
end

open SmoothBranching.World Wizard Deck Ha.Extension Filter

abbrev Respectable (u : State) := (Iso 100 univ).mem u

theorem cd3 {u : State} (h : Respectable u) : ContDiff ℝ 3 u.uncurry :=
  iso_cd (n := 3) (by decide) h

/-! ## Through-switch

On the switching annulus there is no feedback. In particular we get
zero for the baseline residuals of switched solutions, by
compatibility of the chamber settings.
-/

section

abbrev ring := Icc (0.123 : ℝ) 0.133

def breeze (e : Setup) : Setting := (e.expand 0).envBase.uncurry

structure Packet (i e : Setup) (P : ℝ) (u : State) : Prop extends Comes i P u where
  tunnel : Tunnel u
  cipher : Cipher i e ⊤ P

variable {u du : State} {i e : Setup} {P : ℝ}

theorem Comes.ok (h : Comes i P u) {z} (hz : z ∈ westOverlap) :
    Reduced.Good (u.uncurry z) := h.good _ _ hz.2

theorem Comes.zero (h : Comes i P u) : ZeroRim (i.shrink.F u) :=
  fun _ _ hx => h.eqn _ _ hx.2

theorem Along.zero (h : Along i u du) : ZeroRim (i.shrink.dF u du) :=
  fun _ _ hx => h.eqn _ _ hx.2

theorem rimTx (t) {x} (hx : rad x ∈ ring) : tx t x ∈ westOverlap := by
  simpa [westOverlap]

namespace Packet

variable (h : Packet i e P u) {z : Sp}
include h

theorem portal (hz : z ∈ Ha.overlap) : Ha.Portal z (u.uncurry (switchF z)) :=
  ⟨h.ok (switchF_overlap hz), h.tunnel.sliced _ hz⟩

theorem good_here (hz : z ∈ Ha.overlap) : Reduced.Good ((across u).uncurry z) := by
  rw [ship]
  exact (h.portal hz).good_pass

theorem cont (hz : z ∈ Ha.overlap) : ContinuousAt (across u).uncurry z := by
  rw [funext (ship u)]
  exact (h.portal hz).pass_cd.continuousAt.comp (f := fun z => (z, u.uncurry (switchF z)))
    (continuousAt_id.prodMk ((cd3 h.iso).continuous.comp continuous_switchF).continuousAt)

theorem cont_du (hz : z ∈ Ha.overlap) (hd : Along i u du) :
    ContinuousAt (dAcross u du).uncurry z := by
  rw [funext (ship_velocity u du)]
  have hh := (passer_cd (h.portal hz)).continuousAt.comp
    (f := fun z => (z, u.uncurry (switchF z)))
    (continuousAt_id.prodMk ((cd3 h.iso).continuous.comp continuous_switchF).continuousAt)
  exact hh.clm_apply ((cd3 hd.iso).continuous.comp continuous_switchF).continuousAt

theorem quiet_i (hz : z ∈ westOverlap) :
    Quiet i.shrink i.shrink.envBase.uncurry z := by
  refine quiet (mem_closedBall_zero_iff.mpr
    ((norm_le_rad _).trans (hz.2.trans (by norm_num)))) ?_ rfl
  rw [Setup.shrink_senders]
  intro hs
  have lo : (0.120 : ℝ) ≤ rad (sp z) := le_trans (by norm_num) hz.1
  exact lo.not_gt (h.cipher.west.supp (.inr hs))

theorem effects [LapAPI] : LapEffect i e u := by
  refine h.cipher.compatible.pass_local
    (fun _ _ => (h.cipher.west.of_le (show 2 ≤ _ from le_top)).smooth.localS.cd.contDiffAt)
    (fun _ _ => (cd3 h.iso).contDiffAt) (fun _ => h.ok) h.tunnel ?_
  intro t x hx
  have he := ((h.quiet_i (rimTx t hx)).law u).eval.symm
  rw [plain, ← uncurry_j2, uncurry_tx, uncurry_tx, uncurry_tx] at he
  exact he.trans (h.zero _ _ hx)

theorem slip (t) {x} (hx : rad x ∈ ring) (hd : Along i u du) :
    (Reduced.form.lin (i.shrink.envBase t x, u.j2 t x)).resid (du.j2 t x) = 0 := by
  have he := (((h.quiet_i (rimTx t hx)).law u).deval du 0).symm.trans
    (show (i.shrink.dF u du).uncurry (tx t x) = 0 by rw [uncurry_tx]; exact hd.zero _ _ hx)
  rw [slope, ← Reduced.lin_resid (z := (_, WJ.j2 u.uncurry _)) (h.ok (rimTx t hx)),
    ← uncurry_j2, ← uncurry_j2, uncurry_tx, uncurry_tx, uncurry_tx] at he
  exact he

variable [LapAPI]

theorem changeover (hd : Along i u du) (t) {x} (hx : radF x ∈ ring) :
    (Reduced.form.lin ((e.expand 0).envBase t x, (across u).j2 t x)).resid
      ((dAcross u du).j2 t x) = 0 :=
  h.effects.lap_dlocal (fun _ _ => (cd3 hd.iso).contDiffAt)
    (fun _ _ hx => h.slip _ hx hd) _ _ hx

theorem cast (hz : z ∈ Ha.overlap) :
    plain (breeze e) (across u).uncurry z = 0 := by
  rw [plain, ← uncurry_j2]
  exact h.effects.lap_local _ _ hz

theorem cast_du (hz : z ∈ Ha.overlap) (hd : Along i u du) :
    slope (breeze e) (across u).uncurry (dAcross u du).uncurry z = 0 := by
  rw [slope, ← Reduced.lin_resid (z := (_, WJ.j2 (across u).uncurry _)) (h.good_here hz),
    ← uncurry_j2, ← uncurry_j2]
  exact h.changeover hd _ hz

omit h [LapAPI] in
theorem cut {x} (hx : 0.123 ≤ radF x) :
    radF x ∈ ring ∨ Ha.taper x = 0 := by
  rcases le_total (radF x) 0.133 with hi|hi
  · exact .inl ⟨hx, hi⟩
  · exact .inr (Real.smoothTransition.zero_of_nonpos (by linarith only [hi]))

theorem trail_zero (t) {x} (hx : 0.123 ≤ radF x) : trail e u t x = 0 := by
  rcases cut hx with hi|hi
  · rw [trail, h.effects.lap_local _ _ hi, smul_zero]
  · rw [trail, hi, zero_smul]

theorem trail_du (hd : Along i u du) (t) {x} (hx : 0.123 ≤ radF x) :
    dTrail e u du t x = 0 := by
  rcases cut hx with hi|hi
  · rw [dTrail, h.changeover hd _ hi, smul_zero]
  · rw [dTrail, hi, zero_smul]

end Packet
end

/-! ## Continuity for extending through the boundary -/

section

variable [ClipAPI] {s : Scene} (γ : ℕ) (hs : Ha.Shape (0+1) s)
  {u v : State}

omit [ClipAPI] in
theorem respectable_j2 (hu : Respectable u) : Continuous (WJ.j2 u.uncurry) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (j2_cd (cd3 hu).contDiffAt (show 1+2 ≤ _ from le_rfl)).continuousAt

include hs

theorem eval_cont (hu : Respectable u) :
    Continuous ((Ha.clip γ).eval s u).uncurry := by
  rw [funext (read_eval _ _ _)]
  exact (ClipAPI.resid_cd γ).continuous.comp
    ((hs.env ..).cd.continuous.prodMk (respectable_j2 hu))

theorem deval_cont (hu : Respectable u) (hv : Respectable v) (η) :
    Continuous ((Ha.clip γ).devalξ s u v η).uncurry := by
  rw [funext (read_deval _ _ _ _ _)]
  exact (((ClipAPI.resid_cd γ).continuous_fderiv (by simp)).comp
    ((hs.env ..).cd.continuous.prodMk (respectable_j2 hu))).clm_apply
      ((hs.denvξ ..).cd.continuous.prodMk (respectable_j2 hv))

end

def straddle := East.zone 0.130

theorem edge {f g : TenField} (h : EqOn f g straddle)
    (hf : Continuous f) (hg : ∀ z ∈ Ha.overlap, ContinuousAt g z)
    {z} (hz : radF (sp z) ∈ Icc 0.123 0.130) : f z = g z := by
  have : (𝓝[straddle] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (in_closure
      (closure_radF_ring (by norm_num) (by norm_num) (by norm_num)) hz)
  refine tendsto_nhds_unique (hf.continuousAt.continuousWithinAt (s := straddle)) ?_
  exact ((hg z ⟨hz.1, hz.2.trans (by norm_num)⟩).tendsto.mono_left nhdsWithin_le_nhds).congr'
    (mem_of_superset self_mem_nhdsWithin (fun _ hx => (h hx).symm))

/-! ## Canonical projection -/

def project (r : ℝ) : State →ₗ[ℝ] State where
  toFun v t := canonE r (v t)
  map_add' _ _ := funext fun _ => map_add (canonE r) _ _
  map_smul' _ _ := funext fun _ => map_smul (canonE r) _ _

section
open scoped SmoothBranching.Ultra.Grow

variable [Micro.ParaPhysAPI] [RegAPI] (r : ℝ) {n k : ℕ} (le : n + 6 ≤ k)
include le

theorem project_bound : ∃ C > 0, ∀ v : State, v.Per univ →
    ∀ a, Iso k univ v a → Iso n univ (project r v) (C*a) := by
  obtain ⟨C, hC, h⟩ := Iso_extendPhys (E := Ten ℝ) bandStencil n
  exact ⟨_, hC, fun _ hp _ hb => h (tor_band r).1 (Iso_of_le hb le) hp⟩

theorem project_poly {v : Hy State} (hp : Ev (v.Per univ)) (hv : v ≲g[pulse.poly, Iso k univ] 1) :
    project r v ≲g[pulse.poly, Iso n univ] 1 := by
  obtain ⟨_, _, h⟩ := project_bound r le
  obtain ⟨_, hb, hs⟩ := hv
  exact ⟨_, (hp.and hb).mono (fun ⟨a, b⟩ => h _ a _ b), by ugrow [hs]⟩

theorem project_jets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : Set P}
    (ho : IsOpen T) {v : P → State} {dv}
    (j : Jets (Iso k univ) T v dv) (hp : ∀ p ∈ T, (v p).Per univ) :
    Jets (Iso n univ) T (project r ∘ v) (fun p u => project r (dv p u)) := by
  obtain ⟨_, hc, h⟩ := project_bound r le
  exact j.map_on ho Housing.periodic hp (fun _ => Housing.periodic_vel j ho hp)
    (project r) hc (fun _ _ _ => map_smul (project r) _ _) (fun _ _ => map_sub (project r) _ _) h

end

theorem slice {v : State} (hv : Continuous v.uncurry) (t) : Continuous (v t) := by
  have ht : Continuous (tx t) :=
    (txCLE 3).continuous.comp (continuous_const.prodMk continuous_id')
  simpa only [Function.comp_def, uncurry_tx] using hv.comp ht

theorem project_time (r) {v w : State} {t s} (h : v t = w s) :
    project r v t = project r w s := congrArg (canonE r) h

theorem studio100 {e ξ r v P} (h : StudioE e ξ r v ⊤ P) : StudioE e ξ r v 100 P :=
  { h with setup := h.setup.of_le le_top }

theorem cipher100 {i e P} (h : Cipher i e ⊤ P) : Cipher i e 100 P :=
  { h with west := h.west.of_le le_top, east := h.east.of_le le_top }

/-! ## Ordinary verification in the expanding chamber

`Circuit` packages the outputs for **one solution** (prior to projection).
This is only based on stage data (in particular it specifies the rub,
not the full pairing). The corresponding record for a variation is
`Bypass`.
-/

open Ray.Layout
open Port.Control.Base (show0)
open Branching.Stab.Laser.Exterior SmoothBranching.Stab.Laser.Exterior

section

variable [Port.Control.Base] [Wizard]

abbrev height (e : Cal.Env) := keepLevel (East.reserve e.θ)

def chart (e : Cal.Env) := project (show0 e).cap

structure Circuit (e : Cal.Env) (ξ : Dial) (u v : State) : Prop where
  packet : Packet (show0 e).setup (show0 e).east (show0 e).P u
  rub : Rub (east e) ((east e).F ξ v).uncurry (plain (oxygen (east e)) (across u).uncurry)
  rim : EqOn v.uncurry (across u).uncurry (overlap (east e))
  studio : StudioE (show0 e).east ξ (show0 e).cap v ⊤ (show0 e).P
  guard : Guard e.θ (show0 e).east ξ (show0 e).cap v (show0 e).P
  ext : (east e).Ext (height e) v
  green : Green (east e) v
  periodic : Function.Periodic v (show0 e).P

structure Bypass (e : Cal.Env) (ξ : Dial) (u v du dv : State) (η : Dial) : Prop where
  along : Along (show0 e).setup u du
  rub : Rub (east e) ((east e).dF ξ v dv η).uncurry
    (slope (oxygen (east e)) (across u).uncurry (dAcross u du).uncurry)
  rim : EqOn dv.uncurry (dAcross u du).uncurry (overlap (east e))
  ext : (east e).Ext (height e) dv

theorem Circuit.replay {e ξ u v} (c : Circuit e ξ u v) :
    Function.Periodic (chart e v) (show0 e).P :=
  fun t => project_time _ (c.periodic t)

end

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout]
  [Plan] [Aperture.Data] [Mount] [Suit] [Wrap.Data]
  [Fill.Rim] [Fill.Data] [Cusp.Engine] [Wizard]
  [Procedure] [West] [Tracks] [Piano] [CutD] [FixM]

namespace Pilot

variable {e : Cal.Env} (h : Pilot e)
include h

variable {u v du dv : State} {ξ η : Dial}

theorem scene (ξ) : (east e).scene ξ = (show0 e).east.expand ξ := by
  unfold Deck.scene
  rw [h.expand.rate, h.expand.setup]
  rfl

theorem fog : oxygen (east e) = breeze (show0 e).east := by
  unfold oxygen
  rw [h.scene]
  rfl

theorem eavesdrop (ξ) : Hears ((east e).scene ξ) (east e).active := by
  rw [h.scene, ← h.expand.setup]
  exact expand_hears h.expand.equipped.2 _

theorem east_shape (ξ) : Ha.Shape (0+1) ((east e).scene ξ) := by
  rw [h.scene]
  exact (h.union.studio.setup.shape ξ).of_le le_top

theorem cap : (show0 e).cap ∈ Icc 0.18 0.25 :=
  Icc_subset_Icc (by norm_num) (by norm_num) h.union.studio.radius

theorem straddles : straddle ⊆ overlap (east e) := by
  intro z hz
  have ha : z ∈ (east e).active :=
    h.expand.zone.symm ▸ (show z ∈ East.zone (show0 e).cap from
      ⟨hz.1, hz.2.trans_le (le_trans (by norm_num) h.cap.1)⟩)
  exact ⟨ha, ha.1, (h.expand.shadow z ha.1).mpr hz.2⟩

theorem within_ke : (east e).active ⊆ sp ⁻¹' ke (show0 e).cap := by
  rw [h.expand.zone]
  exact fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem ke_closure : sp ⁻¹' ke (show0 e).cap ⊆ closure (east e).active := by
  rw [h.expand.zone]
  exact fun _ hz => in_closure (closure_radF_ring_full (by norm_num) (by norm_num) h.cap.1) hz

theorem tall : East.order e.θ + 6 ≤ height e :=
  le_trans (by omega) h.later

theorem tall100 : 100 ≤ height e := h.reaches.trans ((Nat.le_add_right _ _).trans h.tall)

theorem stable (hv : (east e).Ext (height e) v) : Respectable v :=
  lower_iso h.tall100 hv.iso

variable [PanelAPI]

theorem projects : Projects (E := Ten ℝ) (ke (show0 e).cap) (canonE (show0 e).cap) :=
  PanelAPI.projectsE h.cap

theorem admitted (hv : (east e).Ext (height e) v) :
    Admitted e.θ (show0 e).cap (chart e v) :=
  let ⟨a, b, _, c⟩ := h.projects.iso (lower_iso h.tall hv.iso) hv.per
  ⟨a, b, fun t => c t trivial⟩

theorem fit (hv : (east e).Ext (height e) v) : Respectable (chart e v) :=
  lower_iso h.reaches (h.admitted hv).iso

theorem mirrors (hv : (east e).Ext (height e) v) (t) :
    EqOn (v t) (chart e v t) (ke (show0 e).cap) :=
  ((h.projects.iso (lower_iso h.tall hv.iso) hv.per).2.2.1 t trivial).symm

theorem twin (hv : (east e).Ext (height e) v) :
    EqOn v.uncurry (chart e v).uncurry (east e).active :=
  fun _ hz => h.mirrors hv _ (h.within_ke hz)

theorem origin_chart (hv : (east e).Ext (height e) v) (hz : v = (east e).u) :
    chart e v = (show0 e).v := by
  subst v
  have high : 3+1 ≤ e.θ.pitch := by have := h.sound; unfold Turf.pitch Turf.cash Turf.sound at *; omega
  have c := (cd3 (h.stable hv)).continuous
  have c' := (iso_cd high h.union.iso).continuous
  funext t
  refine (h.projects.ext (hv.per t trivial) (slice c t)
    (h.union.per t trivial) (slice c' t) ?_).trans (h.union.canon t)
  intro x hx
  have hm := h.expand.reference.closure c c' (h.ke_closure (a := tx t x) (by simpa))
  simpa only [uncurry_tx] using hm

variable (c : Circuit e ξ u v)
include c

theorem studio_guard [Stability] :
    StudioE (show0 e).east ξ (show0 e).cap (chart e v) ⊤ (show0 e).P ∧
    Guard e.θ (show0 e).east ξ (show0 e).cap (chart e v) (show0 e).P := by
  have hs : Extension.Safe e.θ (show0 e).cap (show0 e).P 100 (show0 e).east ξ v :=
    ⟨by norm_num; exact studio100 c.studio, c.guard, h.stable c.ext, c.ext.per, c.periodic⟩
  have hc := Stability.congr le_rfl hs (h.fit c.ext) (h.admitted c.ext).per c.replay
    (h.mirrors c.ext)
  exact ⟨{ hc.studio with setup := c.studio.setup }, hc.guard⟩

theorem new_green : Green (east e) (chart e v) := by
  intro z hz
  have he := (h.twin c.ext).closure (cd3 (h.stable c.ext)).continuous
    (cd3 (h.fit c.ext)).continuous hz
  rw [← he]
  exact c.green z hz

theorem rim_short {z} (hz : radF (sp z) ∈ Icc 0.123 0.130) :
    (chart e v).uncurry z = (across u).uncurry z :=
  edge (fun _ hx => ((h.twin c.ext) (h.straddles hx).1).symm.trans (c.rim (h.straddles hx)))
    (cd3 (h.fit c.ext)).continuous (fun _ => c.packet.cont) hz

theorem rim_du (d : Bypass e ξ u v du dv η) {z} (hz : radF (sp z) ∈ Icc 0.123 0.130) :
    (chart e dv).uncurry z = (dAcross u du).uncurry z :=
  edge (fun _ hx => ((h.twin d.ext) (h.straddles hx).1).symm.trans (d.rim (h.straddles hx)))
    (cd3 (h.fit d.ext)).continuous (fun _ hx => c.packet.cont_du hx d.along) hz

variable [ClipAPI] [LapAPI]

/-- The clipped equation holds through the closed chamber. On the
collar the input equation vanishes by compatibility; other than for
this step we keep everything clipped. -/
theorem solved : EqOn ((east e).F ξ (chart e v)).uncurry 0 (closure (east e).active) :=
  (((h.eavesdrop ξ).eval (h.twin c.ext) (Ha.clip (east e).γ)).symm.trans
    (c.rub.rhs_zero (fun _ hz => by rw [h.fog]; exact c.packet.cast (h.radius_closed hz)))).closure
    (eval_cont _ (h.east_shape ξ) (h.fit c.ext)) continuous_const

theorem solved_du (d : Bypass e ξ u v du dv η) :
    EqOn ((east e).dF ξ (chart e v) (chart e dv) η).uncurry 0 (closure (east e).active) :=
  (((h.eavesdrop ξ).deval (h.twin c.ext) (Ha.clip (east e).γ) (h.twin d.ext) η).symm.trans
    (d.rub.rhs_zero (fun _ hz => by
      rw [h.fog]; exact c.packet.cast_du (h.radius_closed hz) d.along))).closure
    (deval_cont _ (h.east_shape ξ) (h.fit c.ext) (h.fit d.ext) _) continuous_const

/-- All ingredients of the short-rim transfer. -/
theorem transfer : Transfer (show0 e).east ξ (show0 e).cap u (chart e v) where
  tunnel := c.packet.tunnel
  rim t x hx := by
    simpa using! h.rim_short c (z := tx t x) (by simpa)
  solves t x hx := by
    have hz := h.ke_closure (a := tx t x) (by simpa)
    have hg := h.new_green c
    rw [← h.scene, c.packet.trail_zero _ hx.1]
    have he := (hg.clip h.expand.equipped.2 ξ).eval
      (t := t) (x := x) (by simpa using hg _ hz)
    exact he.symm.trans (by simpa using! h.solved c hz)

theorem tangent (d : Bypass e ξ u v du dv η) :
    Tangent (show0 e).east ξ (show0 e).cap u (chart e v) du (chart e dv) η where
  rim t x hx := by
    simpa using! h.rim_du c d (z := tx t x) (by simpa)
  solves t x hx := by
    have hz := h.ke_closure (a := tx t x) (by simpa)
    have hg := h.new_green c
    rw [← h.scene, c.packet.trail_du d.along _ hx.1]
    have he := (hg.clip h.expand.equipped.2 ξ).deval (v := chart e dv) (ξ := η)
      (t := t) (x := x) (by simpa using hg _ hz)
    exact he.symm.trans (by simpa using! h.solved_du c d hz)

variable [Stability] [Coupling]

/-- Invocation of overlap uniqueness, including its linearized form.
This is where we obtain the match on the full rim. -/
theorem pairing : Pairing (show0 e).east ξ (show0 e).cap u (chart e v) :=
  Coupling.pairing (cipher100 c.packet.cipher) (studio100 (h.studio_guard c).1)
    c.packet.iso (h.fit c.ext) c.packet.periodic c.replay c.packet.good
    (h.transfer c) c.packet.zero

theorem variation (d : Bypass e ξ u v du dv η) :
    Variation (show0 e).east ξ (show0 e).cap u (chart e v) du (chart e dv) η :=
  Coupling.variation (cipher100 c.packet.cipher) (studio100 (h.studio_guard c).1)
    c.packet.iso (h.fit c.ext) c.packet.periodic c.replay c.packet.good
    d.along.iso (h.fit d.ext) (h.pairing c) c.packet.zero
    (h.tangent c d) d.along.zero

end Pilot

/-! ## Delivery -/

@[instance_reducible]
def makeEast : East := ⟨fun e => (galleon e).arc.map (chart e)⟩

attribute [local instance] makeEast

variable [PanelAPI] [RegAPI] [Micro.ParaPhysAPI] [Weld.API] [StageAPI]

namespace Pilot

variable {e : Cal.Env} (h : Pilot e)
include h

variable {p : Hy (Cue e)} {s : Lance e}

theorem sails : (galleon e).Run 4 (East.reserve e.θ) .east := h.galleon_primed.run

theorem galleon_ext (hp : CueIn 4 p) :
    Ev ((east e).Ext (height e) ((galleon e).arc.fn p)) :=
  (h.sails.atCue p hp).exact.mono (·.patch.ext)

theorem galleon_per (hp : CueIn 4 p) :
    Ev (((galleon e).arc.fn p).Per univ) :=
  (h.galleon_ext hp).mono (·.per)

theorem lance_ext (hp : CueIn 4 p) (hs : s.Safe) :
    Ev ((east e).Ext (height e) (hit (galleon e).arc p s)) :=
  (h.sails.lance hp hs).mono (·.patch.ext)

theorem installed_origin : Ev ((Door.frame e).fn 0 = Album.Base.zero e) := by
  filter_upwards [h.galleon_ext (cue_zero e h.sails.radius), h.origin,
    h.sails.origin, h.incline.origin] with _ hx h0 ho hi
  have ha : ((Album.guide e).pre (CutD.tilt e)).fn 0 = Album.Base.zero e := by
    change Album.Base.zero e + pulse.σ • Album.Base.beam e ((CutD.tilt e).fn 0) = _
    rw [hi, map_zero, smul_zero, add_zero]
  refine Prod.ext h0 (Prod.ext (congrArg Album.xi ha)
    (Prod.ext ((h.origin_chart hx ho.1).trans h.zero_v.symm) (congrArg Album.knobs ha)))

theorem installed_scope :
    Eyepatch (East.zone (show0 e).cap) (East.clean e) (show0 e).v
      ((Door.frame e).map Album.v)
      (((Album.guide e).pre (CutD.tilt e)).map Album.v) 4 := by
  rw [← h.expand.zone]
  change Eyepatch _ _ _ ((galleon e).arc.map (chart e)) _ _
  refine h.sails.scope h.expand.equipped.2.open_active (Subset.refl _) h.clear_clean
    (Nat.sub_le ..) _ Album.v h.expand.reference
    (fun _ _ _ => rfl) h.zero_v _ (fun _ hp => (h.galleon_ext hp).mono h.twin) ?_
  intro p hp s hs
  simp only [← hit_point, hit_map]
  exact (h.lance_ext hp (fair hs).safe).mono h.twin

variable [ClipAPI]

theorem circuit (hp : CueIn 4 p) :
    Ev (Circuit e ((galleon e).dial.fn p) ((sent e).fn p) ((galleon e).arc.fn p)) := by
  have ar := h.sails.atCue p hp
  have guard := h.expand.guarded _ _ (h.sails.forecast hp) ar.stable
  filter_upwards [h.comes hp, h.tunnel hp, h.sails.rub h.east_intake hp, h.sails.overlap_eq hp,
    guard, ar.exact, h.sails.green hp] with _ hc ht hr ho hg he hv
  exact ⟨⟨hc, ht, h.union.cipher⟩, hr, ho, hg.1, hg.2, he.patch.ext, hv,
    h.expand.period ▸ he.per⟩

variable [LawAPI]

theorem bypass (hp : CueIn 4 p) (hs : s.Safe) :
    Ev (Bypass e ((galleon e).dial.fn p) ((sent e).fn p) ((galleon e).arc.fn p)
      (hit (sent e) p s) (hit (galleon e).arc p s) (hit (galleon e).dial p s)) := by
  filter_upwards [h.along hp hs, h.sails.rub_lance h.east_intake hp hs,
    h.sails.overlap_lance hp hs, h.lance_ext hp hs] with _ hd hr ho hx
  have he : (galleon e).raw = forward e := rfl
  rw [he, forward_hit] at hr ho
  exact ⟨hd, hr, ho, hx⟩

variable [LapAPI] [Stability] [Coupling]

theorem route (hp : CueIn 4 p) (hs : s.Safe) :
    Ev (Route (((Door.frame e).fn p).run (show0 e).toRun) (hit (Door.frame e) p s) ∧
      ∀ t, (hit (Door.frame e) p s).v (t + (show0 e).P) =
        (hit (Door.frame e) p (spinBy .east s)).v t) := by
  filter_upwards [h.circuit hp, h.bypass hp hs, h.sails.echo_lance hp hs] with _ c d he
  constructor
  · have a := h.admitted d.ext
    have w := h.variation c d
    cases s <;> exact ⟨a, w⟩
  intro t
  rw [← h.expand.period]
  cases s <;> exact project_time _ (he t)

theorem installed : Passage (show0 e).toRun (Door.frame e) 4 where
  jets := by
    have he : Ev (∀ p ∈ disc e 4, ((galleon e).arc.fn p).Per univ) :=
      ev_forall.mpr fun p => ev_imp.mpr fun hp => h.galleon_per (in_disc.mp hp)
    exact (h.sails.jets.and he).mono fun ⟨j, hp⟩ => project_jets _ h.tall Metric.isOpen_ball j hp
  poly p hp := project_poly _ h.tall (h.galleon_per hp) (h.sails.atCue p hp).poly
  passport _ hp :=
    (h.circuit hp).mono fun c =>
      ⟨h.admitted c.ext, (h.studio_guard c).1, (h.studio_guard c).2, c.replay, h.pairing c⟩
  vel _ hp := ev_forall.mpr fun v => h.route (s := .tangent v) hp trivial
  nil _ hp z hz i := ev_forall.mpr fun w => h.route (s := .nil z i w) hp hz

end Pilot

theorem provideEast
    [Requested] [LandingAPI] [Piano.API] [Album.Film] [FixM.API]
    [Cal.SiteCore] [Cal.SiteData] [Stage] [Port.Control.RenderBaseAPI] [StoryAPI] [LatchAPI]
    [ClipAPI] [LawAPI] [LapAPI] [Stability] [Coupling] :
    East.API where
  origin he := (pilot he).installed_origin
  passage he := (pilot he).installed
  scope he := (pilot he).installed_scope

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Next.Sail.makeEast
  Stabilization.Branching.Stab.Laser.Next.Sail.provideEast

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Sail
