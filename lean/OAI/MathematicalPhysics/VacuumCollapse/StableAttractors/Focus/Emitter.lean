module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondKernelRelay
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondLobbyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Door.SecondKernelRoute
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Conic.Jac
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorJacExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSupported

/-!
# Emission identity, geometric setup

For an individual packet, construct the forcing pulse as a test on the
clear domain of the relay. Check the no-contact rules for kernel analysis.
Set up the two cutoff parameters, the error functional, the correction
reading, and the integral transform for the regularized packet.

Roadmap (see also `Emission`):

* For one `Emitter`, the goal is to understand certain readings of its `burst`:
  this is the smooth forcing change of interest, compactified using a taper
  on the packet near terminal time. (That taper won't affect kernel identification.)
* The identity for a member of its `Audience` splits the reading plus the
  correction sound into an emission term (`shot`) and an error (`noise`),
  depending on ball and tube cutoffs. See `Audience.identity`. We also prove
  `Audience.sound_limit` removing those cutoffs on the sound.
* `Audience.shot_transform`: scalar product integral with shot (before
  weak limit) as integral in sending label of z times a ray integral.
* `Emission` handles both shot and noise limits: thus the corrected
  reading is exactly an integrated kernel.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open Set Filter Topology MeasureTheory Kernel Veil ER Weak Control
open scoped Accelerate

variable {c : Source.Config} {j : Job c}

/-- One device. `z` is its signal, `h` its hollow correction; the combination
is known to have a smooth extension `force` (typically total forcing change)
locally on the scene. -/
structure Emitter (j : Job c) where
  v : j.Venue
  R : ℝ
  i : j.Id
  hj : Ground j
  hv : v.Central R
  z : Pt → ℝ
  smooth : COn ⊤ z {x | Label x}
  sup (x) : Label x → z x ≠ 0 → dist x (j.beam i).o ≤ j.w
  h : TenF
  hollow : Hollow j i h
  force : TenF
  reg : COn ⊤ force j.arena
  eqn (x) : x ∈ scene v i → x ∈ j.arena → x ∉ Control.axis j i →
    force x =
      accel (j.base.pull x) (packet j.G (j.beam i) (8*j.w) z x) -
      j.base.ice.linF j.base.pull h x

namespace Emitter

variable (e : Emitter j)

/- Terminology for the geometry (all widths in units of j.w).

* Labels: near (1), desk (2), mid (8), wide (32); can fire in the wide cone.
  `patch` = spacetime swept by the forward rays from the near labels.
* `core` contains the singular axis segment (`singular`) and support of h.
* `screen` = patch ∪ core, in `stage` (scene with mid beam width).
  The stage lies in the clear domain; screen also compact, times in one slot.
* For a direct listener in our `Audience`, either here (on this device's desk)
  or far; in either case, no contact with wide emitted rays except possibly
  here at simultaneous emission.
-/

abbrev b := j.beam e.i
abbrev a := e.b.a
abbrev tv := j.tv e.i
abbrev core := e.b.core e.v.T
abbrev singular := Control.axis j e.i
abbrev port := j.port e.i
abbrev fire := e.a.fire j.G
abbrev near := Labels e.b.o j.w
abbrev mid := Labels e.b.o (8*j.w)
abbrev wide := Labels e.b.o (32*j.w)
abbrev stage := scene e.v e.i

include e

lemma good : j.root.Good := e.hj.deck.good

section Mask

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Mask (off onSet : Set E) where
  val : E → ℝ
  range (x) : val x ∈ Icc 0 1
  reg (x) : CAt ⊤ val x
  zero {x} : x ∈ off → val =ᶠ[𝓝 x] 0
  one {x} : x ∈ onSet → val =ᶠ[𝓝 x] 1

def mask [FiniteDimensional ℝ E] {A B : Set E}
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) : Mask A B :=
  Classical.choice <| by
    obtain ⟨f, h0, h1, hr⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
      (modelWithCornersSelf ℝ E) (n := ⊤) hA hB hd
    exact ⟨⟨f, hr, fun _ => f.contMDiff.contDiff.contDiffAt,
      fun hx => h0.filter_mono (nhds_le_nhdsSet hx),
      fun hx => h1.filter_mono (nhds_le_nhdsSet hx)⟩⟩

end Mask

lemma relay [c.Ready] : j.root.Relay e.R := e.good.relay e.hv.lobby

lemma pos : 0 < j.w := e.hv.pos

lemma beam : e.b.Good j.G j.arena (32*j.w) := e.hv.beam e.i

lemma w2 : j.w < 2*j.w := by linarith only [e.pos]
lemma desk8 : 2*j.w < 8*j.w := by linarith only [e.pos]
lemma mid32 : 8*j.w < 32*j.w := by linarith only [e.pos]
lemma desk32 : 2*j.w ≤ 32*j.w := (e.desk8.trans e.mid32).le
lemma w8 : j.w < 8*j.w := e.w2.trans e.desk8
lemma w32 : j.w ≤ 32*j.w := e.w2.le.trans e.desk32

lemma beam8 : e.b.Good j.G j.arena (8*j.w) := e.beam.mono e.mid32.le
lemma beam1 : e.b.Good j.G j.arena j.w := e.beam8.mono e.w8.le
lemma near_mid : e.near ⊆ e.mid := labels_mono e.w8.le
lemma mid_wide : e.mid ⊆ e.wide := labels_mono e.mid32.le
lemma near_wide : e.near ⊆ e.wide := e.near_mid.trans e.mid_wide

variable {x y : Pt} {t : ℝ}

/-! ### Screen and burst -/

def last : Set Pt := e.b.tube j.G (32*j.w) ∩ {x | x 0 = e.b.hi}

/-- Cut off shortly before the terminal slice. -/
def stop : Mask e.last (closure j.arena) := mask
  (e.beam.tube_closed.inter (isClosed_eq (continuous_apply _) continuous_const))
  isClosed_closure
  (disjoint_left.2 fun _ hx ha => (e.beam.time_lt hx.1 ha).ne hx.2)

lemma pos_core (ht : |t-e.tv| ≤ 32*j.w) : e.a.pos t ∈ interior e.core := by
  rw [← Axis.lab_zero]
  apply e.hv.core_interior
  simpa [radius] using ht.trans_lt e.hv.narrow_T

lemma singular_core : e.singular ⊆ interior e.core := by
  rintro _ ⟨t, ht, rfl⟩
  exact e.pos_core (le_trans ht e.w32)

lemma core_arena : e.core ⊆ interior j.arena := fun _ hx => (e.hv.core _ hx).1

lemma core_compact : IsCompact e.core := e.hv.core_compact _

lemma core_tube : e.core ⊆ Cyl.tube e.R :=
  fun _ hx => e.hv.local_core ⟨e.i, 0, by rwa [j.echo_zero]⟩

lemma core_clear [c.Ready] : e.core ⊆ j.root.clear :=
  fun _ hx => e.hv.lobby.clear e.good (e.core_tube hx)

lemma stage_big : e.stage ⊆ e.b.scene j.G e.v.T (32*j.w) :=
  union_subset_union (Beam.tube_mono e.mid32.le) subset_rfl

lemma stage_clear [c.Ready] : e.stage ⊆ j.root.clear := e.stage_big.trans
  (union_subset (e.hv.clear e.hj.deck e.i) e.core_clear)

def line (r : ℝ) := e.a.pos '' {t | |t-e.tv| ≤ r}

lemma compact_line {r} (hr : r ≤ 32*j.w) : IsCompact (e.line r) :=
  (isCompact_closedBall e.tv r).image_of_continuousOn <| fun _ ht =>
    (e.beam.axis _ (le_trans ht hr)).pos_reg.continuousAt.continuousWithinAt

lemma singular_compact : IsCompact e.singular :=
  e.compact_line e.w32

lemma h_core : tsupport e.h ⊆ interior e.core := by
  have hr : 8*j.w ≤ 2*e.v.half := by linarith only [e.pos, e.hv.tiny]
  apply Subset.trans _ (e.hv.spot_core hr)
  apply closure_mono
  intro y hy
  rw [e.hv.spot_iff hr]
  have h := e.hollow.support y hy
  exact ⟨h.1.trans_lt e.w8, h.2.trans_lt (by linarith only [e.pos])⟩

lemma h_time (hx : x ∈ tsupport e.h) : |x 0-e.tv| ≤ j.w :=
  closure_minimal (t := {x : Pt | |x 0-e.tv| ≤ j.w}) (fun _ hy => (e.hollow.support _ hy).1)
    (isClosed_le (((continuous_apply _).sub continuous_const).abs) continuous_const) hx

omit e in
lemma wave_congr {φ ψ : TenF} (h : φ =ᶠ[𝓝 x] ψ) (L : Wave.LinearEq IdS) :
    wave L φ x = wave L ψ x := by
  rw [wave, wave, pds_congr _ h, (L x).acc_congr h]

omit e in
lemma wave_zero {φ : TenF} (h : φ =ᶠ[𝓝 x] 0) (L : Wave.LinearEq IdS) : wave L φ x = 0 := by
  rw [wave_congr h, wave]
  simp only [Fin.isValue, Wave.Coeff.acc_zero, sub_zero]
  exact pds_const_of_ne_nil _ (by simp) _

lemma regular (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) : Conic.Regular e.a j.G x t :=
  ⟨hx.1, e.beam.launch hx, e.beam.clear _ hx _ ht,
    fun h => ⟨_, e.beam.decodes _ hx _ ht h⟩⟩

lemma fire_reg (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) :
    CAt ⊤ (Function.uncurry e.fire) (x, t) :=
  (e.regular hx ht).clear.fire_reg (e.beam.launch hx)

lemma fire_self (hx : x ∈ e.wide) : e.fire x (x 0) = e.a.pos (x 0) :=
  (e.regular hx (e.beam.lt_hi hx).le).clear.fire_self

lemma hit (hx : Label x) (t) : (e.port x).hit j.root.glass t = e.fire x t :=
  j.port_hit e.i hx t

lemma time (x) : (e.port x).time = x 0 := j.port_time _ x

lemma exit [c.Ready] (hx : x ∈ e.wide) : j.root.Exit (e.port x) e.b.hi := by
  rw [Station.Exit, e.time, e.hit hx.1]
  exact ⟨hx.1.ne, e.beam.lt_hi hx, e.hv.segment e.hj.deck hx le_rfl, e.hv.terminal e.hj.deck hx⟩

lemma port_reg (hx : x ∈ e.wide) : CAt ⊤ e.port x :=
  ((e.beam.launch hx).pos_reg.comp x (contDiffAt_apply ℝ ℝ 0 x)).prodMk
    (X.tailL 3).contDiff.contDiffAt

abbrev jac := Conic.jacFire e.a j.G

lemma jac_eq (ht : t ≠ x 0) :
    e.jac x t = Conic.jacReg e.a j.G x t * (t - x 0)^2 := by
  rw [Conic.jacReg, ite_eq_right ht, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr ht))]

lemma jac_pos (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) (hne : t ≠ x 0) :
    0 < e.jac x t := by
  rw [e.jac_eq hne]
  exact mul_pos (Conic.reg_pos (e.regular hx ht)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

lemma jac_reg (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) (hne : t ≠ x 0) :
    CAt ⊤ (Function.uncurry e.jac) (x, t) := by
  have hg : CAt ⊤ (fun y => y.2 - y.1 0) (x, t) :=
    contDiffAt_snd.sub ((contDiffAt_apply ℝ ℝ 0 _).comp _ contDiffAt_fst)
  refine ((Conic.reg_smooth (e.regular hx ht)).mul (hg.pow 2)).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually_ne (sub_ne_zero.mpr hne)] with y hy
  exact e.jac_eq (sub_ne_zero.mp hy)

/-- Packet acceleration, with terminal cutoff. -/
def castPacket (y) :=
  e.stop.val y • accel (j.base.pull y) (packet j.G e.b (8*j.w) e.z y)

lemma cast_fire (hx : x ∈ e.mid) (ht : t ∈ Ioc (x 0) e.b.hi) :
    e.castPacket (e.fire x t) = e.stop.val (e.fire x t) •
      (e.z x / e.jac x t) • j.root.beam (e.port x) t := by
  have hp : e.fire x t ∈ e.b.punct j.G (8*j.w) := Beam.fire_punct hx ht.2 ht.1.ne'
  have hd : e.b.dec (e.fire x t) = x := e.beam8.dec_fire hx ht.2 ht.1.ne'
  have htime : e.fire x t 0 = t := Axis.fire_time ..
  rw [castPacket, packet]
  rw [hd, htime, ite_eq_left ⟨hp, ht.1⟩, (accel_linear _).map_smul, Station.beam, e.hit hx.1]
  rfl

lemma cast_support (hy : e.castPacket y ≠ 0) :
    ∃ x ∈ e.near, y 0 ∈ Ioc (x 0) e.b.hi ∧ e.fire x (y 0) = y := by
  rw [castPacket, packet] at hy
  split at hy
  next hp =>
    refine ⟨_, ⟨(e.beam8.mem hp.1).1, e.sup _ (e.beam8.mem hp.1).1 ?_⟩,
      ⟨hp.2, hp.1.1⟩, e.beam8.fire_dec hp.1⟩
    intro hz
    rw [hz, zero_div, zero_smul, (accel_linear _).map_zero, smul_zero] at hy
    exact hy rfl
  · rw [(accel_linear _).map_zero, smul_zero] at hy
    exact (hy rfl).elim

def rays : Set (Pt × ℝ) := {w | w.1 ∈ e.near ∧ w.2 ∈ Icc (w.1 0) e.b.hi}

lemma positive (hx : x ∈ e.wide) : 0 < x 0 :=
  (e.hv.on_side e.hv.toSeams (i := e.i) ((labels_time hx).trans e.hv.narrow_T.le)).1

lemma rays_compact : IsCompact e.rays := by
  have he : e.rays = (e.near ×ˢ Icc 0 e.b.hi) ∩ {w | w.1 0 ≤ w.2} :=
    Set.ext fun _ => ⟨fun h =>
      ⟨⟨h.1, (e.positive (e.near_wide h.1)).le.trans h.2.1, h.2.2⟩, h.2.1⟩,
      fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩
  rw [he]
  exact ((labels_compact ..).prod isCompact_Icc).inter_right
    (isClosed_le ((continuous_apply _).comp continuous_fst) continuous_snd)

def patch := Function.uncurry e.fire '' e.rays

lemma patch_compact : IsCompact e.patch :=
  e.rays_compact.image_of_continuousOn <| fun _ hw =>
    (e.fire_reg (e.near_wide hw.1) hw.2.2).continuousAt.continuousWithinAt

lemma cast_patch : tsupport e.castPacket ⊆ e.patch := by
  apply closure_minimal _ e.patch_compact.isClosed
  intro y hy
  obtain ⟨x, hx, ht, h⟩ := e.cast_support hy
  exact ⟨(x, y 0), ⟨hx, Ioc_subset_Icc_self ht⟩, h⟩

lemma cast_reg [c.Ready] (hy : y ∉ e.singular) : CAt ⊤ e.castPacket y := by
  refine contDiffAt_of_tsupport fun hm => ?_
  obtain ⟨⟨x, t⟩, ⟨hx, hl, hr⟩, he⟩ := e.cast_patch hm
  change x ∈ e.near at hx
  change x _ ≤ t at hl
  change t ≤ _ at hr
  change e.fire x t = y at he
  have ht : t = y 0 := he ▸ (Axis.fire_time ..).symm
  subst t
  have hw := e.near_wide hx
  have lt : x 0 < y 0 := hl.lt_of_ne (by
    intro h
    rw [← h, e.fire_self hw] at he
    exact hy ⟨_, labels_time hx, he⟩)
  have stop : y 0 < e.b.hi := hr.lt_of_ne (by
    intro h
    apply notMem_tsupport_iff_eventuallyEq.mpr _ hm
    filter_upwards [e.stop.zero (x := y) ⟨⟨hr, x, hw, he⟩, h⟩] with y' hy'
    rw [castPacket, hy', Pi.zero_apply, zero_smul, Pi.zero_apply])
  have hp : y ∈ e.b.punct j.G j.w := ⟨hr, x, hx, he, lt.ne'⟩
  have hd : e.b.dec y = x :=
    (congrArg e.b.dec he.symm).trans (e.beam1.dec_fire hx hr lt.ne')
  subst x
  have hd := e.beam1.dec_reg hp
  have ht : CAt ⊤ (fun y : Pt => y 0) y := contDiffAt_apply ..
  have hb := e.relay.beam (e.exit hw) (y 0) ⟨(e.time _).trans_le lt.le, hr⟩
  have hg := ((e.smooth _ hw.1).comp y hd).div
    ((e.jac_reg hw hr lt.ne').comp y (hd.prodMk ht)) (by exact (e.jac_pos hw hr lt.ne').ne')
  refine ((e.stop.reg y).smul (hg.smul (hb.comp y
    (((e.port_reg hw).comp y hd).prodMk ht)))).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp (e.beam8.punct_interior e.w8 hp stop),
    (e.beam1.phase_reg hp).continuousAt.eventually_lt ht.continuousAt lt] with u hu lt
  have h := e.cast_fire (e.beam8.mem hu) ⟨lt, hu.1⟩
  rw [show e.fire _ _ = u from e.beam8.fire_dec hu] at h
  exact h

/-- Single-device pulse. -/
def burst (y : Pt) : Ten ℝ := by
  classical
  exact if y ∈ e.singular then e.force y
    else e.castPacket y - wave j.root.strings e.h y

lemma burst_off (hy : y ∉ e.singular) :
    e.burst y = e.castPacket y - wave j.root.strings e.h y := by
  rw [burst, ite_eq_right hy]

lemma burst_eq [c.Ready] (hy : y ∈ e.stage) (ha : y ∈ j.arena) :
    e.burst y = e.force y := by
  by_cases hs : y ∈ e.singular
  · rw [burst, ite_eq_left hs]
  have he : e.stop.val y = 1 := (e.stop.one (subset_closure ha)).eq_of_nhds
  rw [e.burst_off hs, castPacket, he, one_smul, e.eqn y hy ha hs]
  exact congrArg (_ - ·)
    (e.relay.frozen e.h (e.stage_clear hy) ((e.hollow.smooth y hs).lower (by simp))).symm

lemma burst_cast (hy : y ∉ interior e.core) : e.burst =ᶠ[𝓝 y] e.castPacket := by
  have hs : y ∉ e.singular := fun h => hy (e.singular_core h)
  have hz : e.h =ᶠ[𝓝 y] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp fun h => hy (e.h_core h)
  filter_upwards [e.singular_compact.isClosed.isOpen_compl.mem_nhds hs,
    hz.eventually_nhds] with z h hz
  rw [e.burst_off h, wave_zero hz, sub_zero]

lemma burst_reg [c.Ready] (y) : CAt ⊤ e.burst y := by
  by_cases hy : y ∈ interior e.core
  · have ha := fun {z} hz => interior_subset (e.core_arena (a := z) hz)
    refine (e.reg y (ha (interior_subset hy))).congr_of_eventuallyEq ?_
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with z hz
    exact e.burst_eq (Or.inr hz) (ha hz)
  have hs : y ∉ e.singular := fun h => hy (e.singular_core h)
  exact (e.cast_reg hs).congr_of_eventuallyEq (e.burst_cast hy)

def screen := e.patch ∪ e.core

lemma screen_compact : IsCompact e.screen := e.patch_compact.union e.core_compact

lemma burst_screen : tsupport e.burst ⊆ e.screen := by
  apply closure_minimal _ e.screen_compact.isClosed
  intro y hy
  by_cases hi : y ∈ interior e.core
  · exact Or.inr (interior_subset hi)
  exact Or.inl (e.cast_patch (subset_closure (fun h => hy ((e.burst_cast hi).eq_of_nhds.trans h))))

lemma screen_stage : e.screen ⊆ e.stage := by
  apply union_subset_union _ subset_rfl
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  exact Beam.fire_mem (e.near_mid hx) ht.2

lemma screen_slot (hy : y ∈ e.screen) : y 0 ∈ Ioo 0 j.root.L := by
  rcases hy with ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ | hy
  · change e.fire x t 0 ∈ _
    rw [show e.fire x t 0 = t from Axis.fire_time ..]
    exact ⟨(e.positive (e.near_wide hx)).trans_le ht.1, ht.2.trans_lt (e.hv.end_hi _)⟩
  · exact e.hv.on_side e.hv.toSeams (e.hv.core_time hy)

lemma screen_clear [c.Ready] : e.screen ⊆ j.root.clear :=
  e.screen_stage.trans e.stage_clear

lemma burst_test [c.Ready] : Test j.root.clear e.burst :=
  ⟨contDiff_iff_contDiffAt.mpr e.burst_reg,
    e.screen_compact.of_isClosed_subset (isClosed_tsupport _) e.burst_screen,
    e.burst_screen.trans e.screen_clear⟩

/-! ### Listeners -/

lemma vertex (hx : x ∈ e.wide) : (e.port x).1 ∈ j.vertices (32*j.w) :=
  Job.pos_vertices (labels_time hx)

lemma outlet (hx : x ∈ e.wide) : j.root.Outlet e.R (e.port x) :=
  (e.hv.ordinary e.i _ hx).2

abbrev desk := Labels e.b.o (2*j.w)

lemma desk_wide : e.desk ⊆ e.wide := labels_mono e.desk32

variable (m : j.root.Listener) (q : Port)

def Here := m = none ∧ ∃ y ∈ e.desk, q = e.port y

structure Far : Prop where
  time : ¬ |q.time-e.tv| ≤ 32*j.w
  hit : ∀ t ≤ q.time, q.hit j.root.glass t ∉ e.b.scene j.G e.v.T (32*j.w)

structure Audience : Prop where
  allow : m.Allowed e.R q
  vertex : m = none → q.1 ∈ j.vertices (32*j.w)
  where_ : m = none → e.Here m q ∨ e.Far q

variable {m q}

lemma audience_here (hy : y ∈ e.desk) : e.Audience j.root.direct (e.port y) :=
  ⟨fun _ => (e.hv.ordinary _ _ (e.desk_wide hy)).1,
    fun _ => e.vertex (e.desk_wide hy), fun _ => Or.inl ⟨rfl, y, hy, rfl⟩⟩

lemma audience_some (r) (q) : e.Audience (some r) q :=
  by constructor <;> intro h <;> cases h

lemma fire_clear [c.Ready] (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) :
    e.fire x t ∈ j.root.clear :=
  e.hv.clear e.hj.deck _ (Beam.fire_mem hx ht)

lemma fire_time (x t) : e.fire x t 0 = t := Axis.fire_time ..

lemma vertex_only (hx : x ∈ e.wide) (ht : t ≤ e.b.hi)
    {u} (hu : |u-e.tv| ≤ 32*j.w) (he : e.fire x t = e.a.pos u) : t = x 0 := by
  by_contra hn
  apply e.beam.noVertex _ hu
  rw [← he]
  exact Beam.fire_punct hx ht hn

lemma sync (hx : x ∈ e.wide) (hy : y ∈ e.wide) (ht : t ≤ e.b.hi)
    (he : e.fire x t = e.fire y t) : x 0 = y 0 := by
  by_cases h : t = y 0
  · subst t
    rw [e.fire_self hy] at he
    exact (e.vertex_only hx ht (labels_time hy) he).symm
  by_cases g : t = x 0
  · subst t
    rw [e.fire_self hx] at he
    exact e.vertex_only hy ht (labels_time hx) he.symm
  exact congrArg (· 0) (((e.beam.dec_fire hx ht g).symm.trans (congrArg _ he)).trans
    (e.beam.dec_fire hy ht h))

variable {e}

lemma Here.pos (hh : e.Here m q) : q.1 = e.a.pos q.time := by
  obtain ⟨_, y, _, rfl⟩ := hh
  rw [e.time]
  rfl

lemma Here.time (hh : e.Here m q) : |q.time-e.tv| ≤ 2*j.w := by
  obtain ⟨_, y, hy, rfl⟩ := hh
  rw [e.time]
  exact labels_time hy

lemma Here.avoid (hh : e.Here m q) (hx : x ∈ e.wide) (ht : t ≤ e.b.hi)
    (hne : x 0 ≠ q.time) : e.fire x t ≠ q.1 := by
  intro he
  have h : t = q.time := (e.fire_time x t).symm.trans (congrArg (· 0) he)
  exact hne ((e.vertex_only hx ht (hh.time.trans e.desk32) (he.trans hh.pos)).symm.trans h)

namespace Audience

variable (ha : e.Audience m q)
include ha

lemma here (hm : m = none) (ht : |q.time-e.tv| ≤ 32*j.w) : e.Here m q :=
  (ha.where_ hm).resolve_right (fun h => h.time ht)

lemma clear (hx : x ∈ e.wide) (hn : m = none → x 0 ≠ q.time) :
    m.Clear (e.port x) q := by
  intro hm
  have ht : (e.port x).time ≠ q.time := by rw [e.time]; exact hn hm
  exact ht.lt_or_gt.imp_left (e.hv.ch _ (e.vertex hx) _ (ha.vertex hm))

variable [c.Ready]

lemma contact (hx : x ∈ e.wide) (hn : m = none → x 0 ≠ q.time)
    (hm : m = none) : ¬ j.root.Contact (e.port x) q := by
  intro hc
  have ho := e.outlet hx
  have hi := ha.allow hm
  obtain ⟨t, ht, hr, he⟩ := (e.hv.lobby.contact_iff e.good ho.rad.le ho.ne hi.rad.le hi.ne).mp hc
  have ht' := hr.trans (e.hv.port_after e.hj.deck hx).le
  rw [e.hit hx.1] at he
  rcases ha.where_ hm with ⟨_, y, hy, rfl⟩ | hf
  · rw [e.hit hy.1] at he
    exact hn hm ((e.sync hx (e.desk_wide hy) ht' he).trans (e.time _).symm)
  · apply hf.hit _ ht.2
    rw [← he]
    exact Or.inl (Beam.fire_mem hx ht')

lemma no_front (ht : |t-e.tv| ≤ 32*j.w)
    (hn : e.Here m q → e.a.pos t ≠ q.1) :
    ∀ ξ, ¬ PWF m.family q (e.a.pos t) ξ := by
  obtain ⟨x, hx, rfl⟩ := labels_times e.beam.center ht
  apply e.relay.start ha.allow (e.outlet hx)
  apply ha.clear hx
  intro hm he
  rw [he] at ht hn
  have hh := ha.here hm ht
  exact hn hh hh.pos.symm

lemma pw (hx : x ∈ j.root.clear) : PWAt m.family q x :=
  e.relay.pw _ ha.allow _ hx

lemma field [Tick] (hx : x ∈ j.root.clear) : CAt ⊤ (m.field q) x :=
  ((ha.pw hx).smooth ()).comp x (contDiffAt_const.prodMk contDiffAt_id)

end Audience

omit e in
lemma uniform_bd {P V κ I : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [Axes P κ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : I → P → V} {p : P} (h : UniformAt f p) :
    ∃ C, ∀ᶠ y in 𝓝 p, ∀ i, ‖f i y‖ ≤ C := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨K, hK, hk, hks⟩ :=
    exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hs)
  obtain ⟨C, hC⟩ := h.bd hK (hks.trans interior_subset) []
  exact ⟨C, (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hk)).mono
    (fun y hy i => hC i y hy)⟩

omit e in
lemma compact_bd {X I : Type*} [TopologicalSpace X] {K : Set X} {l : Filter I}
    (P : ℝ → X → I → Prop) (hK : IsCompact K)
    (hm : ∀ {a b}, a ≤ b → ∀ {x i}, P a x i → P b x i)
    (h : ∀ x ∈ K, ∃ C, ∀ᶠ z in 𝓝[K] x ×ˢ l, P C z.1 z.2) :
    ∃ C > 0, ∀ᶠ i in l, ∀ x ∈ K, P C x i := by
  apply hK.induction_on (p := fun S => ∃ C > 0, ∀ᶠ i in l, ∀ x ∈ S, P C x i)
  · exact ⟨1, one_pos, by simp⟩
  · rintro _ _ hs ⟨C, hC, hg⟩
    exact ⟨C, hC, hg.mono fun _ hi _ hx => hi _ (hs hx)⟩
  · rintro _ _ ⟨a, ha, ga⟩ ⟨b, _, gb⟩
    refine ⟨max a b, ha.trans_le (le_max_left ..), ?_⟩
    filter_upwards [ga, gb] with i u v x hx
    exact hx.elim (fun h => hm (le_max_left ..) (u x h)) (fun h => hm (le_max_right ..) (v x h))
  · intro x hx
    obtain ⟨C, hC⟩ := h x hx
    obtain ⟨s, hs, t, ht, g⟩ := mem_prod_iff.1 hC
    refine ⟨s, hs, max C 1, lt_max_of_lt_right one_pos, ?_⟩
    filter_upwards [ht] with i hi y hy
    exact hm (le_max_left ..) (g (a := (y, i)) ⟨hy, hi⟩)

lemma Audience.field_bd [c.Ready] (ha : e.Audience m q) (ht : |t-e.tv| ≤ 32*j.w)
    (hn : e.Here m q → e.a.pos t ≠ q.1) :
    ∃ C, ∀ᶠ y in 𝓝 (e.a.pos t), ∀ [Tick], ‖m.field q y‖ ≤ C := by
  have hp := ha.pw (e.core_clear (interior_subset (e.pos_core ht)))
  obtain ⟨C, hC⟩ := uniform_bd ((pwf_empty_iff hp).1 (ha.no_front ht hn))
  refine ⟨C, ?_⟩
  filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually hC] with y hy n
  exact hy ((), Tick.n)

variable (e)

lemma gone (hx : x ∈ e.wide) (ht : t ≤ e.b.hi)
    (hn : e.fire x t ∉ j.arena) : 0 < j.root.airGap (e.fire x t) :=
  lt_of_not_ge fun h => hn (interior_subset (e.hv.arena e.hj.deck (Beam.fire_mem hx ht) h))

/-! ### Removing the singular set

Use two cutoffs. First remove (just for a listener in this device) a
spacetime ball of radius comparable to `ε` at the receiver. For each
fixed such cutoff, also cut out a tube of radius comparable to `ρ`
at the singular line segment. Thus we can first pass to the limit
`ρ → 0` without interacting with singularities of the kernel field
at the receiver. -/

def spanMask (a b : ℝ) (hab : a < b) :
    Mask {t | b ≤ |t-e.tv|} {t | |t-e.tv| ≤ a} :=
  mask (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs))
    (isClosed_le ((continuous_id.sub continuous_const).abs) continuous_const)
    (disjoint_left.mpr fun _ hb ha => hab.not_ge (le_trans hb ha))

abbrev spanLong := e.spanMask (8*j.w) (32*j.w) e.mid32
abbrev spanShort := e.spanMask j.w (2*j.w) e.w2

def center (t) := e.spanLong.val t • e.a.path t

lemma center_eq (ht : |t-e.tv| ≤ 8*j.w) : e.center t = e.a.path t := by
  rw [center, (e.spanLong.one ht).self_of_nhds, Pi.one_apply, one_smul]

lemma center_reg (t) : CAt ⊤ e.center t := by
  rcases le_total |t-e.tv| (32*j.w) with h | h
  · exact (e.spanLong.reg _).smul (e.beam.axis _ h).path_reg
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [e.spanLong.zero h] with u hu
    rw [center, hu, Pi.zero_apply, zero_smul]

def gap (y : Pt) := X.tail y - e.center (y 0)

lemma gap_reg (y) : CAt ⊤ e.gap y :=
  (X.tailL 3).contDiff.contDiffAt.sub ((e.center_reg _).comp y (contDiffAt_apply ℝ ℝ 0 _))

lemma gap_pos (ht : |t-e.tv| ≤ 8*j.w) : e.gap (e.a.pos t) = 0 := by
  simp [gap, Axis.pos, e.center_eq ht]

lemma pos_of_gap (hy : |y 0-e.tv| ≤ 8*j.w) (hg : e.gap y = 0) :
    y = e.a.pos (y 0) := by
  rw [gap, e.center_eq hy, sub_eq_zero] at hg
  rw [Axis.pos, ← hg, X.cons_tail]

lemma gap_singular (hy : y ∈ e.singular) : e.gap y = 0 := by
  obtain ⟨t, ht, rfl⟩ := hy
  exact e.gap_pos (le_trans ht e.w8.le)

abbrev strip := e.line (2*j.w)

section
omit e

def hole (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Mask {y : E | ‖y‖ ≤ 1/4} {y | 1/2 ≤ ‖y‖} :=
  mask (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm)
    (disjoint_left.mpr fun _ hy hx =>
      (by norm_num : (1 : ℝ)/4 < 1/2).not_ge (le_trans hx hy))

end

def pinch (ρ : ℝ) (y : Pt) :=
  1 - e.spanShort.val (y 0) * (1 - (hole _).val (ρ⁻¹ • e.gap y))

lemma pinch_reg (ρ y) : CAt ⊤ (e.pinch ρ) y :=
  contDiffAt_const.sub (((e.spanShort.reg _).comp y (contDiffAt_apply ℝ ℝ 0 _)).mul
    (contDiffAt_const.sub (((hole _).reg _).comp y
      ((contDiffAt_const (c := ρ⁻¹)).smul (e.gap_reg y)))))

omit e in
lemma mul_range {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) : a*b ∈ Icc 0 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩

omit e in
lemma complement_range {a : ℝ} (ha : a ∈ Icc 0 1) : 1-a ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩

lemma pinch_range (ρ y) : e.pinch ρ y ∈ Icc 0 1 :=
  complement_range (mul_range (e.spanShort.range _) (complement_range ((hole _).range _)))

lemma pinch_zero (hy : y ∈ e.singular) (ρ) : e.pinch ρ =ᶠ[𝓝 y] 0 := by
  have ht : |y 0-e.tv| ≤ j.w := by
    obtain ⟨t, ht, rfl⟩ := hy
    rw [Axis.pos_time]
    exact ht
  have hg : ‖ρ⁻¹ • e.gap y‖ ≤ 1/4 := by rw [e.gap_singular hy]; norm_num
  filter_upwards [(continuous_apply _).continuousAt.eventually (e.spanShort.one ht),
    ((e.gap_reg y).continuousAt.const_smul ρ⁻¹).eventually ((hole _).zero hg)]
    with x ha hb
  rw [Pi.smul_apply] at hb
  rw [pinch, ha, hb]
  simp

variable {ε ρ : ℝ}

lemma pinch_one (hρ : 0 < ρ) (hy : 2*j.w ≤ |y 0-e.tv| ∨ ρ ≤ ‖e.gap y‖) :
    e.pinch ρ =ᶠ[𝓝 y] 1 := by
  rcases hy with ht | hg
  · filter_upwards [(continuous_apply _).continuousAt.eventually (e.spanShort.zero ht)] with x h
    rw [pinch, h]
    simp
  · have h : 1/2 ≤ ‖ρ⁻¹ • e.gap y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ρ⁻¹), le_inv_mul_iff₀ hρ]
      exact (mul_le_of_le_one_right hρ.le (by norm_num)).trans hg
    filter_upwards [((e.gap_reg y).continuousAt.const_smul ρ⁻¹).eventually ((hole _).one h)]
      with x h
    rw [Pi.smul_apply] at h
    rw [pinch, h]
    simp

lemma pinch_away (hy : y ∉ e.strip) :
    ∀ᶠ z in 𝓝 y ×ˢ 𝓝[>] (0 : ℝ), e.pinch z.2 =ᶠ[𝓝 z.1] 1 := by
  rcases le_or_gt |y 0-e.tv| (2*j.w) with ht | ht
  · have h : 0 < ‖e.gap y‖ := norm_pos_iff.mpr fun hg =>
      hy ⟨_, ht, (e.pos_of_gap (ht.trans e.desk8.le) hg).symm⟩
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,
      (tendsto_snd.mono_right nhdsWithin_le_nhds).eventually_lt
        ((e.gap_reg y).continuousAt.norm.tendsto.comp tendsto_fst) h] with z hz h
    exact e.pinch_one hz (Or.inr h.le)
  · filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,
      tendsto_fst.eventually
        (((continuous_apply _).sub continuous_const).abs.continuousAt.eventually
          (lt_mem_nhds ht))] with z hz h
    exact e.pinch_one hz (Or.inl (le_of_lt h))

variable (m q)

abbrev scaled (q : Port) (ε : ℝ) (y : Pt) := ε⁻¹ • (y-q.1)

omit e in
lemma scaled_reg (ε y) : CAt ⊤ (scaled q ε) y :=
  (contDiffAt_const (c := ε⁻¹)).smul (contDiffAt_id.sub contDiffAt_const)

def shutter (ε : ℝ) : Pt → ℝ := by
  classical
  exact if e.Here m q then (hole Pt).val ∘ scaled q ε else 1

lemma shutter_reg (ε y) : CAt ⊤ (e.shutter m q ε) y := by
  rw [shutter]
  split
  · exact ((hole Pt).reg _).comp y (scaled_reg _ _ _)
  · exact contDiffAt_const

lemma shutter_range (ε y) : e.shutter m q ε y ∈ Icc 0 1 := by
  rw [shutter]
  split
  · exact (hole Pt).range _
  · exact ⟨zero_le_one, le_rfl⟩

lemma shutter_one (hy : e.Here m q → 1/2 ≤ ‖scaled q ε y‖) :
    e.shutter m q ε =ᶠ[𝓝 y] 1 := by
  rw [shutter]
  split
  next hh => exact (scaled_reg q ε y).continuousAt.eventually ((hole Pt).one (hy hh))
  exact EventuallyEq.rfl

lemma shutter_zero (hh : e.Here m q) (hy : ‖scaled q ε y‖ ≤ 1/4) :
    e.shutter m q ε =ᶠ[𝓝 y] 0 := by
  rw [shutter, ite_eq_left hh]
  exact (scaled_reg q ε y).continuousAt.eventually ((hole Pt).zero hy)

lemma shutter_center (hh : e.Here m q) (ε) : e.shutter m q ε =ᶠ[𝓝 q.1] 0 :=
  e.shutter_zero m q hh (by norm_num [scaled])

omit e in
lemma norm_scaled (hε : 0 < ε) (y) : ‖scaled q ε y‖ = ε⁻¹ * ‖y-q.1‖ := by
  rw [scaled, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ε⁻¹)]

lemma shutter_away (hy : e.Here m q → y ≠ q.1) :
    ∀ᶠ z in 𝓝 y ×ˢ 𝓝[>] (0 : ℝ), e.shutter m q z.2 =ᶠ[𝓝 z.1] 1 := by
  by_cases hh : e.Here m q
  · filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin,
      (tendsto_snd.mono_right nhdsWithin_le_nhds).eventually_lt
        ((tendsto_fst.sub tendsto_const_nhds).norm)
        (norm_pos_iff.mpr (sub_ne_zero.mpr (hy hh)))] with z hz h
    apply e.shutter_one
    intro _
    change 0 < z.2 at hz
    rw [norm_scaled q hz, le_inv_mul_iff₀ hz]
    exact (mul_le_of_le_one_right hz.le (by norm_num)).trans h.le
  · exact Eventually.of_forall fun _ => e.shutter_one m q (fun h => (hh h).elim)

abbrev Size := ℝ × ℝ

def film (r : Size) (y) := e.shutter m q r.1 y * e.pinch r.2 y

variable (r : Size)

lemma film_reg (y) : CAt ⊤ (e.film m q r) y :=
  (e.shutter_reg _ _ _ _).mul (e.pinch_reg _ _)

lemma film_range (y) : e.film m q r y ∈ Icc 0 1 :=
  mul_range (e.shutter_range ..) (e.pinch_range ..)

lemma film_zero (hy : y ∈ e.singular) : e.film m q r =ᶠ[𝓝 y] 0 := by
  filter_upwards [e.pinch_zero hy r.2] with u hu
  rw [film, hu, Pi.zero_apply, mul_zero]

def shot (y) := e.film m q r y • e.castPacket y
def correction (y) := e.film m q r y • e.h y

/-- Subtract the wave of the polar correction from the shot;
this should give the actual burst up to small error (`noise`). -/
def noise :=
  e.burst + wave j.root.strings (e.correction m q r) - e.shot m q r

lemma film_zero_smul {f : TenF} (hy : e.film m q r =ᶠ[𝓝 y] 0) :
    (fun x => e.film m q r x • f x) =ᶠ[𝓝 y] 0 := by
  filter_upwards [hy] with x hx
  rw [hx, Pi.zero_apply, zero_smul, Pi.zero_apply]

lemma shot_patch : tsupport (e.shot m q r) ⊆ e.patch :=
  (tsupport_smul_subset_right ..).trans e.cast_patch

lemma correction_core : tsupport (e.correction m q r) ⊆ e.core :=
  (tsupport_smul_subset_right ..).trans (e.h_core.trans interior_subset)

lemma noise_no (hy : e.film m q r =ᶠ[𝓝 y] 1) : e.noise m q r y = 0 := by
  have hn : y ∉ e.singular := fun h => zero_ne_one
    ((e.film_zero m q r h).symm.trans hy).eq_of_nhds
  have hg : e.correction m q r =ᶠ[𝓝 y] e.h := by
    filter_upwards [hy] with x hx
    rw [correction, hx, Pi.one_apply, one_smul]
  rw [noise, Pi.sub_apply, Pi.add_apply, e.burst_off hn, wave_congr hg, shot, hy.eq_of_nhds,
    Pi.one_apply, one_smul, sub_add_cancel, sub_self]

lemma noise_burst (hy : e.film m q r =ᶠ[𝓝 y] 0) : e.noise m q r y = e.burst y := by
  have hg : e.correction m q r =ᶠ[𝓝 y] 0 := e.film_zero_smul m q r hy
  rw [noise, Pi.sub_apply, Pi.add_apply, wave_zero hg, shot, hy.eq_of_nhds, Pi.zero_apply,
    zero_smul, sub_zero, add_zero]

omit e in
lemma wave_support (φ : TenF) (L : Wave.LinearEq IdS) : tsupport (wave L φ) ⊆ tsupport φ :=
  closure_minimal (fun _ h => by
    by_contra nh
    exact h (wave_zero (notMem_tsupport_iff_eventuallyEq.mp nh) L)) (isClosed_tsupport _)

lemma noise_screen : tsupport (e.noise m q r) ⊆ e.screen :=
  (tsupport_sub ..).trans (union_subset
    ((tsupport_add ..).trans (union_subset e.burst_screen
      ((wave_support ..).trans ((e.correction_core ..).trans subset_union_right))))
    ((e.shot_patch ..).trans subset_union_left))

section
variable [c.Ready]

lemma film_test {f : TenF} (hf : COn ⊤ f e.singularᶜ) (hs : tsupport f ⊆ e.screen) :
    Test j.root.clear (fun y => e.film m q r y • f y) := by
  have h := (tsupport_smul_subset_right (e.film m q r) f).trans hs
  refine ⟨contDiff_iff_contDiffAt.2 ?_,
    e.screen_compact.of_isClosed_subset (isClosed_tsupport _) h, h.trans e.screen_clear⟩
  intro y
  by_cases hy : y ∈ e.singular
  · exact contDiffAt_const.congr_of_eventuallyEq (e.film_zero_smul m q r (e.film_zero _ _ _ hy))
  exact (e.film_reg m q _ _).smul (hf y hy)

lemma shot_test : Test j.root.clear (e.shot m q r) :=
  e.film_test m q r (fun _ => e.cast_reg) (e.cast_patch.trans subset_union_left)

lemma correction_test : Test j.root.clear (e.correction m q r) :=
  e.film_test m q r e.hollow.smooth ((e.h_core.trans interior_subset).trans subset_union_right)

lemma noise_test : Test j.root.clear (e.noise m q r) :=
  (e.burst_test.add (e.relay.wave_test (e.correction_test m q r))).sub (e.shot_test ..)

variable {e m q}

lemma Audience.action (ha : e.Audience m q) : Action j.root.clear (m.read q) :=
  e.relay.action.action () ha.allow

lemma Audience.identity (ha : e.Audience m q) (r) :
    m.read q (e.noise m q r) + m.read q (e.shot m q r) =
      m.read q e.burst + m.sound q (e.correction m q r) := by
  obtain ⟨f, _, hf⟩ := e.relay.transpose m
  have ht := e.correction_test m q r
  rw [← ha.action.add (e.noise_test ..) (e.shot_test ..), noise, sub_add_cancel,
    ha.action.add e.burst_test (e.relay.wave_test ht), (hf q ha.allow).2 _ ht]
  suffices g : ∀ x, f q x ⬝ᵥ e.correction m q r x = 0 by simp [g]
  intro x
  by_cases h : e.correction m q r x = 0
  · rw [h, dotProduct_zero]
  rw [(hf q ha.allow).1 x (e.core_tube (e.correction_core m q r (subset_closure h))),
    zero_dotProduct]
end

/-! ### Passage to the limit in the incoming-rate term -/

abbrev small := 𝓝[>] (0 : ℝ)

/-- First shrink `ρ`, then `ε`. -/
abbrev limits := small.curry small

lemma flight [c.Ready] (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) :
    Station.Door.Route j.root (e.port x) t := by
  refine ⟨hx.1.ne, ?_⟩
  rw [e.time]
  exact e.hv.segment e.hj.deck hx ht

omit e in
lemma extract {I V : Type} [Nonempty I] [Norm V]
    (f : I → V) (g : I → ℝ) (P : I → Prop)
    (h : ∀ x : ℋ I, Ev (P x) → ordinary.Dom (f x) (g x)) :
    ∃ C > 0, ∀ x, P x → ‖f x‖ ≤ C * |g x| := by
  obtain ⟨c, _, hc⟩ := Gauge.Dom.uniform (p := P) (x := f) (a := g) h
  obtain ⟨_, hpos, hb⟩ := hc.exists
  exact ⟨_, lt_of_lt_of_le one_pos hpos, hb⟩

abbrev rad (y) := radius (e.a.localize y)

lemma h_bd : ∃ C > 0, ∀ y : Pt, |y 0-e.tv| ≤ 2*j.w ∧ 0 < e.rad y →
    ‖e.h y‖ ≤ C * |e.rad y ^ (-1/2 : ℝ)| :=
  extract _ _ _ fun x hx => (e.hollow.singular x (hx.mono fun h => h.1) (hx.mono fun h => h.2)).val

lemma h_fire_bd (hx : x ∈ e.wide) :
    ∃ C > 0, ∀ t < x 0, ‖e.h (e.fire x t)‖ ≤ C * (x 0 - t) ^ (-1/2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := e.h_bd
  refine ⟨C*(1/2)^(-1/2 : ℝ), by positivity, ?_⟩
  intro t ht
  have hp : 0 < x 0-t := sub_pos.mpr ht
  by_cases hn : e.h (e.fire x t) = 0
  · rw [hn, norm_zero]; positivity
  have hu := (e.hollow.support _ hn).1
  rw [e.fire_time] at hu
  have hrad : |t-x 0|/2 ≤ e.rad (e.fire x t) :=
    ((e.hv.heart _).radius_fire hx.1 ((labels_time hx).trans e.hv.narrow_T.le)
      (hu.trans (e.w32.trans e.hv.narrow_T.le))).1
  rw [abs_sub_comm, abs_of_pos hp, show (x 0-t)/2 = 1/2*(x 0-t) by ring] at hrad
  have hp' : 0 < e.rad (e.fire x t) := lt_of_lt_of_le (by positivity) hrad
  refine (h _ ⟨by rw [e.fire_time]; exact hu.trans e.w2.le, hp'⟩).trans ?_
  rw [mul_assoc, abs_of_pos (Real.rpow_pos_of_pos hp' _), ← Real.mul_rpow (by norm_num) hp.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hrad (by norm_num)) hC.le

lemma fire_not_line (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) (hne : t ≠ x 0)
    {r} (hr : r ≤ 32*j.w) : e.fire x t ∉ e.line r :=
  fun ⟨_, hu, h⟩ => hne (e.vertex_only hx ht (le_trans hu hr) h.symm)

lemma fire_cont (hx : x ∈ e.wide) (ht : t ≤ e.b.hi) : ContinuousAt (e.fire x) t :=
  (e.fire_reg hx ht).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)

section
variable [c.Ready]
variable (hx : x ∈ e.wide)
include hx

lemma ear_cont (ht : t ≤ e.b.hi) :
    ContinuousAt (fun t => ear ((e.port x).l j.root.glass t)) t :=
  (ear_reg (e.flight hx ht).l_pos.ne').continuousAt.comp
    ((e.flight hx ht).l_reg.continuousAt.comp (continuousAt_const.prodMk continuousAt_id))

lemma rate_cont (ht : t < x 0) : ContinuousAt (rate j.root.glass e.h (e.port x)) t := by
  have ht' := ht.le.trans (e.beam.lt_hi hx).le
  have hg := e.hollow.smooth _ (e.fire_not_line hx ht' ht.ne e.w32)
  rw [show rate j.root.glass e.h (e.port x) =
      fun t => ear ((e.port x).l j.root.glass t) (e.h (e.fire x t)) by
    funext u; rw [rate_eq, e.hit hx.1]]
  exact (e.ear_cont hx ht').clm_apply (hg.continuousAt.comp (e.fire_cont hx ht'))

lemma rate_int :
    IntegrableOn (rate j.root.glass e.h (e.port x)) (Iic (e.port x).time) := by
  rw [e.time, integrableOn_Iic_iff_integrableOn_Iio]
  refine (IntegrableOn.union (s := Iic 0) (t := Ioo 0 (x 0)) ?_ ?_).mono_set ?_
  · refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    have hz : e.h (e.fire x t) = 0 := by
      by_contra hne
      have hslot := e.screen_slot (Or.inr (interior_subset (e.h_core (subset_closure hne))))
      rw [e.fire_time] at hslot
      exact hslot.1.not_ge ht
    rw [rate_eq, e.hit hx.1, hz, map_zero]
    rfl
  · obtain ⟨C, _, hC⟩ := e.h_fire_bd hx
    have hh : IntervalIntegrable (fun t : ℝ => t ^ (-1/2 : ℝ)) volume (x 0) 0 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hi := (hh.comp_sub_left (x 0)).1
    rw [sub_self, sub_zero] at hi
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := x 0)).exists_bound_of_continuousOn
      fun _ ht => (e.ear_cont hx (ht.2.trans (e.beam.lt_hi hx).le)).continuousWithinAt
    apply Integrable.mono' (((hi.mono_set Ioo_subset_Ioc_self).const_mul C).const_mul D)
    · exact ContinuousOn.aestronglyMeasurable
        (fun _ ht => (e.rate_cont hx ht.2).continuousWithinAt) measurableSet_Ioo
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [rate_eq, e.hit hx.1]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hD t (Ioo_subset_Icc_self ht)) (hC t ht.2) (norm_nonneg _)
        ((norm_nonneg _).trans (hD t (Ioo_subset_Icc_self ht))))
  · intro t ht
    exact (le_or_gt t 0).imp id (fun h => ⟨h, ht⟩)

lemma reading_limit : Tendsto
    (fun r => reading j.root.glass (e.correction j.root.direct (e.port x) r) (e.port x))
    limits (𝓝 (reading j.root.glass e.h (e.port x))) := by
  let f := rate j.root.glass e.h (e.port x)
  let l := e.film j.root.direct (e.port x)
  have hr (r) : rate j.root.glass (e.correction j.root.direct (e.port x) r) (e.port x) =
      fun t => l r (e.fire x t) * f t := by
    funext t
    unfold f
    rw [rate_eq, rate_eq, e.hit hx.1, correction, map_smul]
    rfl
  have hi := e.rate_int hx
  simp_rw [reading, e.time, hr, integral_Iic_eq_integral_Iio]
  rw [e.time, integrableOn_Iic_iff_integrableOn_Iio] at hi
  refine Tendsto.mono_left ?_ curry_le_prod
  have ht' {t} (ht : t ∈ Iio (x 0)) : t ≤ e.b.hi := (le_of_lt ht).trans (e.beam.lt_hi hx).le
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖) ?_ ?_ hi.norm ?_
  · exact Eventually.of_forall fun r =>
      (ContinuousOn.aestronglyMeasurable (fun _ ht =>
        ((e.film_reg _ _ _ _).continuousAt.comp (e.fire_cont hx (ht' ht))).continuousWithinAt)
        measurableSet_Iio).mul hi.aestronglyMeasurable
  · refine Eventually.of_forall fun r => Eventually.of_forall fun t => ?_
    have hb : l r (e.fire x t) ∈ Icc 0 1 := e.film_range ..
    rw [norm_mul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  · filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have hn := (mem_Iio.mp ht).ne
    have h1 := e.pinch_away (e.fire_not_line hx (ht' ht) hn e.desk32)
    have h2 := e.shutter_away j.root.direct (e.port x) (y := e.fire x t) (fun _ he => by
      exact hn (e.vertex_only hx (ht' ht) (labels_time hx) he))
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [(tendsto_const_nhds.prodMk tendsto_snd).eventually h1,
      (tendsto_const_nhds.prodMk tendsto_fst).eventually h2] with r hp hs
    unfold l
    rw [film, hs.eq_of_nhds, hp.eq_of_nhds, Pi.one_apply, one_mul, one_mul]
end

variable {e m q}

lemma Far.reading (hf : e.Far q) {φ : TenF} (hs : tsupport φ ⊆ e.core) :
    reading j.root.glass φ q = 0 := by
  have h : ∀ t ≤ q.time, rate j.root.glass φ q t = 0 := fun t ht => by
    have hz : φ (q.hit j.root.glass t) = 0 := by
      by_contra hn
      exact hf.hit _ ht (Or.inr (hs (subset_closure hn)))
    rw [rate_eq, hz, map_zero]
  exact setIntegral_eq_zero_of_forall_eq_zero h

lemma Far.zero (hf : e.Far q) : Kernel.reading j.root.glass e.h q = 0 :=
  hf.reading (e.h_core.trans interior_subset)

lemma Audience.sound_limit [c.Ready] (ha : e.Audience m q) :
    Tendsto (fun r => m.sound q (e.correction m q r)) limits (𝓝 (m.sound q e.h)) := by
  cases m
  · rcases ha.where_ rfl with ⟨_, x, hx, rfl⟩ | hf
    · exact e.reading_limit (e.desk_wide hx)
    · refine tendsto_nhds_of_eventually_eq (Eventually.of_forall fun r => ?_)
      exact (hf.reading (e.correction_core ..)).trans hf.zero.symm
  exact tendsto_const_nhds

/-! ### Change of variables on the regularized shot

The spatial map factors through solid labels
`(label time, direction) ↦ exp(time) * direction`.
Their Jacobian factor closes up exactly with `Conic.jacFire`. -/

open Conic (solid plug)

abbrev tags := areaT 3

omit e in
lemma solid_integral {f : X 3 → ℝ} {F : Pt → ℝ} (hf : Integrable f) (hF : Integrable F tags)
    (he : ∀ x, Label x → Real.exp (3*x 0)*f (solid x) = F x) :
    ∫ y, f y = ∫ x, F x ∂tags := by
  rw [integral_areaT hF, integral_polar (by decide) hf,
    ← Real.range_exp, ← image_univ, integral_image_eq_integral_abs_deriv_smul
      MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
        Real.exp_injective.injOn, setIntegral_univ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_smul, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [ae_area 3] with d hd
  rw [← he _ (by simpa [Label] using hd), Conic.solid, X.cons_zero, X.tail_cons,
    ang_of_mem hd, abs_of_pos (Real.exp_pos _),
    show Real.exp (3*t) = Real.exp t ^ 3 from by simpa using Real.exp_nat_mul t 3]
  simp only [smul_eq_mul]
  ring

variable (e)

def rays' : Set (Pt × ℝ) := {w | w.1 ∈ e.near ∧ w.2 ∈ Ioc (w.1 0) e.b.hi}

lemma rays'_eq : e.rays' = e.rays ∩ {w | w.1 0 < w.2} :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.1.le, h.2.2⟩, h.2.1⟩,
    fun h => ⟨h.1.1, h.2, h.1.2.2⟩⟩

lemma rays'_sub : e.rays' ⊆ e.rays := e.rays'_eq ▸ inter_subset_left

lemma rays'_meas : MeasurableSet e.rays' := by
  rw [e.rays'_eq]
  exact e.rays_compact.measurableSet.inter (measurableSet_lt
    ((continuous_apply _).comp continuous_fst).measurable measurable_snd)

abbrev source (t) := solid '' {x | (x, t) ∈ e.rays'}

lemma source_mem (hx : Label x) : solid x ∈ e.source t ↔ (x, t) ∈ e.rays' := by
  refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨x', hx', he⟩
  have h := congrArg plug he
  rw [Conic.plug_solid hx'.1.1, Conic.plug_solid hx] at h
  exact h ▸ hx'

lemma source_meas (t) : MeasurableSet (e.source t) :=
  (e.rays'_meas.preimage (measurable_id.prodMk measurable_const)).image_of_continuousOn_injOn
    (fun _ hx => (Conic.solid_reg hx.1.1).continuousAt.continuousWithinAt)
    (fun _ hx _ hy h => ((Conic.plug_solid hx.1.1).symm.trans (congrArg _ h)).trans
      (Conic.plug_solid hy.1.1))

abbrev send := Conic.send e.a j.G

lemma send_eq (hx : Label x) : X.cons t (e.send t (solid x)) = e.fire x t := by
  rw [send, Conic.send_eq, Conic.plug_solid hx]

lemma send_inj (t) : InjOn (e.send t) (e.source t) := by
  rintro _ ⟨x, ⟨hx, h1, h2⟩, rfl⟩ _ ⟨y, ⟨hy, h3, _⟩, rfl⟩ h
  have he := congrArg (X.cons t) h
  rw [e.send_eq hx.1, e.send_eq hy.1] at he
  have hd := congrArg e.b.dec he
  rw [show e.b.dec (e.fire _ _) = x from e.beam1.dec_fire hx h2 h1.ne',
    show e.b.dec (e.fire _ _) = y from e.beam1.dec_fire hy h2 h3.ne'] at hd
  exact congrArg _ hd

lemma send_deriv (t) : ∀ y ∈ e.source t,
    HasFDerivWithinAt (e.send t) (fderiv ℝ (e.send t) y) (e.source t) y := by
  rintro _ ⟨x, hx, rfl⟩
  apply HasFDerivAt.hasFDerivWithinAt
  exact (((Conic.send_reg (e.regular (e.near_wide hx.1) hx.2.2)).comp _
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt

lemma slice (t : ℝ) (F G : Pt → ℝ)
    (hf : Integrable (fun u => F (X.cons t u)))
    (hg : Integrable G tags)
    (hs : ∀ u, F (X.cons t u) ≠ 0 → ∃ x, (x, t) ∈ e.rays' ∧ e.fire x t = X.cons t u)
    (hs' : ∀ x, (x, t) ∉ e.rays' → G x = 0)
    (he : ∀ x, (x, t) ∈ e.rays' → e.jac x t * F (e.fire x t) = G x) :
    ∫ u, F (X.cons t u) = ∫ x, G x ∂tags := by
  have hsup : Function.support (fun u => F (X.cons t u)) ⊆ e.send t '' e.source t := by
    intro u hu
    obtain ⟨x, hx, h⟩ := hs u hu
    refine ⟨_, (e.source_mem hx.1.1).mpr hx, ?_⟩
    have eq := congrArg X.tail ((e.send_eq hx.1.1).trans h)
    rwa [X.tail_cons, X.tail_cons] at eq
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => by_contradiction fun hn => hu (hsup hn)),
    integral_image_eq_integral_abs_det_fderiv_smul _ (e.source_meas _) (e.send_deriv _)
      (e.send_inj _), ← integral_indicator (e.source_meas _)]
  refine solid_integral ?_ hg ?_
  · rw [integrable_indicator_iff (e.source_meas _)]
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _
      (e.source_meas _) (e.send_deriv _) (e.send_inj _) _).mp hf.integrableOn
  · intro x hx
    by_cases h : (x, t) ∈ e.rays'
    · rw [indicator_of_mem ((e.source_mem hx).mpr h), e.send_eq hx, ← he _ h,
        smul_eq_mul, ← mul_assoc, mul_comm (Real.exp _), fderiv_det_eq]
      rfl
    · rw [indicator_of_notMem ((e.source_mem hx).not.mpr h), mul_zero, hs' _ h]

lemma scatter {F : Pt → ℝ} {G : Pt × ℝ → ℝ}
    (hf : Integrable F)
    (hg : ContinuousOn G e.rays)
    (hs : ∀ y, F y ≠ 0 → ∃ x, (x, y 0) ∈ e.rays' ∧ e.fire x (y 0) = y)
    (he : ∀ x t, (x, t) ∈ e.rays' → e.jac x t * F (e.fire x t) = G (x, t)) :
    let g := fun x => ∫ t in Icc (x 0) e.b.hi, G (x, t)
    IntegrableOn g e.near tags ∧ ∫ y, F y = ∫ x in e.near, g x ∂tags := by
  intro g
  let H := e.rays'.indicator G
  have hI : Integrable H (tags.prod volume) :=
    (integrable_indicator_iff e.rays'_meas).mpr
      ((hg.integrableOn_compact e.rays_compact).mono_set e.rays'_sub)
  have hg' : e.near.indicator g = fun x => ∫ t, H (x, t) := by
    funext x
    by_cases hx : x ∈ e.near
    · rw [indicator_of_mem hx]
      unfold g
      rw [integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      funext t
      simp [H, rays', hx, indicator]
    · have h (t) : H (x, t) = 0 := indicator_of_notMem (fun h => hx h.1) _
      simp [hx, h]
  have hm : MeasurableSet e.near := (labels_compact ..).measurableSet
  rw [← integrable_indicator_iff hm, ← integral_indicator hm, hg',
    ← integral_prod _ hI, integral_prod_symm _ hI, integral_cons hf]
  refine ⟨hI.integral_prod_left, integral_congr_ae ?_⟩
  filter_upwards [hI.prod_left_ae, ((volume_cons 3).integrable_comp_of_integrable hf).prod_right_ae]
    with t hi hi'
  refine e.slice t F _ hi' hi ?_ (fun x hx => indicator_of_notMem hx G) ?_
  · intro u hu
    simpa only [X.cons_zero] using hs _ hu
  · intro x hx
    exact (he x t hx).trans (indicator_of_mem hx G).symm

omit e in
lemma dot_int {D : Set Pt} {u φ : TenF} (hu : COn ⊤ u D) (ht : Test D φ) :
    Integrable (fun x => u x ⬝ᵥ φ x) :=
  (ht.apply (f := fun x => dotCLM _ (u x)) (fun x hx =>
    without_expected_type (dotCLM IdS).contDiff.contDiffAt.comp x (hu x hx))).integrable

variable (m q)

/-- Weighted prelimit ray integrand and integral. -/
def note (w : Pt → ℝ) [Tick] (y : Pt × ℝ) :=
  w (e.fire y.1 y.2) *
    (m.field q (e.fire y.1 y.2) ⬝ᵥ j.root.beam (e.port y.1) y.2)

def chord (w : Pt → ℝ) [Tick] (x : Pt) :=
  ∫ t in Icc (x 0) e.b.hi, e.note m q w (x, t)

lemma chord_tap [Tick] (hx : Label x) (w) :
    e.chord m q w x = j.root.tap (m.field q) (e.port x) e.b.hi
      (fun t => w ((e.port x).hit j.root.glass t)) := by
  simp_rw [Station.tap, e.time, e.hit hx]
  rfl

abbrev full (r : Size) := e.film m q r * e.stop.val

lemma full_reg (y) : CAt ⊤ (e.full m q r) y :=
  (e.film_reg m q r y).mul (e.stop.reg y)

variable {e m q} [c.Ready]

lemma beam_reg {z : Pt × ℝ} (hx : z.1 ∈ e.wide) (ht : z.2 ∈ Icc (z.1 0) e.b.hi) :
    CAt ⊤ (fun y => j.root.beam (e.port y.1) y.2) z := by
  have hb := e.relay.beam (e.exit hx) z.2 (by rw [e.time]; exact ht)
  have := hb.comp z (((e.port_reg hx).comp z contDiffAt_fst).prodMk contDiffAt_snd)
  exact this

namespace Audience

variable (ha : e.Audience m q) [Tick]
include ha

lemma note_cont {z : Pt × ℝ} (hx : z.1 ∈ e.wide) (ht : z.2 ∈ Icc (z.1 0) e.b.hi)
    {w : Pt → ℝ} (hw : Continuous w) :
    ContinuousAt (e.note m q w) z := by
  have hf := (e.fire_reg hx ht.2).continuousAt
  have h := (ha.field (e.fire_clear hx ht.2)).continuousAt.comp (f := Function.uncurry e.fire) hf
  exact (hw.continuousAt.comp hf).mul
    (((dotCLM IdS).continuous.continuousAt.comp h).clm_apply (beam_reg hx ht).continuousAt)

lemma note_int (hx : x ∈ e.wide) {w : Pt → ℝ} (hw : Continuous w) :
    IntegrableOn (fun t => e.note m q w (x, t)) (Icc (x 0) e.b.hi) :=
  ContinuousOn.integrableOn_Icc <| fun t ht =>
    ((ha.note_cont (z := (x, t)) hx ht hw).comp (f := Prod.mk x)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma shot_transform (r) :
    let g := fun x => e.z x * e.chord m q (e.full m q r) x
    IntegrableOn g e.near tags ∧
    ∫ y, m.field q y ⬝ᵥ e.shot m q r y = ∫ x in e.near, g x ∂tags := by
  let G := fun z : Pt × ℝ => e.z z.1 * e.note m q (e.full m q r) z
  intro g
  have he : g = fun x => ∫ t in Icc (x 0) e.b.hi, G (x, t) := by
    funext x
    unfold g chord
    rw [← integral_const_mul]
  rw [he]
  apply e.scatter
  · exact dot_int (fun _ hx => ha.field hx) (e.shot_test ..)
  · exact fun _ h => (((e.smooth _ h.1.1).continuousAt.comp continuousAt_fst).mul
      (ha.note_cont (e.near_wide h.1) h.2 (continuous_iff_continuousAt.mpr
        (fun _ => (e.full_reg _ _ _ _).continuousAt)))).continuousWithinAt
  · intro y hy
    obtain ⟨x, hx, ht, g⟩ := e.cast_support (y := y) (by
      intro h
      apply hy
      rw [shot, h, smul_zero, dotProduct_zero])
    exact ⟨x, ⟨hx, ht⟩, g⟩
  · rintro x t ⟨hx, ht⟩
    have hn := (e.jac_pos (e.near_wide hx) ht.2 ht.1.ne').ne'
    unfold G
    rw [shot, e.cast_fire (e.near_mid hx) ht, note, full]
    simp only [dotProduct_smul, smul_eq_mul, Pi.mul_apply]
    rw [mul_left_comm, mul_left_comm (e.jac ..), ← mul_assoc (e.jac ..), mul_div_cancel₀ _ hn]
    ring
end Audience
end Emitter

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
