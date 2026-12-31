module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeOverleaf
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooring

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeRiggedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeMooringAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCenter
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonScaleGeomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.ThirdLensTurn
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.SolverTheorems
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSteeringAPI

/-!
# Delivery

Two main results:

* Builder outputs `Product` (`InnerProduct` for interior case).
* Retarded determination, by comparing launches.
  `Films.agree` gives `CalibrationAPI`'s `retarded`.

Also exact time coordinates for launch queries near the bend,
useful in planning and calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate
open scoped Price

open Ribbon Set Filter Function Topology

/-! ## Building -/

section epoch
open scoped Dominance
variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail}

open Cyl Wedge

variable {σ : ℋ (X n → Seed)} {x : ℋ (X 4)}

/-! ### Common properties -/

lemma nimble {t : ℋ ℝ} (hp : D.Pose t) : Nimble (D.L D.p) t := by
  have h : K.g.Dom ((D.L D.p).pose t - baseLoom.pose t) salt := hp.val
  exact Tariff.small_salt.dom (by dominance only [h])

/-- In the tail, offset of unfolded coordinate is absolute-time
unfolded coordinate of offset. -/
lemma Ride.foot [Ladder] [Steering] (h : Ride D A σ) (hx : On A x) :
    Footprint A (D.L D.p) (x 3) (emb D A σ D.p x + A.c.offset) where
  range := at_on hx
  near := h.host hx
  ice hf := by
    simp only [Rail.unmap_center]
    have he : Fleck (A.unmap (D.L D.p) (emb D A σ D.p x)) (X.cons (x 3) A.key.1) :=
      (h.placed hx).deep hf
    exact (he.add (.refl _)).trans (.of_eq (by
      evt []
      rw [Case.offset, ← X.cons_add, add_zero]))

section product
open scoped EvRW
variable [Ladder] [Steering]

/-- For assembly. On this slightly smaller box also have the full
`Pass` of the embedding. -/
lemma Etch.pocket (h : Etch D A σ) :
    Ev (Album.PocketAt A.c (tape D A σ) D.p) := by
  have hall : Ev (∀ x ∈ A.c.box,
      ContinuousAt (uncurry (emb D A σ)) (D.p, x) ∧
      ContinuousAt (uncurry (backMap D A σ)) (D.p, emb D A σ D.p x) ∧
      backMap D A σ D.p (emb D A σ D.p x) = x ∧
      (∀ᶠ z : X n × X 4 in 𝓝 (D.p, emb D A σ D.p x),
        emb D A σ z.1 (backMap D A σ z.1 z.2) = z.2)) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have hx' : On A x := by
      unfold On
      evt [hx, h.width_pos] with hx hw
      exact ⟨hx.1, hx.2.1, hx.2.2.trans (sub_le_self _ hw.le)⟩
    have p := h.master hx'
    exact p.fw.continuous.and (p.back.continuous.and (p.eq.and p.right))
  evt [hall]
  exact ⟨fun x hx => (hall x hx).1, fun x hx => (hall x hx).2.1,
    fun x hx => (hall x hx).2.2.1, fun x hx => (hall x hx).2.2.2⟩

lemma Ride.short (h : Ride D A σ) (hx : On A x) :
    Ev (‖emb D A σ D.p x‖ < K.val) := by
  have hb : K.g.Dom (emb D A σ D.p x) 1 := (h.look hx).air.base.val
  dominance only [hb]

lemma Early.cut_clock (h : Early D A σ x) :
    Ev (∀ᶠ z in 𝓝 x, emb D A σ D.p z 0 = z 3) := by
  evt [h.clock_germ] with he
  exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he :)

lemma Early.z (h : Early D A σ x) :
    Ev (ER.Raw.z ((D.base A D.p).a (emb D A σ D.p x)) ⬝ᵥ pd 3 (emb D A σ D.p) x = -1) := by
  evt [h.cut_clock, h.toLook.diff, h.gear.settings_axis, h.shape] with he hd hz hs
  rw [hs]
  unfold refold
  rw [hz, neg_dotProduct, dtCov_dot, time_column hd he, ite_eq_left rfl]

lemma Early.gain_t {z : ℋ (ℝ × ℝ)} (h : Early D A σ (ax z.1 z.2)) :
    Ev (1 / 2 ≤ deriv (fun r => emb D A σ D.p (ax z.1 r) 0) z.2) := by
  evt [h.cut_clock] with he
  have ht : (fun r => emb D A σ D.p (ax z.1 r) 0) =ᶠ[𝓝 z.2] id :=
    ((ax_t ..).continuousAt.eventually he :)
  rw [ht.deriv_eq, deriv_id]
  norm_num

/-- Use some early enough fixed time as cutoff for damping
(only need this for the tail). `Eligible.damp` supplies the norms;
further restrict to early timeline for sampling. -/
lemma Ride.damps (h : Ride D A σ) :
    ∃ N t₀, ScaleGeom.Damps (D.test A) (tape D A σ D.p) N t₀ := by
  obtain ⟨t₀, N, hd⟩ := h.eligible.damp
  obtain ⟨c, hc⟩ := h.pilot.mast
  let t₁ := min t₀ (-c)
  have lo (x : ℋ (X 4)) (hx : (D.test A).In x) (ht : Ev (x 3 ≤ t₁)) :
      Early D A σ x := by
    apply h.early (h.on_test hx)
    evt [ht, hc]
    simp only [t₁] at ht
    price only [ht, hc]
  have meets (x : ℋ (X 4)) (hx : (D.test A).In x) (ht : Ev (x 3 ≤ t₁)) :=
    hd (x 3) (front D A σ D.p x) (lo _ hx ht).room.reach
      ((lo _ hx ht).early.mono fun hh => by price only [hh])
      (lo _ hx ht).gear_halo (ht.mono fun ht => ht.trans (min_le_left _ _))
  refine ⟨N, t₁, ?_, fun z hz ht => (lo _ hz ht).z, ?_, ?_⟩
  · obtain ⟨r, _, hr⟩ := h.span
    evt []
    simp only [Reed.test, hr, ribbonSpan, Source.m, Rates.s]
    ring
  · intro z hz ht
    have e := lo _ hz ht
    evt [(meets _ hz ht).1, e.shape, e.gain_t (z := z)] with hN he hd
    unfold refold at he
    rw [← he] at hN
    exact ⟨hN.1, hN.2, hd⟩
  · intro z hz ht v
    obtain ⟨_, hN, hq⟩ := meets _ hz ht
    have he : Ev ((tape D A σ D.p).emb (axisPt z) =
        A.map (D.L D.p) (front D A σ D.p (axisPt z))) := (lo _ hz ht).shape
    dsimp only
    evrw [he]
    exact ⟨.of_ordinary hN, .of_ordinary (hq v).1, .of_ordinary (hq v).2⟩

omit [Ladder] [Steering] in
lemma draw_eq [Cur] : D.draw A σ = tape D A σ := by rfl

/-- * From Stakes get Rigged.
* From this and damping get the geometry hypotheses for the solver.
* On both paths (inner/outer) use also the conormal control (Overleaf). -/
lemma Etch.product (h : Etch D A σ) : D.Product A σ := by
  obtain ⟨hr, ha⟩ := h.stakes.rigged
  obtain ⟨N, t₀, hd⟩ := h.damps
  obtain ⟨μ, hμ⟩ := hr.damping hd
  refine {
    test := h.test
    geometry := hr.geo.toGeometry h.test hμ
    drawn := h.drawn
    pocket := h.pocket
    footprint := h.foot
    short := h.short
    bounds := fun hx =>
      ⟨hr.bounds.frm hx, hr.bounds.frm_inv hx, hr.bounds.dj hx, hr.bounds.djFrame hx⟩
    compact := fun hx ht => h.normal hx (h.depth_lo ht)
    warm := fun hx hw => h.normal hx (not_not.mp hw)
    ready := hr
    more := hr.bounds
    approx := ha
  }

end product

/-! ### Inner rail -/

private lemma transport {t : ℋ ℝ} {x y z : ℋ (X 4)} (h : FitsCase A t x z)
    (he : Ev (y = x)) : FitsCase A t y z :=
  { h with
    near := (Fleck.of_eq he).trans h.near
    master := by evt [h.master, he] with hm he; rwa [he]
    endpt := fun ht => by evt [h.endpt ht, he] with hm he; rwa [he] }

/-- Verify clearance, in the cold case from the halo around the
comoving line. This test takes the early comoving input and charts it
back to the master; we have a true germ equivalence on this halo at our
input so we get exactly the point we need. -/
lemma Etch.berthing [Ladder] [Steering] (h : Etch D A σ)
    (hp : Rail.InnerPilot A) (hi : D.Inner A) (hs : HaloSafe A) :
    D.InnerProduct A σ := by
  refine ⟨h.product, ?_⟩
  intro x hx L z
  let y : ℋ (X 4) := A.unmap L (emb D A σ D.p x) + A.c.offset
  have hr := at_on hx
  have hd := hi.reads (x 3) hr
  have hz : Fleck z (A.line (x 3)) := h.host hx
  have ht := (hz.coord 0).trans (Fleck.of_eq (hp.time hr))
  by_cases hw : ¬ Frost A (x 3)
  · have hpose := (hd.2 hw z hz).pose
    exact ⟨hpose, hs.warm hr hw hz (nimble hpose), fun hf => (hw hf).elim, ht⟩
  have hf := not_not.mp hw
  have hy : Fleck y (X.cons (x 3 + A.c.center) A.key.1) := by
    simpa only [Rail.unmap_center] using! (h.foot hx).ice hf
  have hpose := (hd.1 hf y hy).pose
  obtain ⟨hb, hc⟩ := hs.cold hr hf hy (nimble hpose)
  have ha [Cur] : A.toAligned y = L.back z := Rail.aligned_unmap ..
  simp only [@ha] at hb hc
  refine ⟨hpose, transport hb ?_, fun _ => hc, ht⟩
  have e := (h.look hx).winter hf
  evt [e.unmap, e.shape] with hu hs
  change z = L.chart (L.back z)
  rw [← ha]
  unfold y L
  rw [Rail.map_center, hu]
  exact congrArg (· + A.c.offset) hs

/-! ### Putting it together -/

/-- Background theorems to invoke. `via_salon` gives these and the other
common assumptions for the deck arguments on a common regime. -/
structure Salon : Prop extends Moored where
  good : Source.Good cfg rates

variable {l : ℋ Kit.Lens}

/-- No loops from fan segregation on a single warm rail. -/
lemma rails_loop {rails : ℋ (Kit.Lens → Rail)} (hs : Segregated rails)
    (hl : Ev l.Ok) (h : Ready D (rails l)) :
    NoLoop (rails l) := by
  have foot (t : ℋ ℝ) (ht : Rail.At (rails l) t) (hw : ¬Frost (rails l) t) :
      Footprint (rails l) baseLoom t ((rails l).line t) :=
    ⟨ht, .refl _, fun hf => (hw hf).elim⟩
  have warm (t : ℋ ℝ) (ht : ordinary.Dom t 1) : ¬ Frost (rails l) t :=
    fun hf => hf (.of_ordinary (h.depth_lo ht))
  intro t s ht hr ht' hr' he
  exact (hs.fan hl hl (foot _ ht (warm _ ht')) (foot _ hr (warm _ hr')) (warm _ ht') he).2

namespace Salon

variable (h : Salon)
include h

lemma inner (hl : Ev l.Ok) (hi : D.Inner (rail l)) (hd : D.Loaded (rail l) σ) :
    Etch D (rail l) σ := by
  have hr : Ready D (rail l) :=
    ⟨h.good, Or.inl ⟨(h.journey hl).pilot, hi⟩, _, Tariff.lens l.track, rfl⟩
  exact ⟨⟨hr, hd⟩, rails_loop h.segregated hl hr⟩

lemma outer (hl : Ev l.Ok) (ho : D.Outer (xRail l)) (hd : D.Loaded (xRail l) σ) :
    Etch D (xRail l) σ := by
  have hr : Ready D (xRail l) :=
    ⟨h.good, Or.inr ⟨(h.journey hl).outer, ho⟩, _, Tariff.lens l.track, rfl⟩
  exact ⟨⟨hr, hd⟩, rails_loop h.xSegregated hl hr⟩

lemma etch (hb : D.Builds l A σ) : Etch D A σ := by
  rcases hb.loom with ⟨ha, hi⟩ | ⟨ha, ho⟩ <;> (change @A = _ at ha; subst A)
  · exact h.inner hb.ok hi hb.loaded
  · exact h.outer hb.ok ho hb.loaded

lemma workshop [Ladder] [Steering] : Workshop where
  toCatalogued := h.toCatalogued
  span hx := Tariff.span h.good (by evt [hx]; norm_num at hx ⊢; exact hx)
  test {n D l} hl hv := by
    have hs := Tariff.span h.good (Tariff.lens l.track) hv.cap
    have j := h.journey hl
    exact ⟨test hv j.pilot.toPilot hs, test hv j.outer.toPilot hs⟩
  inner hl hi hd := (h.inner hl hi hd).berthing (h.journey hl).pilot hi (h.per hl).halo
  outer hl ho hd := (h.outer hl ho hd).product

end Salon
end epoch

theorem via_salon {P : [Epoch] → Prop}
    (hf : ∀ [Epoch] [Ladder] [Steering], Salon → P) :
    Usually P :=
  (ladder.and (steering.and (moored.and rates_good))).mono
    fun ⟨_, _, hm, hg⟩ => hf ⟨hm, hg⟩

/-! ## Clock near the bend -/

section clock
open Cyl

variable [Epoch] {n : ℕ} {D : Reed n} {A : ℋ Rail} {t : ℋ ℝ}

omit [Epoch] in
lemma cabin {x y : ℋ (X 4)} (hx : Ev (rad x ≤ 0.6)) (he : Fleck y x) :
    Ev (mix .inner =ᶠ[𝓝 y] fun _ => dtCov) := by
  have hr : Continuous rad := continuous_len.comp X.continuous_tail
  have hd : Ev (len (X.tail y - X.tail x) < 0.1) :=
    (continuous_len.continuousAt.tendsto.comp he.tail.cv).eventually
      (gt_mem_nhds (by norm_num))
  evt [hx, hd]
  have hlt : rad y < 0.75 := by
    unfold rad at hx ⊢
    price! only [hx, hd, abs_len_sub_len_le (X.tail y) (X.tail x)]
  exact (hr.continuousAt.eventually (gt_mem_nhds hlt)).mono fun _ h => mix_inner h.le

lemma Ready.zero_time (h : Ready D A) : Rail.At A 0 :=
  h.pilot.order.mono fun ho => ⟨by price! only [ho], ho.2.2⟩

lemma Ready.bright_time (h : Ready D A) (ht : Fleck t 0) :
    Ev (A.c.s.lo ≤ t ∧ A.mast + 1 < t) := by
  evt [h.pilot.order, ht.ev zero_lt_one] with ho ht
  price only [ho, ht]

variable [Steering] {w : ℋ Wind}

/-- Pure clock in a power halo through the bend time. -/
lemma Ready.cabin {s : ℋ ℝ} (h : Ready D A) (hw : Fleck w A.key)
    (ha : Rail.At A t) (ht0 : Ev (t ≤ 0)) (hs : Fleck s t) :
    Ev ((boat D A).T =ᶠ[𝓝 ((boat D A).E s w)] fun _ => dtCov) := by
  have ht : Rail.Reach A t := ⟨_, ha, .refl _⟩
  have hp : Point D A s w := ⟨h, reach_near ht hs, hw⟩
  by_cases hb : Ev (A.mast ≤ s)
  · have sun : Sun D A s w := ⟨hp, hb⟩
    exact Deck.cabin (h.pilot.inner _ ht ht0) (sun.halo.trans (h.abeam ht hs))
  · have moon : Moon D A s w :=
      ⟨hp, (Ev.not_iff.mpr hb).mono fun hh => by price only [hh]⟩
    evt [moon.calm.deep] with hd
    rw [Launch.E, hd.push]
    exact (perch_deep hd).clock

/-- Mixed clock time agrees with cylinder time at all launch queries
here (shutter near the bend, or even a power halo in launch variables).
Apply `cabin` on the entire interval from launch on such a ray and
use the clock propagation theorem. -/
lemma Ready.clocked (h : Ready D A) (ht : Fleck t 0) (hw : Fleck w A.key) :
    Ev (∀ᶠ z in 𝓝 (t, w), (boat D A).E z.1 z.2 0 = z.1) := by
  have ha := h.zero_time
  have hp : Point D A t w := ⟨h, ⟨0, ha, ht⟩, hw⟩
  have hr : Ev ((boat D A).Runs t w) :=
    hp.clear.mono fun hh => hh.self_of_nhds.runs
  have hc : Ev (∀ s ∈ uIcc A.c.s.lo t,
      (boat D A).T =ᶠ[𝓝 ((boat D A).E s w)] fun _ => dtCov) := by
    refine Ev.forall_iff.mpr fun s => Ev.imp_iff.mpr fun hs => ?_
    have hr : Ev (s ∈ Icc A.c.s.lo t) := by
      evt [hs, h.bright_time ht] with hs hlo
      rwa [uIcc_of_le hlo.1] at hs
    have hs' : Rail.At A (min s 0) := by
      evt [hr, ha]
      exact ⟨le_min hr.1 ha.1, (min_le_right ..).trans ha.2⟩
    apply h.cabin hw hs' (Ev.all (min_le_right ..))
    apply ht.of_le
    evt [hr]
    price only [hr.2]
  evt [hr, hc]
  exact hr.time_germ hc

end clock

/-! ## Retarded agreement

For x in the prefix, compare launches through time slide(x). The
reference embedded axis lies over the whole launch segment, by
continuity of the slide on the prefix. Thus the Launch.Same
criterion applies. The latch only uses a shorter segment.
-/

/-- Enough agreement for the ray query. We do have full-chart equality
here (by poses), but the metric agreement is only along a prefix. -/
structure Echo (L M : Launch) (s : ℝ) (w : Wind) : Prop extends L.Same M s w where
  order : L.lo ≤ L.mid
  mid : M.mid = L.mid
  same_C : M.C = L.C

namespace Echo
variable {L M : Launch} {s : ℝ} {w : Wind}
variable (h : Echo L M s w)
include h

lemma eventually : ∀ᶠ z in 𝓝 (s, w), Echo L M z.1 z.2 :=
  h.toSame.eventually.mono fun _ hz => ⟨hz, h.order, h.mid, h.same_C⟩

lemma shorter {r : ℝ} (hr : r ∈ uIcc L.lo s) : Echo L M r w :=
  { h with
    toRuns := h.toRuns.mono hr
    G := fun _ ht => h.G _ (uIcc_subset_uIcc_left hr ht)
    T := fun _ ht => h.T _ (uIcc_subset_uIcc_left hr ht) }

lemma E : M.E s w = L.E s w := congrArg Prod.fst h.state

lemma g : M.g =ᶠ[𝓝 (L.E s w)] L.g := by
  filter_upwards [h.G s right_mem_uIcc] with y hy
  rw [Launch.g, hy]; rfl

lemma g_val : M.g (M.E s w) = L.g (L.E s w) := by
  rw [h.E]; exact h.g.eq_of_nhds

lemma null : Rig.null M s w = Rig.null L s w := by
  rw [Rig.null, h.g_val, Launch.N, h.state]; rfl

lemma prop (hs : L.mid ≤ s) : M.B s w = L.B s w :=
  h.B (h.shorter (mem_uIcc.mpr (Or.inl ⟨h.order, hs⟩))).toSame h.mid

lemma plane (hi : Ice L s w) : Rig.deepWall M s w = Rig.deepWall L s w := by
  funext x
  rw [Rig.deepWall, h.same_C, (h.Z hi.deep (by rw [h.same_C]; exact fun _ _ => .refl _ _)).2]
  rfl

lemma basis (hs : L.mid ≤ s) (hi : Ice L s w) : Rig.basis M s w = Rig.basis L s w := by
  rw [Rig.basis, h.plane hi, h.prop hs, h.g_val]; rfl

lemma screen (hs : L.mid ≤ s) (hi : High L s w) (lift) :
    Rig.screen M s w lift = Rig.screen L s w lift := by
  obtain ⟨hl, hl'⟩ := interval hs
  have hu : Rig.latch L s ∈ uIcc L.lo s :=
    mem_uIcc.mpr (Or.inl ⟨h.order.trans hl, hl'.trans (min_le_right ..)⟩)
  have he : Rig.latch M s = Rig.latch L s := by rw [Rig.latch, h.mid]; rfl
  funext i
  rw [Rig.screen, Rig.spindle, he, (h.shorter hu).basis hl hi.atLatch, h.prop hs, h.null]; rfl

lemma wall (hs : L.mid ≤ s) (hi : High L s w) (lift x) :
    Rig.wall M s w lift x = Rig.wall L s w lift x := by
  have hc : conn M.g (L.E s w) = conn L.g (L.E s w) :=
    funext (conn_congr h.g.eq_of_nhds h.g.fderiv_eq)
  rw [Rig.wall, h.screen hs hi, h.E, Rig.quadStep, hc]; rfl

/-- Equality at the query: for each active term we have Echo data on
the relevant prefix. In particular Gram–Schmidt data used in `basis`
are from no later than the query. -/
lemma sail (hc : Clear L s w) (lift x) :
    Rig.sail M s w lift x = Rig.sail L s w lift x := by
  have he : Rig.weight M s = Rig.weight L s := by rw [Rig.weight, h.mid]; rfl
  rw [Rig.sail, Rig.sail, he]
  refine congrArg₂ (· + ·) ?_ ?_
  · by_cases hw : Rig.weight L s = 0
    · simp [hw]
    have hs : L.mid ≤ s := by
      by_contra! hh; exact hw (deep (by price only [hh]))
    rw [h.wall hs (hc.high hw)]
  · by_cases hw : Rig.weight L s = 1
    · simp [hw]
    rw [h.plane (hc.ice hw)]

end Echo

/-- Enough to have host metric agreement along this one label,
and even only on axis; we get exact agreement of embedded germs.
There's no need for monotonicity to get coverage. -/
lemma compare_launch {L M : Launch} {x : X 4} {s : Span} {σ : Seed}
    (hlo : M.lo = L.lo) (hm : M.mid = L.mid) (ho : L.lo ≤ L.mid)
    (ht : L.lo ≤ x 3) (hc : M.C = L.C) (hT : M.T = L.T)
    (hf : σ.slide s (x 0) L.lo = L.lo)
    (hp : ∀ t ∈ Icc L.lo (x 3), Tide L s σ (x 0) t ∧
      M.G =ᶠ[𝓝 (Rig.embedding L s σ (ax (x 0) t))] L.G) :
    Rig.embedding L s σ =ᶠ[𝓝 x] Rig.embedding M s σ := by
  let f := σ.slide s (x 0)
  have hcont : ContinuousOn f (uIcc L.lo (x 3)) := by
    rw [uIcc_of_le ht]
    intro t ht
    exact (hp _ ht).1.diff_t.continuousAt.continuousWithinAt
  have h := (hp _ ⟨ht, le_rfl⟩).1
  have he : Echo L M (f (x 3)) (σ.label (x 0)) := by
    refine ⟨⟨h.sample.runs, hlo, by rw [hc], ?_, fun _ _ => by rw [hT]⟩, ho, hm, hc⟩
    intro r hr
    have hh : r ∈ uIcc (f L.lo) (f (x 3)) := by rw [show f L.lo = _ from hf]; exact hr
    obtain ⟨t, ht', rfl⟩ := intermediate_value_uIcc hcont hh
    rw [uIcc_of_le ht] at ht'
    obtain ⟨a, b⟩ := hp t ht'
    rw [a.base] at b
    exact b
  have he' := h.diff.continuousAt.eventually he.eventually
  have hx : Tendsto (fun y : X 4 => (y 0, y 3)) (𝓝 x) (𝓝 (x 0, x 3)) :=
    (by fun_prop : ContinuousAt (fun y : X 4 => (y 0, y 3)) x)
  filter_upwards [hx.eventually he', hx.eventually h.clear] with y hy hc
  exact (hy.sail hc _ _).symm

/-- Two builds. Use the first as reference. Same inputs needed
for prefixes; top times need not match. -/
structure Films [Epoch] (D : Reed 0) (A : ℋ Rail) (σ : ℋ (X 0 → Seed))
    (D' : Reed 0) (A' : ℋ Rail) (σ' : ℋ (X 0 → Seed)) (hi : ℋ ℝ) : Prop where
  etch : Etch D A σ
  etch' : Etch D' A' σ'
  rail : Ev (A.c.center = A'.c.center ∧ A.c.s = A'.c.s ∧ A.mast = A'.mast)
  seed : Ev (σ D.p = σ' D'.p)
  pose : Ev ((D.L D.p).pose = (D'.L D'.p).pose)
  top : Ev (hi ≤ A.c.hi ∧ hi ≤ A'.c.hi)
  host (x : ℋ (X 4)) (hx : On A x) (ht : Ev (x 3 ≤ hi)) :
    Ev (∀ᶠ z in 𝓝 (emb D A σ D.p x + A.c.offset),
        (D.L D.p).G z = (D'.L D'.p).G z ∧ (D.L D.p).a z = (D'.L D'.p).a z)

variable [Epoch] {D D' : Reed 0} {A A' : ℋ Rail}
  {σ σ' : ℋ (X 0 → Seed)} {hi : ℋ ℝ} {x : ℋ (X 4)}

namespace Films
variable (h : Films D A σ D' A' σ' hi)
include h

lemma base (hx : On A x) (ht : Ev (x 3 ≤ hi)) :
    Ev (∀ᶠ z in 𝓝 (emb D A σ D.p x),
      (D.base A D.p).G z = (D'.base A' D'.p).G z ∧
      (D.base A D.p).a z = (D'.base A' D'.p).a z) := by
  evt [h.host _ hx ht, h.rail] with hg hr
  dsimp only [Reed.base, Loom.center, Loom.ambient]
  rw [← hr.1]
  exact ((tendsto_id.add_const A.c.offset).eventually hg :)

lemma line [Ladder] [Steering] (hx : On A x) (ht : Ev (x 3 ≤ hi)) :
    Ev (∀ t ∈ Icc A.c.s.lo (x 3),
      Tide (boat D A) A.c.s (σ D.p) (x 0) t ∧
      (boat D' A').G =ᶠ[𝓝 (emb D A σ D.p (ax (x 0) t))] (boat D A).G) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun hr => ?_
  let y : ℋ (X 4) := ax (x 0) t
  have hy : On A y := by
    unfold On; evt [hx, hr]
    refine ⟨⟨hx.1.1, ?_⟩, hr.1, hr.2.trans hx.2.2⟩
    have e : xx y = 0 := xx_ixt (x 0) 0 t
    rw [e, norm_zero]
    exact (norm_nonneg _).trans hx.1.2
  have hh : Ev (y 3 ≤ hi) := by evt [ht, hr]; exact hr.2.trans ht
  evt [(h.etch.look hy).tide, h.base hy hh] with a b
  exact ⟨a.self_of_nhds, b.mono fun _ h => congrArg ER.unpack h.1.symm⟩

/-- Actual germs agree via `compare_launch`. -/
lemma past [Ladder] [Steering] (hx : On A x) (ht : Ev (x 3 ≤ hi)) :
    Ev (emb D A σ D.p =ᶠ[𝓝 x] emb D' A' σ' D'.p) := by
  evt [h.line hx ht, hx, h.rail, h.seed, h.pose, h.etch.pilot.order,
    h.etch.narrow.ev zero_lt_one, h.etch.r_pos] with hl hx hv hs hp ho hr hr'
  dsimp only [emb]
  rw [← hs, ← hv.2.1]
  refine compare_launch ?_ hv.2.2.symm ho.1 hx.2.1 ?_ rfl ?_ hl
  · exact congrArg Span.lo hv.2.1.symm
  · simp only [Reed.plot, Rail.launch, Rail.map, Loom.chart, Loom.center, hp, hv.1]
  · refine Slide.outside _ _ _ _ hr' ?_
    change _ ≤ A.c.s.lo ^ 2
    price only [ho, hr]

lemma both (hx : InTube A.c.s hi x) : On A x ∧ On A' x ∧ Ev (x 3 ≤ hi) := by
  obtain ⟨hc, n, ht⟩ := hx
  unfold On
  rw [← Ev.and_iff, ← Ev.and_iff]
  evt [hc, ht, h.etch.width_pos, h.top, h.rail] with hc ht hw hp hv
  rw [← hv.2.1]
  have hh : x 3 ≤ hi := ht.2.trans (sub_le_self _ (by positivity))
  exact ⟨⟨hc, ht.1, hh.trans hp.1⟩, ⟨hc, ht.1, hh.trans hp.2⟩, hh⟩

open Ribbon.ScaleGeom
omit [Epoch] h in
lemma frameEq (s : Span) {B B' : Ambient} {F F' : X 4 → X 4} {x}
    (he : F =ᶠ[𝓝 x] F') (hg : B.G (F x) = B'.G (F x)) :
    frame s B F x = frame s B' F' x := by
  unfold frame ScaleGeom.V ScaleGeom.H G Ambient.metric
  rw [← he.eq_of_nhds, jac_congr he, hg]

/-- Get all the germs the solver needs in the prefix (parameter space
is trivial). Frame from embedding agreement; inverse from uniqueness. -/
lemma agree [Ladder] [Steering] :
    { D.test A with hi }.Agree D.p (D.draw A σ) (D'.draw A' σ') where
  tube x hi := by
    obtain ⟨hx, _, ht⟩ := h.both hi
    evt [h.past hx ht, h.base hx ht, h.rail, (h.etch.master hx).fw.continuous] with he hg hv hc
    rw [draw_eq, draw_eq]
    filter_upwards [hc.eventually hg, (continuous_snd.tendsto (D.p, x)).eventually
      he.eventuallyEq_nhds] with z hg he
    rw [Subsingleton.elim D.p z.1, Subsingleton.elim D'.p z.1] at hg he
    refine ⟨he.eq_of_nhds, ?_⟩
    dsimp only [tape]
    rw [← hv.2.1]
    exact frameEq _ he hg.1
  base x hi := by
    obtain ⟨hx, hx', ht⟩ := h.both hi
    have p := h.etch.master hx
    evt [h.past hx ht, h.base hx ht, p.back.continuous, p.eq, p.right, (h.etch'.master hx').left]
      with he hg hc hx hr hl
    -- Carry second left inverse and germ agreement to the
    -- common target via first right inverse.
    have ht : Tendsto (fun z : X 0 × X 4 => (z.1, backMap D A σ z.1 z.2))
        (𝓝 (D.p, emb D A σ D.p x)) (𝓝 (D'.p, x)) := by
      rw [Subsingleton.elim D'.p D.p]
      exact (continuous_fst.tendsto _).prodMk_nhds (by simpa only [uncurry, hx] using! hc.tendsto)
    rw [draw_eq, draw_eq]
    dsimp only [tape]
    filter_upwards [hr, ht.eventually hl,
      ht.eventually ((continuous_snd.tendsto (D'.p, x)).eventually he),
      (continuous_snd.tendsto (D.p, _)).eventually hg] with z hr hl he hg
    rw [Subsingleton.elim D.p z.1, Subsingleton.elim D'.p z.1] at hg he
    rw [← he, hr] at hl
    exact ⟨hl.symm, hg.1, hg.2, rfl⟩

end Films

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck
