module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist.Scene
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Visit

/-!
# Cruise geometry and the twist induction

We first develop the geometry available on a cell with
admissible cap parameter y (`Floor`). We will need:

* the duct chart symbol estimates, with anisotropy on legs near bends;
* a way to build cruise motions from duct-chart leaps;
* plots along cruises for gentle coefficients of scripts;
* plots of the leading-order propagation between moving times.

Duct propagation is handled with two bounds: the global propagation
symbol estimate, or the short-time one within an interaction at
a gate. The latter matters for getting the better cap when a duct
at a gate has insufficient estimates globally.

This lets us finish the induction for the motion invariant,
`Rule.Works.script`. It also applies to outgoing traces by
`Rule.Preserved.give`.

Finally: recovering caps from shift tests (including in isotropic charts);
a simple specialization of the invariant with free motion; low inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist

set_option autoImplicit false

@[expose] public section
noncomputable section

-- Uniform Kit for the geometry and script API.

set_option linter.unusedSectionVars false

open scoped Price VDom

open scoped Accelerate
open Fifth Scale Cell

variable [Epoch] [Kit]

open ER
open scoped Matrix Matrix.Norms.Elementwise

variable {c : ℋ Cell} {p : ℋ Port} {x x' r : ℋ (X 4)}
  {w w' : ℋ (X 3)} {s t u : ℋ ℝ} {y : ℝ}

/-! ### Stability of the time rate -/

theorem off_step (hx : OffBend x) (he : K.Fine 0 (x' - x)) : OffBend x' := by
  intro w hw
  vdom [hx w hw, he]

theorem time_same (c : ℋ Cell) (d : ℝ) (he : K.Fine 0 (x' - x)) :
    timeCap c d x = timeCap c d x' := by
  have e : OffBend x ↔ OffBend x' := ⟨(off_step · he), (off_step · he.back)⟩
  classical
  exact if_congr (or_congr Iff.rfl e) rfl rfl

theorem time_eq (c : ℋ Cell) (d : ℝ) (he : Ev (x = x')) :
    timeCap c d x = timeCap c d x' :=
  time_same c d (Fine.via_eq he).back

theorem le_time (c : ℋ Cell) (d : ℝ) (x : ℋ (X 4)) : d ≤ timeCap c d x := by
  unfold timeCap; split
  · exact le_rfl
  · exact le_max_left ..

theorem time_le (c : ℋ Cell) (d : ℝ) (x : ℋ (X 4)) : timeCap c d x ≤ max d (2 * a) := by
  unfold timeCap; split
  · exact le_max_left ..
  · exact le_rfl

theorem time_interaction (hl : Ev (c.leg = none)) (d : ℝ) (x : ℋ (X 4)) :
    timeCap c d x = d :=
  ite_eq_left (.inl hl)

theorem time_iso {d : ℝ} (hd : 2 * a ≤ d) (c : ℋ Cell) (x : ℋ (X 4)) : timeCap c d x = d :=
  le_antisymm ((time_le c d x).trans (max_le le_rfl hd)) (le_time ..)

/-! ### A little extra space in time

We include the reference points in the estimates for propagators. -/

local macro "fair" : tactic => `(tactic| (have : Ladder := inferInstance; price))

/-- Scale of cut width. -/
abbrev Small {E : Type} [Norm E] (x : ℋ E) : Prop :=
  K.Bd (-0.998 * a) x

/-- Time in window enlarged by any amount on scale of cut width. -/
def Span (c : ℋ Cell) (s : ℋ ℝ) : Prop :=
  ∃ t : ℋ ℝ, Window c t ∧ Small (s - t)

theorem small_fine {E : Type} [NormedAddCommGroup E] {x : ℋ E} (hy : a ≤ y)
    (hx : K.Fine y x) : Small x :=
  hx.bd.mono (by fair)

theorem small_cut (hs : Ev (|s| ≤ cutWidth)) : Small s :=
  by vdom [hs, cut_mag]

theorem small_uIcc (hs : Small (s - t)) {v : ℋ ℝ}
    (hu : Small (u - t)) (hv : Ev (v ∈ Set.uIcc s u)) : Small (v - t) := by
  change Ev (min s u ≤ v ∧ v ≤ max s u) at hv
  vdom [hs, hu, hv]

theorem span (hs : Window c s) : Span c s :=
  ⟨s, hs, Bd.stay⟩

namespace Span

theorem nudge (hs : Span c s) (ht : Small (t - s)) : Span c t :=
  let ⟨_, hw, h⟩ := hs
  ⟨_, hw, ht.hop h⟩

theorem congr (hs : Span c s) (he : Ev (s = t)) : Span c t :=
  hs.nudge (.back (.via_eq he))

theorem short (hs : Span c s) (hl : Ev (c.leg = none)) : Small (s - c.center) :=
  let ⟨_, hw, h⟩ := hs
  h.hop (hw.bd_center hl)

theorem close (hs : Span c s) (ht : Span c t) (hl : Ev (c.leg = none)) : Small (t - s) :=
  (ht.short hl).hop (hs.short hl).back

theorem center (hp : Has c p) : Span c c.center :=
  ⟨c.lo, window_start hp.ok, small_cut (has_inCut hp).close⟩

theorem ref_gap (hp : Has c p) : Small ((c.outCut p).ref - c.hi) := by
  apply small_cut
  evt [(has_outCut hp).close] with h
  rwa [← (outCut_eqs c p).2.2]

theorem ref (hp : Has c p) : Span c (c.outCut p).ref :=
  ⟨c.hi, window_end hp.ok, ref_gap hp⟩

theorem duct (hs : Span c s) (hp : Has c p) (hw : Small w) :
    Duct.Here (c.tube p) (X.cons s w) := by
  obtain ⟨t, ht, he⟩ := hs
  apply duct_near hp (ht.here hp hw)
  simp_rw [← X.cons_sub]
  exact he.cons (.stay)

end Span

/-- Forward evolution up to bounded-time margin. -/
def Before (s t : ℋ ℝ) : Prop := ∃ C : ℝ, Ev (s ≤ t + C)

namespace Before
open scoped VPrice

theorem trans (hs : Before s t) (ht : Before t u) : Before s u := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  exact ⟨b + a, by vdom [ha, hb]⟩

theorem small (h : Small (s - t)) : Before s t :=
  ⟨1, by evt [lt_one (by fair) h] with h'; vprice⟩

theorem byExp (h : Before s t) : By s t :=
  let ⟨_, he⟩ := h
  .of_bdd _ (by evt [he]; exact sub_le_iff_le_add'.mpr he)

theorem lo (hs : Window c s) : Before c.lo s := by
  refine ⟨1, ?_⟩
  evt [hs.during le_rfl, cut_small] with h h'; have := h.1; price

theorem center (hp : Has c p) (hs : Window c s) : Before c.center s :=
  (small (small_cut (has_inCut hp).close)).trans (lo hs)

end Before

theorem Span.bound (hs : Span c s) (ht : Span c t) (hc : Ev c.Ok) :
    K.Bd (duration c) (Real.exp (t - s)) := by
  obtain ⟨s₀, hs₀, hs⟩ := hs
  obtain ⟨t₀, ht₀, ht⟩ := ht
  have h := ht₀.since (hs₀.lo.trans (Before.small hs.back).byExp) hc
  exact .of_dom (((Before.small ht).byExp.dom _).trans h.dom)

/-! ### Gate/regular/global duct estimates -/

theorem gate_center [Cur] {g : Addr} {c : Cell} (he : c.vertex = .gate g) :
    c.center = (sillAt g c.ep).time := by
  rw [Cell.center, he, vertexTime_eq, event_gate]
  rfl

namespace Has

variable (hp : Has c p)
include hp

theorem good : DuctGood p (c.birthEp p) := GoodDucts.good _ hp.out

theorem geo : DuctGeo p (c.birthEp p) := DuctRegions.geo _ hp.out

end Has

theorem GateScene.interaction (h : GateScene c) : Ev (c.leg = none) :=
  (Ev.and_iff.mp h).1

/-- Sharper isotropic rate available here (using the gate-time estimates,
not just birth estimates). -/
theorem GateScene.sound (hg : GateScene c) (hp : Has c p)
    (hr : Duct.Here (c.tube p) r) (hs : Span c (r 0)) :
    Duct.Sound (c.tube p) (tensor g0) r (0.99 * a) (0.99 * a) := by
  obtain ⟨g, hv⟩ := Ev.exists_iff.mp (Ev.and_iff.mp hg).2
  have hd : Gated (c.tube p) (sillAt g c.ep) := by
    refine StableAttractors.Kit.visit_gated (p := p) (i := c.birthEp p) ?_
    evt [hp, hv]
    rw [← hv]
    exact ⟨hp.vertex, rfl⟩
  have hc := hv.mono gate_center
  have h := (hs.short hg.interaction).hop (.via_eq hc)
  apply (hd.near hr ?_).2
  vdom [h, show Ladder from inferInstance]

namespace Floor

theorem high (hy : z ≤ y) (ht : y ≤ 0.051) : Floor c y :=
  ⟨a_z.trans hy, ht, .inl hy⟩

variable (hy : Floor c y)
include hy

theorem le : a ≤ y := hy.1

theorem min_ge : a ≤ min y z := le_min hy.le a_z

theorem cases (hp : Has c p) :
    GateScene c ∨ z ≤ y ∨ (Ev (c.leg ≠ none) ∧ Ev (board.Regular p)) := by
  rcases hy.2.2 with h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · right; right
    obtain ⟨q, hq⟩ := Ev.exists_iff.mp h
    have hn : Ev (c.leg ≠ none) := by evt [hq]; simp [hq.1]
    refine ⟨hn, ?_⟩
    evt [hp, hn, hq]; rw [Option.some.inj ((hp.leg hn).symm.trans hq.1)]; exact hq.2

theorem safe : 0.99 * a ≤ min y z := le_trans (by fair) hy.min_ge

theorem clear (hp : Has c p) (hg : ¬ GateScene c) :
    Duct.Clear (c.tube p) (tensor g0) z (min y z) := by
  rcases (hy.cases hp).resolve_left hg with h | ⟨_, hr⟩
  · rw [min_eq_right h]
    exact Cell.clear hp
  · exact (hp.good.regular hr).cost (by fair) hy.safe

theorem sound_min (hp : Has c p)
    (hr : Duct.Here (c.tube p) r) (hs : Span c (r 0)) :
    Duct.Sound (c.tube p) (tensor g0) r
      (min (timeCap c y ((c.tube p).emb r)) z) (min y z) := by
  have hy' := le_time c y ((c.tube p).emb r)
  have h := hy.safe.trans (min_le_min_right z hy')
  rcases hy.cases hp with hg | hz | ⟨hn, hp'⟩
  · exact (hg.sound hp hr hs).cost h hy.safe
  · rw [min_eq_right hz, min_eq_right (hz.trans hy')]
    exact (Cell.clear hp).sound hr
  · by_cases hb : OffBend ((c.tube p).emb r)
    · exact (hp.geo.slow hr hp' hb).cost h hy.safe
    · apply ((hp.good.regular hp').sound hr).cost _ hy.safe
      rw [timeCap, ite_eq_right (not_or.mpr ⟨Ev.not_iff.mp hn, hb⟩)]
      exact le_min (le_max_right _ _) (by fair)

theorem sound (hr : Place c p r) :
    Duct.Sound (c.tube p) (tensor g0) r (timeCap c y ((c.tube p).emb r)) y :=
  (hy.sound_min hr.has hr.duct (span hr.window)).cost (min_le_left _ _) (min_le_left _ _)

theorem labels (hx : Here c x) :
    Labels c x (min (timeCap c y x) z) (min y z) where
  view := hx
  hy := hy.min_ge
  hyt := min_le_min_right _ (le_time _ _ _)
  ht := min_le_right _ _
  iso h := by rw [time_interaction h]
  sound p hp := by
    have hr := hx.place hp
    rw [← time_eq c y (hx.emb hp)]
    exact hy.sound_min hp hr.duct (span hr.window)

theorem at_event (hx : Here c x) (hp : Has c p) :
    Duct.Sound (c.tube p) (tensor g0) ((c.tube p).back x) (timeCap c y x) y :=
  ((hy.labels hx).sound p hp).cost (min_le_left _ _) (min_le_left _ _)

end Floor

/-! ### Chart leaps

A cruise requires wiggles in Eulerian and all duct coordinates. In fact
it suffices to check in one duct chart, where the time slot has
a potentially higher rate on legs near bends.

If this time rate is no higher we can check just in Eulerian coordinates. -/

abbrev BoxRate (c : ℋ Cell) (y : ℝ) (x : ℋ (X 4)) (i : Fin 4) :=
  split (timeCap c y x) y i

theorem box_rate (i : Fin 4) : y ≤ BoxRate c y x i :=
  split_le (le_time _ _ _) le_rfl i

theorem fine_of_box (he : K.FineBox (BoxRate c y x) r) : K.Fine y r :=
  (he.mono box_rate).fine

variable {h k : ℋ (Leap (X 4))}

namespace Floor

variable (hy : Floor c y)
include hy

theorem time_ge (x : ℋ (X 4)) : a ≤ timeCap c y x :=
  hy.le.trans (le_time _ _ _)

theorem time_near (he : K.Fine y (x' - x)) : timeCap c y x = timeCap c y x' :=
  time_same _ _ (he.mono (le_trans (by fair) hy.le))

theorem box_near (he : K.Fine y (x' - x)) : BoxRate c y x = BoxRate c y x' := by
  unfold BoxRate; rw [hy.time_near he]

theorem wander (hx : Here c x) (hp : Has c p) :
    K.Wander (timeCap c y x) (-timeCap c y x) (c.tube p).back x :=
  Cell.IMap.congrPt (hy.at_event hx hp).back_drift (hx.emb hp)

theorem pace (hr : Place c p r) :
    Pace (BoxRate c y ((c.tube p).emb r)) (-y) (c.tube p).emb r :=
  (hy.sound hr).emb_drift (le_time _ _ _)

theorem back (hx : Here c h.x) (hp : Has c p) (hh : Wiggle (timeCap c y h.x) h) :
    Wiggle (timeCap c y h.x) (h.map (c.tube p).back) := by
  apply hh.map
  intro x he
  have he' := he.mono (le_time _ _ _)
  rw [hy.time_near he']
  exact hy.wander (hx.nudge hy.le he') hp

theorem emb (hx : Place c p h.x)
    (hh : Box (BoxRate c y ((c.tube p).emb h.x)) h) :
    Wiggle y (h.map (c.tube p).emb) := by
  apply hh.map
  intro r he
  rw [hy.box_near (hx.fine hy.le (fine_of_box he))]
  exact hy.pace (hx.nudge hy.le (fine_of_box he))

end Floor

namespace Cruise

theorem eulerian (hy : Floor c y) (hx : Here c h.x) (hh : Wiggle (timeCap c y h.x) h) :
    Cruise c y h where
  base := hx
  euler := hh.mono (le_time _ _ _)
  time hp := (hy.back hx hp hh).head
  label hp := (hy.back hx hp hh).tail.mono (le_time _ _ _)

theorem interaction (hy : Floor c y) (hl : Ev (c.leg = none))
    (hx : Here c h.x) (hh : Wiggle y h) :
    Cruise c y h :=
  eulerian hy hx (by rwa [time_interaction hl])

end Cruise

/-- Duct-chart leap. -/
structure Chart (c : ℋ Cell) (y : ℝ) (p : ℋ Port) (h : ℋ (Leap (X 4))) : Prop where
  place : Place c p h.x
  box : Box (BoxRate c y ((c.tube p).emb h.x)) h

namespace Chart

variable (hh : Chart c y p h)
include hh

theorem wiggle : Wiggle y h := (hh.box.mono box_rate).wiggle

theorem path (hy : a ≤ y) (ht : dom t) : Place c p (h.path t) :=
  hh.place.nudge hy (hh.wiggle.step ht)

theorem back (hy : a ≤ y) :
    Same ((h.map (c.tube p).emb).map (c.tube p).back) h where
  x := hh.place.back
  path ht := (hh.path hy ht).back

theorem cruise (hy : Floor c y) :
    Cruise c y (h.map (c.tube p).emb) := by
  have hw := hy.emb hh.place hh.box
  by_cases hl : Ev (c.leg = none)
  · exact .interaction hy hl hh.place.here hw
  replace hl := Ev.not_iff.mpr hl
  have same (p' : ℋ Port) (hp' : Has c p') :
      Same h ((h.map (c.tube p).emb).map (c.tube p').back) :=
    (hh.back hy.le).symm.trans (.of_eq (by evt [hh.place.has.leg hp' hl] with he; rw [he]))
  exact ⟨hh.place.here, hw,
    fun hp' => hh.box.head.congr ((same _ hp').map (· 0)),
    fun hp' => hh.box.tail.congr ((same _ hp').map X.tail)⟩

end Chart

namespace Cruise

theorem congr (hh : Cruise c y h) (he : Same h k) : Cruise c y k where
  base := hh.base.congr he.x
  euler := hh.euler.congr he
  time hp := by
    rw [← time_eq c y he.x]
    exact (hh.time hp).congr (he.map _)
  label hp := (hh.label hp).congr (he.map _)

theorem split (hh : Cruise c y h) (hy : a ≤ y) (hp : Has c p) :
    Same (ray c p (h.map (c.tube p).time) (h.map (c.tube p).labels)) h where
  x := hh.base.event hp
  path ht := (hh.path hy ht).event hp

theorem box (hh : Cruise c y h) (hp : Has c p) :
    Box (BoxRate c y h.x) (h.map (c.tube p).back) :=
  makeBox (hh.time hp) (hh.label hp)

theorem chart (hh : Cruise c y h) (hp : Has c p) :
    Chart c y p (h.map (c.tube p).back) := by
  refine ⟨hh.base.place hp, ?_⟩
  unfold BoxRate
  simp only [Leap.map_x]
  rw [time_eq _ _ (hh.base.emb hp)]
  exact hh.box hp

theorem emb (hh : Cruise c y h) (hy : a ≤ y) (hp : Has c p) :
    Same ((h.map (c.tube p).back).map (c.tube p).emb) h where
  x := hh.base.emb hp
  path ht := (hh.path hy ht).emb hp

end Cruise

/-! ### Moving in ray coordinates

We can make a move from a good label leap and any allowed time leap.
Conversely we can split a move of interest.
-/

namespace Rule

variable {R : Rule} {P : Policy} {L : ℋ (Leap (X 3))} {s : ℋ (Leap ℝ)}

namespace Course

variable (hs : R.Course c p L s)
include hs

theorem wiggle : Wiggle R.y s :=
  hs.swing.mono (le_time ..)

theorem passage : Passage c p s.x L.x :=
  passage_width hs.has hs.window hs.good.width

theorem passage_path (hy : a ≤ R.y) (ht : dom t) :
    Passage c p (s.path t) (L.path t) :=
  passage_width hs.has (window_nudge hs.window hy (hs.wiggle.step ht)) (hs.good.path hy ht)

theorem place : Place c p (X.cons s.x L.x) :=
  Twist.place hs.has hs.window hs.good.width

theorem here : Here c (ray c p s L).x := hs.place.here

theorem chart : Chart c R.y p (s.cons L) :=
  ⟨hs.place, hs.swing.splitBox hs.good.wiggle⟩

theorem cruise (hy : Floor c R.y) : Cruise c R.y (ray c p s L) :=
  hs.chart.cruise hy

theorem time (hy : a ≤ R.y) : Same ((ray c p s L).map (c.tube p).time) s where
  x := hs.place.time
  path ht := (hs.chart.path hy ht).time

theorem label (hy : a ≤ R.y) : Same ((ray c p s L).map (c.tube p).labels) L where
  x := hs.place.label
  path ht := (hs.chart.path hy ht).label

/-- Vertical convexity for the basic course requirement
(i.e., before adding the policy constraint on allowed times). -/
theorem mix {t : ℋ (Leap ℝ)} (ht : R.Course c p L t)
    (he : Ev (s.x = t.x)) {u : ℋ ℝ} (hu : dom u) :
    R.Course c p L (s.mix t u) := by
  have hm : Ev (s.x = (s.mix t u).x) := by evt [he]; simp [he]
  have of {s t : ℋ (Leap ℝ)} (he : Ev (s.x = t.x)) :
      timeCap c R.y (ray c p s L).x = timeCap c R.y (ray c p t L).x :=
    time_eq _ _ (by evt [he]; simp [ray, he])
  refine ⟨hs.has, hs.good, hs.window.congr hm, ?_⟩
  rw [← of hm]
  exact hs.swing.mix (by rw [of he]; exact ht.swing) hu

end Course

theorem Can.move (hs : R.Can P c p L s) (hw : R.Works P c) :
    R.Move P c (ray c p s L) :=
  ⟨hs.cruise hw.floor, hs.ok⟩

theorem Move.congr (hh : R.Move P c h) (hw : R.Works P c) (he : Same h k) :
    R.Move P c k :=
  ⟨hh.toCruise.congr he,
    hw.perturb hh (hh.toCruise.congr he) he.x fun _ ht => (Fine.via_eq (he.path ht)).back⟩

theorem Move.can (hh : R.Move P c h) (hw : R.Works P c) (hp : Has c p)
    (hl : R.Good p (h.map (c.tube p).labels)) :
    R.Can P c p (h.map (c.tube p).labels) (h.map (c.tube p).time) where
  has := hp
  good := hl
  window := hh.base.window hp
  swing := by rw [time_eq _ _ (hh.split hw.rate hp).x]; exact hh.time hp
  ok := (hh.congr hw (hh.split hw.rate hp).symm).ok

/-- Bridge condition when time leaps are unrestricted in duct coordinates. -/
theorem bridge_all (hp : Has c p) (hl : R.Good p L)
    (ha : ∀ s : ℋ (Leap ℝ), R.Course c p L s → P (ray c p s L)) :
    Bridge c (R.Can P c p L) := by
  have can {s : ℋ (Leap ℝ)} (hs : R.Course c p L s) : R.Can P c p L s := ⟨hs, ha _ hs⟩
  exact {
    lo := can ⟨hp, hl, window_start hp.ok, .still _⟩
    hi := can ⟨hp, hl, window_end hp.ok, .still _⟩
    vertical hs ht he _ hu := can (hs.mix ht.toCourse he (dom_Icc hu))
    horizontal := .inl ⟨0, fun _ ht => can ⟨hp, hl, ht, .line _ .zero⟩⟩ }

end Rule

/-! ### Chart symbols on a cruise -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ}

theorem asym_at {ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes E ι]
    {f : ℋ (E → F)} {x y : ℋ E} {d : ι → ℝ}
    (hf : K.ASym d b f x) (h : Ev (x = y)) : K.ASym d b f y where
  uc n hn := by evt [hf.uc n hn, h]; rwa [← h]
  bound w hw _ := (hf.bound w hw).congr (by evt [h]; rw [h])

abbrev Pull (c : ℋ Cell) (p : ℋ Port) (y b : ℝ) (f : ℋ (X 4 → E)) (x : ℋ (X 4)) :=
  K.ASym (BoxRate c y x) b (f ∘ (c.tube p).emb) ((c.tube p).back x)

namespace Cruise

theorem fixed_pull (hh : Cruise c y h) (hy : Floor c y) (hp : Has c p)
    {f : ℋ (X 4 → E)}
    (hf : ∀ x : ℋ (X 4), Here c x → K.Fine y (x - h.x) → Pull c p y b f x) :
    K.Plot .arc (fun t => f (h.path t)) := by
  refine ((hh.box hp).fixed (b := b) (f := f ∘ (c.tube p).emb) ?_).congr ?_
  · intro r he
    have hd := hh.base.place hp
    have hr := hd.nudge hy.le (fine_of_box he)
    have h := (hd.fine hy.le (fine_of_box he)).hop (.via_eq (hh.base.emb hp))
    rw [hy.box_near h]
    exact asym_at (hf _ hr.here h) hr.back
  · intro t ht
    evt [(hh.path hy.le ht).emb hp] with he; exact congrArg f he

theorem gentle (hh : Cruise c y h) (hy : Floor c y) {q : ℋ Far.Charge}
    (hq : Lives q h.x) {g : ℋ Scalar} (hg : Gentle c g) :
    K.Plot .arc (fun t => g q (h.path t)) := by
  obtain ⟨p, hp⟩ := hh.base.where
  obtain ⟨b, hg⟩ := hg
  refine hh.fixed_pull hy hp (b := b) ?_
  intro x hx he
  have hl := hq.nudge (he.mono hy.le)
  have h := ((hg _ hl.token x hx).2 hl _ _ (hy.labels hx)).2 p hp
  apply h.cost
  intro i
  apply kdom
  unfold BoxRate Twist.split
  split <;> exact min_le_left _ _

theorem matrix (hh : Cruise c y h) (hy : Floor c y) (hp : Has c p) :
    K.Plot .arc (fun t => jac (c.tube p).back (h.path t)) := by
  apply hh.fixed_pull hy hp (b := 0)
  intro x hx _
  exact (hy.at_event hx hp).jac_pull.mono (by vdom [])

end Cruise

/-! ### Propagator

The propagation estimates take three independent rates: one for each
endpoint time, and one for the label variable.

We work with real propagation matrices until taking plots.
-/

abbrev Args := ℝ × ℝ × X 3

theorem rates_le {σ σ' τ τ' y y' : ℝ}
    (hσ : σ ≤ σ') (hτ : τ ≤ τ') (hy : y ≤ y') (i : Unit ⊕ Unit ⊕ Fin 3) :
    K.g.Dom (Duct.rates σ τ y i) (K.val ^ stack σ' τ' y' i) := by
  rcases i with _ | (_ | _)
  · exact kdom hσ
  · exact kdom hτ
  · exact kdom hy

abbrev localTime (c : ℋ Cell) (y : ℝ) (p : ℋ Port) (s : ℋ ℝ) (w : ℋ (X 3)) :=
  timeCap c y ((c.tube p).emb (X.cons s w))

def flagMat [Cur] (c : Cell) (p : Port) (x : Args) : Matrix IdS IdS ℝ :=
  (c.tube p).prop .red frozenStar g0 x.1 x.2.1 x.2.2

theorem gate_path (hg : GateScene c) (hp : Has c p)
    (hs : Span c s) (ht : Span c t) (hw : Small w)
    (hu : Ev (u ∈ Set.uIcc s t)) :
    Duct.Sound (c.tube p) (tensor g0) (X.cons u w) (0.99 * a) (0.99 * a) := by
  have hs' := hs.nudge (small_uIcc Bd.stay (hs.close ht hg.interaction) hu)
  exact hg.sound hp (hs'.duct hp hw) (hs'.congr (by evt []; simp))

namespace Floor

variable (hy : Floor c y)
include hy

theorem flag (hp : Has c p) (hs : Span c s) (ht : Span c t) (hw : Small w)
    (hb : Before s t) :
    K.ASym (stack (localTime c y p s w) (localTime c y p t w) y)
      (2 * z + duration c) (flagMat c p) (s, t, w) := by
  have hs' := hs.duct hp hw
  have ht' := ht.duct hp hw
  by_cases hg : GateScene c
  · have hd : ¬ K.Lo (-(0.99 * a)) (t - s) := by
      vdom [hs.close ht hg.interaction, show 0 < a by fair]
    have h := (delivery hp).prop_sym_short hs' ht' (by fair) le_rfl
      (fun _ => gate_path hg hp hs ht hw) hd .red
    have hl : 0.99 * a ≤ y := le_trans (by fair) hy.le
    apply (h.mono ?_).cost (rates_le (hl.trans (le_time _ _ _)) (hl.trans (le_time _ _ _)) hl)
    vdom [duration_nonneg hp.ok, show 0 < z by fair]
  · have hz := min_le_right y z
    have hr : K.Lo (-min y z) (c.tube p).radius :=
      (duct_bounds hp).radius.mono (by have := hy.min_ge; fair)
    have sound₁ := hy.sound_min hp hs' (hs.congr (by evt []; simp))
    have sound₂ := hy.sound_min hp ht' (ht.congr (by evt []; simp))
    have h := (delivery hp).prop_sym hs' ht' (le_trans (by fair) hy.min_ge)
      hz (hy.clear hp hg) hr hb (min_le_min_right z (le_time _ _ _))
      (min_le_min_right z (le_time _ _ _)) sound₁ sound₂ .red
    apply (h.mono ?_).cost (rates_le (min_le_left _ _) (min_le_left _ _) (min_le_left _ _))
    simp only [Duct.size]
    vdom [hs.bound ht hp.ok]

theorem local_near (hp : Has c p) (hs : Span c s) (hw : Small w)
    (ht : K.Fine (localTime c y p s w) (t - s)) (he : K.Fine y (w' - w)) :
    localTime c y p s w = localTime c y p t w' := by
  apply hy.time_near
  apply duct_fine hp (hs.duct hp hw) hy.le
  simp_rw [← X.cons_sub]
  exact fine_of_box (fine_cons ht he)

end Floor

section

variable {s t : ℋ (Leap ℝ)} {L : ℋ (Leap (X 3))}

theorem sail_plot (hy : Floor c y) (hp : Has c p)
    (hw : Small L.x) (hL : Wiggle y L)
    (hs : Span c s.x) (ht : Span c t.x)
    (hσ : Wiggle (localTime c y p s.x L.x) s)
    (hτ : Wiggle (localTime c y p t.x L.x) t)
    (hb : Before s.x t.x) :
    K.Plot .arc (fun u => sailMap (c.tube p) (s.path u) (t.path u) (L.path u)) := by
  have box := hσ.stackBox hτ hL
  refine (box.fixed (b := 2 * z + duration c) (f := flagMat c p) ?_).map dye
  intro r hr
  obtain ⟨he, hf, h⟩ := stack_box.mp hr
  have hs' : Small (r.1 - s.x) := small_fine (hy.time_ge _) he
  have ht' : Small (r.2.1 - t.x) := small_fine (hy.time_ge _) hf
  have hw' : Small (r.2.2 - L.x) := small_fine hy.le h
  rw [hy.local_near hp hs hw he h, hy.local_near hp ht hw hf h]
  exact hy.flag hp (hs.nudge hs') (ht.nudge ht') (hw'.land hw)
    ((Before.small hs').trans (hb.trans (Before.small ht'.back)))

namespace Rule

variable {R : Rule}

theorem Course.inbound (ht : R.Course c p L t) (hy : Floor c R.y) :
    K.Plot .arc (fun u => sailMap (c.tube p) c.center (t.path u) (L.path u)) :=
  sail_plot (s := .still c.center) hy ht.has ht.good.width.broad ht.good.wiggle
    (Span.center ht.has) (span ht.window) (Wiggle.still _) ht.swing
    (.center ht.has ht.window)

theorem Course.sail (hs : R.Course c p L s) (ht : R.Course c p L t)
    (hy : Floor c R.y) (hb : Before s.x t.x) :
    K.Plot .arc (fun u => sailMap (c.tube p) (s.path u) (t.path u) (L.path u)) :=
  sail_plot hy hs.has hs.good.width.broad hs.good.wiggle
    (span hs.window) (span ht.window) hs.swing ht.swing hb

theorem Good.outbound (hl : R.Good p L) (hy : Floor c R.y) (hp : Has c p) :
    K.Plot .arc (fun u => sailMap (c.tube p) c.hi (c.outCut p).ref (L.path u)) :=
  sail_plot (s := .still c.hi) (t := .still (c.outCut p).ref) hy hp
    hl.width.broad hl.wiggle (span (window_end hp.ok)) (Span.ref hp)
    (Wiggle.still _) (Wiggle.still _) (Before.small (Span.ref_gap hp).back)

end Rule

end

/-! ## Motion test on scripts

We prove `Rule.Works.script`: the motion invariant, including
modulation, for all scripts if we have it for the LF and feed
inputs (with feed shade) and if the low tools preserve slow variation
on moves. We simultaneously have the support invariant
(already proved independently).

Crucially, we don't need cap information at rate y for the fields;
`Cell.Ready` is just a rough auxiliary bound. The geometry in coefficients
and propagators works at rate y or with a finer label rate, by what
we've just proved.
-/

/-! ### Differentiation -/

def Leap.offset (h : Leap E) (e : E) : Leap E :=
  ⟨h.x, fun t => h.path t + e⟩

theorem Floor.time_one (hy : Floor c y) (x : ℋ (X 4)) : timeCap c y x ≤ 1 :=
  (time_le _ _ _).trans (by have := hy.2.1; fair)

theorem Floor.rate_one (hy : Floor c y) (x : ℋ (X 4)) (i : Fin 4) :
    BoxRate c y x i ≤ 1 := by
  unfold BoxRate Twist.split
  split
  · exact hy.time_one x
  · exact hy.2.1.trans (by norm_num)

theorem Chart.offset (hh : Chart c y p h) (hy : Floor c y) {e : ℋ (X 4)} (he : K.Fine 1 e) :
    Chart c y p (h.offset e) := by
  refine ⟨hh.place, ?_, fun ht => ?_⟩
  · apply (hh.box.plot.add (.const he.bd.modt)).congr
    intro t _
    evt []
    exact (add_sub_right_comm _ _ _).symm
  · apply FineBox.hop _ (hh.box.step ht)
    exact (he.box.mono (hy.rate_one _)).congr (by evt []; simp [Leap.offset])

theorem Place.rough (hr : Place c p r) {f : ℋ (X 4 → E)}
    (hf : Pin 0.051 b f ((c.tube p).emb r)) :
    Pin 0.051 b (f ∘ (c.tube p).emb) r :=
  (map_emb (delivery hr.has) (by fair) hr.duct).pull hf

namespace Rule

variable {R : Rule} {P : Policy} {q : ℋ Far.Charge} {f : ℋ (ℝ → Scalar)}

/-- Along a move, and in duct coordinates offset slightly (keeping
the same base event), a moving field is still mode with the *same*
phase. -/
theorem offset (hw : R.Works P c) (hf : R.Moves P c f) (hq : Token q)
    (hh : R.Move P c h) (hp : Has c p) (e : ℋ (X 4)) (he : K.Fine 1 e) :
    K.Mode (R.phase c q h.x) (fun t =>
      f t q ((c.tube p).emb ((c.tube p).back (h.path t) + e))) := by
  have hc := ((hh.chart hp).offset hw.floor he).cruise hw.floor
  have hm := hw.perturb hh hc ((hh.base.emb hp).mono Eq.symm)
  refine (mode_phase ?_).mp (hf q hq _ ⟨hc, hm ?_⟩)
  · evt [hh.base.emb hp] with h; exact congrArg (R.phase c q) h
  · intro t ht
    have hx := hh.path hw ht
    apply Fine.hop _ (.via_eq (hx.emb hp))
    apply (hx.place hp).fine (by fair)
    exact he.congr (by evt []; simp [Leap.offset])

theorem duct_deriv (hw : R.Works P c) (hf : R.Moves P c f) (hr : Cell.Ready c dom f)
    (hq : Token q) (hh : R.Move P c h) (hp : Has c p) (i : Fin 4) :
    K.Mode (R.phase c q h.x) (fun t =>
      pd i (f t q ∘ (c.tube p).emb) ((c.tube p).back (h.path t))) := by
  obtain ⟨b, hf'⟩ := hr
  refine mode_pd (e := 0.051) (b := b) ?_ (offset hw hf hq hh hp) i
  intro t ht e he
  have hx := hh.path hw ht
  have hp' : Place c p ((c.tube p).back (h.path t) + e) :=
    (hx.place hp).nudge (by fair) (he.congr (by evt []; simp))
  exact hp'.rough (env_pin (hf' t ht) (by norm_num) hq hp'.here)

theorem recover {g : ℋ (X 4 → E)} (hx : Here c x) (hp : Has c p)
    (hg : Pin 0.051 b g x) (i : Fin 4) :
    Ev (∑ j : Fin 4, jac (c.tube p).back x j i •
        pd j (g ∘ (c.tube p).emb) ((c.tube p).back x)
      = pd i g x) := by
  have hi := hx.inside hp
  have hd := ((hx.place hp).rough (asym_at hg (hi.eq.mono Eq.symm))).uc.diff le_top
  have hb := (map_back (delivery hp) le_rfl hi).uc.diff le_top
  evt [hd, hb, (Cell.clear hp).works_back hi] with hd hb he
  refine (pd_comp i hd hb).symm.trans (pd_congr i ?_)
  exact he.mono fun _ h => congrArg g h.1

theorem Moves.pd (hf : R.Moves P c f) (hw : R.Works P c) (hr : Cell.Ready c dom f) (i : Fin 4) :
    R.Moves P c (fun t q => pd i (f t q)) := by
  intro q hq h hh
  obtain ⟨p, hp⟩ := hh.base.where
  have matrix (j : Fin 4) : K.Plot .arc (fun t => jac (c.tube p).back (h.path t) j i) :=
    ((hh.matrix hw.floor hp).map (ContinuousLinearMap.proj j)).map (ContinuousLinearMap.proj i)
  refine (Mode.sum Finset.univ (fun j _ =>
    (duct_deriv hw hf hr hq hh hp j).scale (matrix j))).congr ?_
  intro t ht
  obtain ⟨b, hf'⟩ := hr
  have hx := hh.path hw ht
  exact recover hx hp (env_pin (hf' t ht) (by norm_num) hq hx) i

/-! ### Transport -/

section

variable {u : ℋ (ℝ → Feed)} {v : ℋ (ℝ → Entry)}

/-- Moving before writing the transport output as charges. -/
def DuctMoves (R : Rule) (P : Policy) (c : ℋ Cell) (f : ℋ (ℝ → PathData)) : Prop :=
  ∀ (p : ℋ Port) (n : ℋ ℤ), Tone n →
  ∀ (L : ℋ (Leap (X 3))) (s : ℋ (Leap ℝ)), R.Can P c p L s →
  K.Mode (fun t => t * (n * R.freq p L.x))
    (fun t => f t p n (s.path t, L.path t))

theorem DuctMoves.write {f : ℋ (ℝ → PathData)} {i : IdS} (hf : R.DuctMoves P c f)
    (hw : R.Works P c)
    (ha : ∀ t : ℋ ℝ, dom t → (R.shade c).Allows c (piece (c.writeOut (f t)) i)) :
    R.Moves P c (fun t => piece (c.writeOut (f t)) i) := by
  refine moves_of_seen hw ha fun q h hh hs => ?_
  rcases write_split c q with he | ⟨p, n, he⟩
  · refine Mode.of_negl fun t ht => Negl.zero.congr ?_
    evt [he]; rw [piece, he]; rfl
  apply Pass.change _ (he.mono Eq.symm)
  have hs' := hs.congr hw.shade he
  obtain ⟨hp, hn, _⟩ := hs'.lives.harmonic hh.base
  have hg := hh.good hw hs'
  have hm := hf p n hn _ _ (hh.can hw hp hg)
  refine (mode_phase (R.phase_harm hp h.x n)).mpr ((hm.eval i).congr fun t ht => ?_)
  have hwd : Width ((c.tube p).labels (h.path t)) := hg.path hw.rate ht
  evt [write_harm hp hwd] with e
  rw [piece, e]; rfl

theorem Load.incoming (hu : R.Load c u) (hw : R.Works P c) :
    R.DuctMoves P c (fun t => c.incoming (u t)) := by
  intro p n hn L s hs
  by_cases h : Loaded c p
  · exact (((hu p hs.has h).mode n hn L hs.good).mulVec (hs.inbound hw.floor)).congr
      (by intro t ht; evt [received h] with e; symm; apply e)
  · exact Mode.zero.congr (by intro t ht; evt [dark h] with e; symm; apply e)

theorem Moves.ray (hv : R.Moves P c v) (hw : R.Works P c)
    {n : ℋ ℤ} (hn : Tone n) {L : ℋ (Leap (X 3))}
    {s : ℋ (Leap ℝ)} (hs : R.Can P c p L s) :
    K.Mode (fun t => t * (n * R.freq p L.x))
      (fun t => v t (.harm p n) (c.spot p (s.path t) (L.path t))) := by
  refine (mode_phase ?_).mp (hv _ (hn.mem_harm hs.has.out) _ (hs.move hw))
  evt [R.phase_harm hs.has (Twist.ray c p s L).x n, hs.place.label] with e h
  change (c.tube p).labels (Twist.ray c p s L).x = _ at h
  rw [e, h]

theorem Moves.evolving (hv : R.Moves P c v) (hw : R.Works P c)
    (hr : ∀ t : ℋ ℝ, dom t → Rough c (v t)) :
    R.DuctMoves P c (fun t => c.evolving (v t)) := by
  intro p n hn L s hs
  -- Time integral, endpoint t-dependent. Apply bridge lemma,
  -- which chains segments through the allowed leaps.
  have hc := hs.passage
  refine (hw.bridge hs.has hs.good).mode_integral
    (f := fun t => c.pushAlong p (v t (.harm p n)) (s.path t) (L.path t))
    (fun _ ha => ⟨ha.window, ha.wiggle.plot⟩) hs hc.length.modt ?_
  intro b hb hi
  constructor
  · -- Integrand has right modulation along allowed leap b.
    -- Propagation matrix from b to s, forward up to bounded margin.
    have h : Before b.x s.x := ⟨2, hc.since hi⟩
    exact (hv.ray hw hn hb).mulVec (hb.sail hs.toCourse hw.floor h)
  · intro t ht
    have h : Cont c (v t (.harm p n)) := fun _ => (hr t ht).cont (hn.mem_harm hs.has.out)
    exact (hs.passage_path hw.rate ht).pass_ct h (hb.passage_path hw.rate ht)

theorem Load.lift (hu : R.Load c u) (hw : R.Works P c) {i : IdS}
    (hr : Cell.Ready c dom (fun t => piece (c.liftIn (u t)) i)) :
    R.Preserved P c (fun t => piece (c.liftIn (u t)) i) := by
  have ha := fun (t : ℋ ℝ) ht => hw.shade.allows_lift (hu.shade ht) (rough hr (t := t) ht)
  refine ⟨ha _, ?_⟩
  simp_rw [lift_write] at ha ⊢
  exact (hu.incoming hw).write hw ha

theorem Preserved.flow (hv : R.Preserved P c v) (hw : R.Works P c)
    (hr : ∀ j, Cell.Ready c dom (fun t => piece (v t) j)) {i : IdS}
    (hr' : Cell.Ready c dom (fun t => piece (c.primitive (v t)) i)) :
    R.Preserved P c (fun t => piece (c.primitive (v t)) i) := by
  have ha := fun (t : ℋ ℝ) ht => hw.shade.allows_flow (hv.allows ht) (rough hr' (t := t) ht)
  refine ⟨ha _, ?_⟩
  simp_rw [primitive_write] at ha ⊢
  exact (hv.moves.evolving hw (fun _ => roughEntry hr)).write hw ha

theorem Preserved.give (h : R.Preserved P c v)
    (hw : R.Works P c) (hp : Has c p) :
    R.Trace p (c.outCut p).vertex (fun t => c.give (v t) (c.slot p)) where
  lit _ ht := (h.allows ht).give hw.shade hp
  mode n hn L hl := by
    refine ((h.moves.ray hw hn (hw.bridge hp hl).hi).mulVec
      (hl.outbound hw.floor hp)).congr ?_
    intro t ht
    evt [hp.give hn (hl.path hw.rate ht)] with h; symm; apply h

end

/-! ### Induction -/

theorem Preserved.diag (hf : R.Preserved P c f) (hw : R.Works P c)
    {g : ℋ Scalar} (hg : Gentle c g) :
    R.Preserved P c (fun t => g * f t) := by
  have ha := fun (t : ℋ ℝ) (ht : dom t) => (hf.allows ht).diag hg
  refine ⟨ha _, moves_of_seen hw ha ?_⟩
  intro q h hh hs
  exact (hf.moves _ hs.lives.token _ hh).cscale (hh.gentle hw.floor hs.lives hg)

theorem pure (hw : R.Works P c) {g : ℋ (ℝ → X 4 → ℂ)} (hg : R.Slow P c g) :
    R.Preserved P c (fun t => carrier.pure (g t)) :=
  ⟨fun _ => Shade.Allows.pure hw.shade _, hg.pure⟩

theorem Slow.fixed_const {z : ℋ E} (hz : K.Modt z) :
    R.Slow P c (fun _ _ => z) :=
  fun _ _ => .const hz

theorem Works.script (hw : R.Works P c)
    {f : ℋ (ℝ → LF)} (hf : R.Slow P c f)
    {load : ℋ (ℝ → Feed) → Prop} {via : Tool → Prop}
    (hl : ∀ u : ℋ (ℝ → Feed), load u → R.Load c u)
    (hv : ∀ t, via t → R.Via P c t)
    {v : ℋ (ℝ → Scalar)}
    (hs : Script c dom f load via @v)
    (hr : Cell.Ready c dom v) :
    R.Preserved P c v := by
  induction hs with
  | one => exact pure hw (Slow.fixed_const (z := 1) (by vdom []))
  | input L => exact pure hw (fun _ h => (hf _ h).map L)
  | feed hu _ => exact (hl _ hu).lift hw hr
  | add ru rv _ _ iu iv =>
      exact ⟨fun ht => ((iu ru).allows ht).add ((iv rv).allows ht),
        (iu ru).moves.add (iv rv).moves⟩
  | mul ru rv _ _ iu iv =>
      exact ⟨fun ht =>
        ((iu ru).allows ht).mul ((iv rv).allows ht) hw.shade (rough ru ht) (rough rv ht),
        moves_mul hw (iu ru) (iv rv) ru rv⟩
  | diag ru _ hg iu => exact (iu ru).diag hw hg
  | diff ru _ i iu =>
      exact ⟨fun ht => ((iu ru).allows ht).pd hw.shade hw.rate (rough ru ht) i,
        (iu ru).moves.pd hw ru i⟩
  | tool ru _ hp iu =>
      exact ⟨fun _ => Shade.Allows.pure hw.shade _, (iu ru).moves.tool ru (hv _ hp)⟩
  | flow ru _ _ iu =>
      exact (Preserved.pi (fun i => iu i (ru i))).flow hw ru hr
  | approx ru _ hc iu =>
      exact ⟨fun ht => Shade.Allows.approx hc ht (fun n => (iu n (ru n)).allows ht),
        Moves.approx hw hc (fun n => (iu n (ru n)).moves)⟩

end Rule

/-! ## Recovering caps

First we formulate a local change of chart, sufficient for the
isotropic cap tests and for compatibility of motions with elliptic
tools. We will use this for both Minkowski and duct charts.
-/

abbrev CoordMap := ℋ (X 4 → X 4)

/-- Isotropic chart with cap rate between a and z.
F goes chart to Eulerian; U goes Eulerian to chart. -/
structure Atlas (c : ℋ Cell) (d : ℝ) (F U : CoordMap) : Prop where
  lower : a ≤ d
  upper : d ≤ z
  left {x : ℋ (X 4)} : Here c x → Ev (F (U x) = x)
  right {x r : ℋ (X 4)} : Here c x → K.Fine a (r - U x) → Ev (U (F r) = r)
  back {x : ℋ (X 4)} : Here c x → ∀ y : ℝ, d ≤ y → K.Wander y (-y) U x
  drift {x r : ℋ (X 4)} : Here c x → K.Fine a (r - U x) →
    ∀ y : ℝ, d ≤ y → K.Wander y (-y) F r
  det {x : ℋ (X 4)} : Here c x → K.Lo 0 (jac F (U x)).det

/-- Sharpen cap parameter on a ball. -/
theorem sharpen {g : ℋ (X 4 → E)} {e : ℝ}
    (hg : ∀ w : ℋ (X 4), K.Fine y (w - x) → Pin e b g w)
    (hp : ∀ w v : ℋ (X 4), K.Fine y (w - x) → K.Fine y v →
      K.Plot .arc (fun t => g (w + t • v))) :
    Pin y b g x :=
  sym_of_plot hg (fun _ h => Pin.bd (hg _ h)) hp

namespace Atlas

theorem duct (hp : Has c p) :
    Atlas c z (c.tube p).emb (c.tube p).back where
  lower := a_z
  upper := le_rfl
  left hx := hx.emb hp
  right hx he := ((hx.place hp).nudge le_rfl he).back
  back hx _ hy := map_back (delivery hp) hy (hx.inside hp)
  drift hx he _ hy :=
    map_emb (delivery hp) hy (((hx.place hp).nudge le_rfl he).duct)
  det hx := ((Cell.clear hp).sound (hx.place hp).duct).det_emb.lo

variable {d : ℝ} {F U : CoordMap} (A : Atlas c d F U)
include A

theorem backFine (hx : Here c x) (hy : d ≤ y) (he : K.Fine y (x' - x)) :
    K.Fine y (U x' - U x) :=
  wander_fine (fun _ h => A.back (hx.nudge (A.lower.trans hy) h) _ hy) he

theorem fine (hx : Here c x) (hy : d ≤ y) (he : K.Fine y (r - U x)) :
    K.Fine y (F r - x) :=
  (wander_fine (fun _ h => A.drift hx (h.mono (A.lower.trans hy)) _ hy) he).hop
    (.via_eq (A.left hx))

theorem here (hx : Here c x) (hy : d ≤ y) (he : K.Fine y (r - U x)) :
    Here c (F r) :=
  hx.nudge (A.lower.trans hy) (A.fine hx hy he)

theorem wiggle (hx : Here c h.x) (hy : d ≤ y) (hh : Wiggle y h) :
    Wiggle y (h.map U) :=
  hh.map (fun _ he => A.back (hx.nudge (A.lower.trans hy) he) _ hy)

theorem forward (hx : Here c x) (hy : d ≤ y) (hh : Wiggle y h) (he : K.Fine y (h.x - U x)) :
    Wiggle y (h.map F) :=
  hh.map (fun _ hr => A.drift hx ((hr.hop he).mono (A.lower.trans hy)) _ hy)

theorem recover (hx : Here c h.x) (hy : a ≤ y) (hh : Wiggle y h) :
    Same ((h.map U).map F) h where
  x := A.left hx
  path ht := A.left (hx.nudge hy (hh.step ht))

theorem undo (hx : Here c x) (hy : a ≤ y) (hh : Wiggle y h) (he : K.Fine y (h.x - U x)) :
    Same ((h.map F).map U) h where
  x := A.right hx (he.mono hy)
  path ht := A.right hx (((hh.step ht).hop he).mono hy)

/-- Access to arcs on lines in the chart gives arcs on Eulerian wiggles. -/
theorem transfer {g : ℋ (X 4 → E)}
    (hg : ∀ x : ℋ (X 4), Here c x → Pin 0.051 b g x)
    (hx : Here c h.x) (hy : d ≤ y) (hh : Wiggle y h)
    (hp : ∀ x : ℋ (X 4), Here c x → K.Fine y (x - h.x) →
      ∀ v : ℋ (X 4), K.Fine y v → K.Plot .arc (fun t => g (F (U x + t • v)))) :
    K.Plot .arc (fun t => g (h.path t)) := by
  have ha := A.lower.trans hy
  refine ((A.wiggle hx hy hh).fixed (f := g ∘ F) (b := b) ?_).congr ?_
  · intro r hr
    apply sharpen (e := 0.051)
    · intro w hw
      have hF := A.drift hx ((hw.hop hr).mono ha) _ (A.upper.trans (by fair : z ≤ 0.051))
      exact Cell.IMap.pull (g := g) (f := F) hF (hg _ (A.here hx hy (hw.hop hr)))
    · intro w v hw hv
      have h := hw.hop hr
      refine (hp _ (A.here hx hy h) (A.fine hx hy h) v hv).congr ?_
      intro t _
      evt [A.right hx (h.mono ha)] with he
      rw [he]; rfl
  · intro t ht
    evt [(A.recover hx ha hh).path ht] with h
    exact congrArg g h

end Atlas

/-- Prior bound. -/
def Coarse (c : ℋ Cell) (g : ℋ (X 4 → E)) :=
  ∃ b, ∀ x : ℋ (X 4), Here c x → Pin 0.051 b g x

variable {g : ℋ (X 4 → E)} {q : ℋ Far.Charge}

theorem Rough.coarse {u : ℋ (Far.Charge → X 4 → E)}
    (h : Rough c u) (hq : Token q) : Coarse c (u q) :=
  let ⟨b, h⟩ := h
  ⟨b, fun _ => env_pin h (by norm_num) hq⟩

namespace Coarse

theorem localCap (hg : Coarse c g) (hy : a ≤ y) (d : View K (X 4))
    (hd : ∀ x : ℋ (X 4), d.has x → Here c x)
    (hp : ∀ x : ℋ (X 4), d.has x →
      ∀ h : ℋ (Leap (X 4)), Here c h.x → K.Fine y (h.x - x) → Wiggle y h →
        K.Plot .arc (fun t => g (h.path t))) :
    d.bare.Cap y g := by
  obtain ⟨b, hg⟩ := hg
  refine ⟨b, (View.band_zero_bare (by fair)).mpr fun x hx => ?_⟩
  exact sharpen
    (fun _ he => hg _ ((hd _ hx).nudge hy he))
    (fun w v he hv => hp _ hx (.line w v) ((hd _ hx).nudge hy he) he (.line _ hv))

theorem cap (hg : Coarse c g) (hy : a ≤ y)
    (hp : ∀ h : ℋ (Leap (X 4)), Here c h.x → Wiggle y h →
      K.Plot .arc (fun t => g (h.path t))) :
    (view c).Cap y g :=
  hg.localCap hy (view c) (fun _ => id) fun _ _ _ h _ => hp _ h

variable {F U : CoordMap} {e : ℝ}

/-- To sharpen the Eulerian cap it suffices to do the arc tests on
straight lines in the chart. Indeed then all Eulerian wiggles work. -/
theorem localChart (hg : Coarse c g) (A : Atlas c e F U) (hy : e ≤ y) (d : View K (X 4))
    (hd : ∀ x : ℋ (X 4), d.has x → Here c x)
    (hp : ∀ x : ℋ (X 4), d.has x →
      ∀ x' : ℋ (X 4), Here c x' → K.Fine y (x' - x) →
        ∀ v : ℋ (X 4), K.Fine y v → K.Plot .arc (fun t => g (F (U x' + t • v)))) :
    d.bare.Cap y g := by
  apply hg.localCap (A.lower.trans hy) d hd
  intro x hx h hh he hw
  obtain ⟨_, hg⟩ := hg
  exact A.transfer hg hh hy hw (fun _ hx' hf => hp x hx _ hx' (hf.hop he))

theorem chart (hg : Coarse c g) (A : Atlas c e F U) (hy : e ≤ y)
    (hp : ∀ x : ℋ (X 4), Here c x →
      ∀ v : ℋ (X 4), K.Fine y v → K.Plot .arc (fun t => g (F (U x + t • v)))) :
    (view c).Cap y g :=
  hg.localChart A hy (view c) (fun _ => id) fun _ _ _ hx _ => hp _ hx

end Coarse

/-! ## Slow inputs and the free motion rule -/

theorem Here.low (hx : Here c x) : lfView.has x := (view_sub _ _ hx).1

theorem low_pin (hy : a ≤ y) (hg : lfView.Band 0 y b g)
    (hx : lfView.has x) : Pin y b g x :=
  View.Band.bare_sym (d := lfView) hg (by fair) x hx

theorem low_constant (hy : a ≤ y) (hg : lfView.Band 0 y b g) :
    lfView.Plot .arc (fun _ => g) :=
  fun _ hx => Plot.const (low_pin hy hg hx).bd.modt

/-- Free rule: zero frequencies and all lanes;
to be used with the (also free) policy `anyMove`. -/
def free (y : ℝ) (A : Aperture) : Rule :=
  ⟨y, A, 0, fun _ _ => True⟩

def anyMove : Policy := fun _ => True

variable {R : Rule} {P : Policy}

namespace Rule

theorem slow (hy : a ≤ R.y) {f : ℋ (ℝ → X 4 → E)}
    (hf : ∀ t : ℋ ℝ, dom t → lfView.Band 0 R.y b (f t)) (hp : lfView.Plot .arc f) :
    R.Slow P c f :=
  fun _ h => h.euler.eval
    (fun t ht _ he => low_pin hy (hf t ht) (h.base.nudge hy he).low)
    (fun _ he => hp _ (h.base.nudge hy he).low)

theorem slow_constant (hy : a ≤ R.y) (hg : lfView.Band 0 R.y b g) :
    R.Slow P c (fun _ => g) :=
  slow hy (fun _ _ => hg) (low_constant hy hg)

def Quiet (R : Rule) := Ev (R.freq = 0)

theorem Quiet.port (h : Quiet R) (p : ℋ Port) : Ev (R.freq p = 0) := by
  evt [h]; rw [h]; rfl

theorem Quiet.omega (h : Quiet R) (c : ℋ Cell) (x : ℋ (X 4)) :
    Ev (R.omegaWord c x = 0) := by
  evt [h]
  funext w
  simp [omegaWord, Far.eval, h]

theorem Quiet.phase (h : Quiet R) (c : ℋ Cell) (q : ℋ Far.Charge) (x : ℋ (X 4)) :
    Ev (R.phase c q x = 0) := by
  evt [h.omega c x] with e
  funext t
  simp [Rule.phase, e]

theorem Moves.quiet [NormedSpace ℂ E] {u : ℋ (ℝ → Far.Charge → X 4 → E)}
    (h : R.Moves P c u) (hz : Quiet R) (hq : Token q) :
    R.Slow P c (fun t => u t q) :=
  fun _ hh => mode_zero.mp ((mode_phase (hz.phase _ _ _)).mp (h _ hq _ hh))

end Rule

namespace free

variable {A : Aperture}

theorem quiet : (free y A).Quiet := Ev.all rfl

theorem move (hh : Cruise c y h) : (free y A).Move anyMove c h :=
  ⟨hh, trivial⟩

theorem works (hc : Ev c.Ok) (hy : Floor c y) (ha : Stable A y) (hs : Saturated A c)
    (hp : ∀ h : ℋ (Leap (X 4)), Cruise c y h →
      ∀ p q r : ℋ Far.Charge, Spill c A h.x p q r →
      K.Plot .arc (fun t => Carrier.cis ((free y A).adjusted c h (residual c p q r) t))) :
    (free y A).Works anyMove c where
  ok := hc
  floor := hy
  stable := ha
  saturated := hs
  lane _ _ _ _ _ := trivial
  perturb _ _ _ _ := trivial
  bridge hp hl := Rule.bridge_all hp hl (fun _ _ => trivial)
  merger hh _ _ _ := hp _ hh.toCruise _ _ _

theorem of_closed (hc : Ev c.Ok) (hy : Floor c y) (ha : Stable A y) (hs : Closed c A) :
    (free y A).Works anyMove c :=
  works hc hy ha hs.saturated (fun _ _ _ _ _ h => (hs h).elim)

theorem plots {f : ℋ (ℝ → X 4 → E)}
    (h : (free y A).Slow anyMove c f) (hy : Floor c y) :
    (view c).Plot .arc f :=
  fun x hx => h (.still x) (move (.eulerian hy hx (.still _)))

theorem cap (h : (free y A).Slow anyMove c (fun _ => g)) (hy : Floor c y)
    (hg : Coarse c g) (he : 2 * a ≤ y) : (view c).Cap y g :=
  hg.cap hy.le (fun _ hx hh => h _ (move (.eulerian hy hx (by rwa [time_iso he]))))

theorem cap_pair (h : (free y A).Slow anyMove c (fun _ => g)) (hy : Floor c y)
    (hg : Coarse c g) : PlantCap c y g := by
  constructor
  · exact hg.cap (hy.le.trans (le_max_left _ _)) (fun _ hx hh =>
      h _ (move (.eulerian hy hx (hh.mono (time_le _ _ _)))))
  · apply hg.localCap hy.le ((view c).restrict OffBend) (fun _ h => h.1)
    rintro x ⟨_, ho⟩ k hx he hh
    refine h k (move (.eulerian hy hx ?_))
    rwa [← hy.time_near he, timeCap, ite_eq_left (.inr ho)]

theorem safe {v : ℋ Vertex} {u : ℋ HTrace} {d : ℝ}
    (h : (free y A).Output p v (fun _ => u)) (hu : Safe d b u) : Safe (y - a) b u :=
  hu.of_trTwists (sub_nonneg.mpr h.rate) fun _ hv =>
    h.twists hv (fun _ => trivial) (Ev.all fun _ => rfl)

end free

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Twist
