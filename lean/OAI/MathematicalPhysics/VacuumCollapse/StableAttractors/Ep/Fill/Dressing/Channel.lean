module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Bedrock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeWorkshop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLineDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTick
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvLip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Passage through the channel

Geometry for prefix determination in EXLow. In the master chart
we work at **any** point in the halo (power-close to the nominal ruling
at the associated mixed timestamp). Thus results apply uniformly
to the boxes from the different host trials, including the U construction.

A scalar level in the entrance range of either annular or exterior
cylinder can be pulled to a threshold in mixed time on each ruling.
This comparison is insensitive to power-small changes of the
threshold. And at points of the halo around time zero (and earlier)
the ruling precedes both entrances.

We also check that the solved zones do not see the terminal end of
the extended tape – even in a little post-horizon room.

The geometry uses nominal schedule, calibration and arc guarantees
from Ribbon.Tube and Fourth.XBand.
See `ChannelDefs` for some key definitions (including `Cut`).

* `Tide` (background class), `Pass`, `Almanac`: data in force, in particular
  comparing a cylinder-chart time on a ruling with a mixed stamp.
* Master chart = extended inner coordinates. The `gate`s extend the
  entrance markers `startX` of the two cylinders to this common chart;
  `Pass.mark_cyl`, `Pass.mark_chart` express how they agree at relevant levels.
* `Almanac`: read gates on the ruling, as function of mixed stamp; prove
  monotonicity in relevant range (`compare`) and attainment of levels (`when`).
* `Tick` (stamp), `Halo` (point near ruling), `Cut` (stamp for a gate level):
  the above comparisons upgrade to the halo, order taken modulo power-small errors
  (`Ahead`, `Gap`). See `exists_cut`, `before`, `after`, `earlier`, `later`.
* `Sweep`: halo point in one of the cylinders. It is safely started
  in stamp (`positive`), and has time left (`room`) if through post threshold.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price VDom
open Kit Ribbon Cyl Set Filter Topology

/-! ## Order modulo power-small errors -/

section
open scoped VPrice
variable {x y z : ℋ ℝ}

lemma Ahead.refl (x : ℋ ℝ) : Ahead x x := .inl (Ev.all le_rfl)

lemma Ahead.trans (h : Ahead x y) (k : Ahead y z) : Ahead x z := by
  by_cases hx : Ev (x ≤ z)
  · exact .inl hx
  have he : Ev (z ≤ x) := (Ev.not_iff.mpr hx).mono fun h => (not_le.mp h).le
  rcases h with h | h <;> rcases k with k | k
  · exact .inl (by evt [h, k]; exact h.trans k)
  · exact .inr (k.of_le (by evt [h, he]; vprice only [h, he]))
  · exact .inr (h.of_le (by evt [k, he]; vprice only [k, he]))
  · exact .inr (h.trans k)

lemma Ahead.gap (h : Ahead x y) (k : Gap y z) : Gap x z :=
  fun i => k (i.trans h)

lemma Gap.ahead (h : Gap x y) (k : Ahead y z) : Gap x z :=
  fun i => h (k.trans i)

lemma Gap.lt (h : Gap x y) : Ev (x < y) := by
  have i : ¬ Ev (y ≤ x) := fun i => h (.inl i)
  exact (Ev.not_iff.mpr i).mono fun h => not_le.mp h

lemma Gap.le (h : Gap x y) : Ev (x ≤ y) := h.lt.mono fun h => h.le

lemma Gap.weak (h : Gap x y) : Ahead x y := .inl h.le

lemma Gap.lo (h : Gap x y) : K.Lo 0 (y-x) :=
  by_contra fun hf => h (.inr (.of_not_lo hf))

lemma Gap.make (h : Ev (x ≤ y)) (k : K.Lo 0 (y-x)) : Gap x y := by
  rintro (i | i)
  · have hi : Fleck y x := .of_eq (by evt [i, h]; exact i.antisymm h)
    exact hi.not_lo k
  · exact i.not_lo k

lemma Gap.real {a b : ℝ} (h : a < b) : Gap a b :=
  make (Ev.all h.le) (K.const_mag (sub_ne_zero.mpr h.ne')).lo

lemma Gap.of_pos (h : Ev (0 < x)) (k : K.Lo 0 x) : Gap 0 x :=
  make (h.mono fun h => h.le) (by simpa only [sub_zero])

lemma Gap.trans (h : Gap x y) (k : Gap y z) : Gap x z :=
  h.ahead k.weak

lemma Gap.between (h : Gap x y) : ∃ z : ℋ ℝ, Gap x z ∧ Gap z y := by
  refine ⟨(x+y)/2, .make ?_ ?_, .make ?_ ?_⟩
  · evt [h.le] with hxy
    price only [hxy]
  · vdom [h.lo]
  · evt [h.le] with hxy
    price only [hxy]
  · vdom [h.lo]

lemma Gap.of_H [Epoch] (h : Ev (x ≤ y)) (k : H.Lo 0 (y-x)) : Gap x y :=
  .make h (by dominance only [k])

lemma Gap.loH [Epoch] (h : Gap x y) : H.Lo 0 (y-x) := by dominance only [h.lo]

lemma Gap.above {b d : ℝ} (h : Fleck x y) (hx : Ev (b ≤ x)) (lt : d < b) : Gap d y :=
  ((Gap.real lt).ahead (.inl hx)).ahead (.inr h)

lemma Gap.below {b d : ℝ} (h : Fleck x y) (hx : Ev (x ≤ b)) (lt : b < d) : Gap y d :=
  Ahead.gap (.inr h.symm) (Ahead.gap (.inl hx) (Gap.real lt))

end

/-! ## Background -/

variable [Epoch]

def Arcs [Cur] (l : Kit.Lens) (B : ℝ) : Prop :=
  XArc .inner (l.ruling .annulus) l.t l.finish B ∧
    XArc .outer (l.ruling .exterior) l.entry l.stop B

/-- Point on a ruling, parametrized by chart time. -/
def arcPath [Cur] (s : Side) (l : Kit.Lens) (t : ℝ) :=
  Ray.event t (l.line s t)

/-- Background guaranteed by `ChannelAPI`. -/
class Tide : Prop extends Bed where
  shop : Workshop
  calibration : Calibration
  arcs : ∃ B : ℝ, 1 ≤ B ∧ Ev (∀ l : Kit.Lens, l.Ok → Arcs l B)
  velocity (s : Side) : Ev (∀ l : Kit.Lens, l.Ok →
    ∀ t, HasDerivAt (arcPath s l) (ruleVel l s t) t)

section
variable [Cur]

/-- Background data on markers and domains. -/
structure Pass (A : ℝ) : Prop extends MarkerPointX A where
  one : 1 ≤ A
  delta : rimDelta ≤ 0.001
  temporal (s : Side) (x : X 4) : x ∈ tube 1 → Temporal (station.G s x)

/-- Data for one lens, including U and extended tape limits, arc data,
and comparisons with cylinder times (`OnSchedule`). -/
structure Almanac (l : Kit.Lens) (A B C : ℝ) : Prop extends Pass A where
  arc : Arcs l B
  oneB : 1 ≤ B
  sch : OnSchedule l C
  pos : 0 < C
  lo : (album l).s.lo ≤ 0
  hi : 0 < (album l).hi
  order : (album l).hi < (xAlbum l).hi

end

lemma passes [Bed] : ∃ A : ℝ, Ev (Pass A) := by
  obtain ⟨A, hA, h⟩ := Bed.mark.point
  have hd : Ev (rimDelta ≤ 0.001) := Bed.mark.delta_cv.eventually (ge_mem_nhds (by price only))
  refine ⟨A, ?_⟩
  evt [h, hd, Bed.good] with h hd g
  exact ⟨h, hA, hd, fun s x hx =>
    (g.bg.geometry.geo.good.good s x hx).eventually_temporal.self_of_nhds⟩

lemma book [Tide] {l : ℋ Kit.Lens} (hl : Ev l.Ok) :
    ∃ A B C : ℝ, Ev (Almanac l A B C) := by
  obtain ⟨A, hA⟩ := passes
  obtain ⟨B, hB, hb⟩ := Tide.arcs
  obtain ⟨C, hC, hc⟩ := Tide.calibration.schedule
  have lo : Ev ((album l).s.lo ≤ 0) := Tariff.early 0
  have g := Tide.shop.per hl
  obtain ⟨d, hd, h⟩ := g.longer
  refine ⟨A, B, C, ?_⟩
  evt [hA, hb, hc, hl, lo, g.terminal, h] with hA hb hc hl lo g' h
  exact ⟨hA, hb l hl, hB, hc l hl, hC, lo, g'.2, by price only [h, hd]⟩

/-! ## Chart links -/

section
omit [Epoch]

lemma through_side {s : Side} {x : X 4} (h : maps s x) :
    readCylinder s (toMaster s x) = x := by
  cases s
  · rfl
  exact cross_cross (s := .outer) h

end

section
variable [Cur]

namespace Pass

variable {A : ℝ} (h : Pass A) {x : X 4}
include h

lemma overlap_far (hx : x ∈ over) : 100 < startX .inner x :=
  far_inner h.toMarkerPointX h.delta hx

lemma inlet_far (hx : rad x ≤ 1.4) (he : startX .inner x ≤ 60) : rad x < 0.5 := by
  by_cases h1 : rad x ≤ 1
  · exact early_radius h.toMarkerPointX h.delta h1 (by price only [he])
  have ht : ‖X.tail x‖ ≤ Real.pi := (norm_le_len _).trans (hx.trans
    (by price only [Real.two_le_pi]))
  price only [h.apart .inner x he, (h.outside x ht (not_le.mp h1).le).1, h1]

lemma entry_inner (s : Side) (hx : rad x ≤ 1.4) (he : gate s x ≤ 40) : rad x ≤ 0.7 := by
  cases s with
  | inner =>
    have h40 : startX .inner x ≤ 60 := he.trans (by price only)
    price only [h.inlet_far hx h40]
  | outer =>
    change 200 * (rad x - 0.5) ≤ 40 at he
    price only [he]

lemma mark_cyl (s : Side) (hx : rad x ≤ 1.4) (he : gate s x ∈ Icc 0.15 60) :
    inCylinder s x ∧ startX s (readCylinder s x) = gate s x := by
  cases s with
  | inner =>
    have e := h.inlet_far hx he.2
    exact ⟨e.le.trans (by price only), rfl⟩
  | outer =>
    change 200 * (rad x - 0.5) ∈ Icc 0.15 60 at he
    have ho : x ∈ over := ⟨by price only [he.1], by price only [he.2]⟩
    exact ⟨ho.1, start_outer_cross h.toMarkerPointX ho⟩

lemma mark_chart {s : Side} (hx : x ∈ tube 1) (hm : maps s x) :
    startX s x = gate s (toMaster s x) ∨
      60 < startX s x ∧ 60 < gate s (toMaster s x) := by
  cases s with
  | inner => exact .inl rfl
  | outer =>
    change startX .outer x = 200 * (rad (cross .outer x) - 0.5) ∨
      60 < startX .outer x ∧ 60 < 200 * (rad (cross .outer x) - 0.5)
    rw [rad_cross hm]
    rcases le_total 0.5 (rad x) with ho | ho
    · left; rw [h.start_overlap x ⟨ho, hx⟩]; ring
    · right; price only [ho, (h.short x ho).2]

lemma gate_cont (s : Side) : Continuous (gate s) := by
  cases s with
  | inner => exact continuous_iff_continuousAt.mpr fun x => (h.start_reg _ x trivial).continuousAt
  | outer => exact continuous_const.mul (continuous_rad.sub continuous_const)

end Pass
end

section
variable {x y : ℋ (X 4)}

omit [Epoch] in
lemma fleck_rad (h : Fleck x y) : Fleck (rad x) (rad y) :=
  h.dom (by
    have g : Ev (|rad x - rad y| ≤ 2 * ‖x-y‖) := Ev.all (Fixed.rad_lip _ _)
    dominance only [g])

variable [Bed]

lemma fleck_post (s : Side) (h : Fleck x y) : Fleck (postX s x) (postX s y) := by
  obtain ⟨A, p⟩ := passes
  have g := p.mono fun p => p.post_dist s x y
  exact h.dom (by vdom [g])

lemma fleck_gate (s : Side) (h : Fleck x y) : Fleck (gate s x) (gate s y) := by
  cases s with
  | inner =>
    obtain ⟨A, p⟩ := passes
    have g := p.mono fun p => p.start_dist .inner x y
    change Fleck (startX .inner x) (startX .inner y)
    simp only [dist_eq_norm] at g
    have b : K.Bd 0 (A / rimDelta) := by dominance only [Bed.mark.delta]
    exact h.dom (by dominance only [g, b])
  | outer =>
    exact ((fleck_rad h).sub (.refl 0.5)).smul_left (r := 200) (by dominance only)

end

/-! ## Passage of gates -/

section
variable [Cur]

namespace Almanac
variable {l : Kit.Lens} {A B C : ℝ} (h : Almanac l A B C)
include h

lemma zero : 0 ∈ spanX l := ⟨h.lo, (h.hi.trans h.order).le⟩

lemma last : (xAlbum l).hi ∈ spanX l :=
  ⟨h.zero.1.trans h.zero.2, le_rfl⟩

lemma terminal : (album l).hi ∈ spanX l :=
  ⟨h.zero.1.trans h.hi.le, h.order.le⟩

lemma future (s : Side) (t : ℝ) (ht : t ∈ l.lineTimes s) :
    arcPath s l t ∈ tube 1 ∧
      DifferentiableAt ℝ (arcPath s l) t ∧ deriv (arcPath s l) t 0 = 1 ∧
      Future (station.G s (arcPath s l t)) dtCov (deriv (arcPath s l) t) := by
  cases s with
  | inner => exact ⟨h.arc.1.cyl _ ht, h.arc.1.future _ ht⟩
  | outer => exact ⟨h.arc.2.cyl _ ht, h.arc.2.future _ ht⟩

/-- Persistence of a level in cylinder coordinates: at the level
the ruling derivative of `startX` is strictly positive. -/
lemma persist (s : Side) {u v a : ℝ}
    (hu : u ∈ l.lineTimes s) (hv : v ∈ l.lineTimes s) (huv : u < v)
    (ha : a ∈ Icc 0.15 60) (h0 : a ≤ startX s (arcPath s l u)) :
    a < startX s (arcPath s l v) := by
  have sub : Icc u v ⊆ l.lineTimes s := by
    intro t ht
    cases s
    · exact ht.2.trans hv
    · exact ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
  have der t (ht : t ∈ Icc u v) :=
    ((h.start_reg s _ trivial).diff le_top).hasFDerivAt.comp_hasDerivAt t
      (h.future s t (sub ht)).2.1.hasDerivAt
  refine OneWay.deriv_up huv der ?_ h0
  intro t ht e
  obtain ⟨hh, _, h1, hf⟩ := h.future s t (sub ht)
  have c := h.speed s _ _ _ hh (by rw [dist_self]; positivity) (h.temporal s _ hh) h1 hf
  change startX s (arcPath s l t) = a at e
  exact (by price only [h.one] : 0 < A⁻¹).trans_le (c.start (e ▸ ha))

end Almanac

namespace Almanac
variable {l : Kit.Lens} {A B C : ℝ} (h : Almanac l A B C) {s : Side} {t u : ℝ}
include h

lemma continuous_level (s : Side) : ContinuousOn (levelAt s l) (spanX l) :=
  (h.toPass.gate_cont s).comp_continuousOn
    (show LipschitzOnWith ⟨C, h.pos.le⟩ (rail l).line (spanX l) from
      lipschitzOnWith_iff_dist_le_mul.mpr (fun _ ht _ hu => h.sch.lip _ _ ht hu)).continuousOn

/-- When the level matters, we are on a cylinder arc. -/
lemma measured (ht : t ∈ spanX l) (e : levelAt s l t ∈ Icc 0.15 60) :
    ∃ u ∈ l.lineTimes s, stamp l s u = t ∧ startX s (arcPath s l u) = levelAt s l t := by
  obtain ⟨hm, he⟩ := h.toPass.mark_cyl s ((h.sch.compact _ ht).trans (by price only)) e
  obtain ⟨u, hu, rfl⟩ := h.sch.cover _ ht s hm
  exact ⟨u, hu, rfl, (congrArg _ (h.sch.trace s u hu ht.1).2.2.symm).trans he⟩

lemma unique (ht : t ∈ spanX l) (hu : u ∈ spanX l)
    (et : levelAt s l t ∈ Icc 0.15 60) (e : levelAt s l u = levelAt s l t) : u = t := by
  obtain ⟨v, hv, rfl, gv⟩ := h.measured ht et
  obtain ⟨w, hw, rfl, gw⟩ := h.measured (s := s) hu (e ▸ et)
  rw [e] at gw
  rcases lt_trichotomy v w with lt | rfl | lt
  · exact ((h.persist s hv hw lt et gv.ge).not_ge gw.le).elim
  · rfl
  · exact ((h.persist s hw hv lt et gw.ge).not_ge gv.le).elim

lemma at_inner (ht : t ∈ spanX l) (e : t ≤ (album l).hi) :
    t + l.t ∈ l.lineTimes .inner ∧
      (rail l).line t = arcPath .inner l (t + l.t) := by
  obtain ⟨m, w⟩ := h.sch.early (t + l.t) (add_le_add_left e _)
  rw [add_sub_cancel_right] at w
  have k := (h.sch.trace .inner _ m (ht.1.trans w.symm.le)).2.2
  rw [w] at k
  exact ⟨m, k⟩

lemma early (ht : t ∈ spanX l) (e : t ≤ 0) (s : Side) :
    levelAt s l t ≤ 0.1 := by
  obtain ⟨m, w⟩ := h.at_inner ht (e.trans h.hi.le)
  have le : startX .inner ((rail l).line t) ≤ 0.1 := by
    rw [w]
    exact h.arc.1.inlet _ m (by price only [e])
  cases s
  · exact le
  · change 200 * (rad _ - 0.5) ≤ 0.1
    have g := h.toPass.inlet_far ((h.sch.compact _ ht).trans (by price only))
      (le.trans (by price only))
    price only [g]

lemma at_last :
    inCylinder .outer ((rail l).line (xAlbum l).hi) ∧
      B⁻¹ ≤ postX .outer (readCylinder .outer ((rail l).line (xAlbum l).hi)) := by
  have mt : l.stop ∈ l.lineTimes .outer := ⟨h.arc.2.ab, le_rfl⟩
  have w := (h.sch.trace .outer _ mt (h.last.1.trans h.sch.stop.symm.le)).2
  rw [h.sch.stop] at w
  exact ⟨w.1, w.2.symm ▸ h.arc.2.endcap⟩

lemma across : 1 < rad ((rail l).line (xAlbum l).hi) := by
  by_contra! he
  have hy : readCylinder .outer ((rail l).line (xAlbum l).hi) ∈ over :=
    cross_over ⟨h.at_last.1, he⟩
  price only [h.at_last.2, h.oneB, hy.1, (h.post_overlap _ hy).2]

lemma late (s : Side) : 60 < levelAt s l (xAlbum l).hi := by
  cases s
  · by_contra! he
    have g := h.toPass.inlet_far ((h.sch.compact _ h.last).trans (by price only)) he
    price only [h.across, g]
  · change 60 < 200 * (rad _ - 0.5)
    price only [h.across]

lemma when (s : Side) {a : ℝ} (ha : a ∈ Icc 0.15 60) :
    ∃ t ∈ spanX l, levelAt s l t = a :=
  intermediate_value_Icc h.last.1 (h.continuous_level s)
    ⟨((h.early ⟨le_rfl, h.last.1⟩ h.lo s).trans (by price only [ha.1])), ha.2.trans (h.late s).le⟩

/-- Comparison if just *one* timestamp is at a central level.
Any fall would force another hit of that level, by the endpoint values. -/
lemma compare (ht : t ∈ spanX l) (hu : u ∈ spanX l) (htu : t ≤ u)
    (central : levelAt s l t ∈ Icc 0.15 60 ∨ levelAt s l u ∈ Icc 0.15 60) :
    levelAt s l t ≤ levelAt s l u := by
  rcases htu.eq_or_lt with rfl | lt
  · exact le_rfl
  by_contra! fall
  rcases central with g | g
  · have sub := Icc_subset_Icc hu.1 h.last.2
    obtain ⟨_, m, e⟩ := intermediate_value_Icc hu.2 ((h.continuous_level s).mono sub)
      ⟨fall.le, g.2.trans (h.late s).le⟩
    exact lt.not_ge (m.1.trans (h.unique ht (sub m) g e).le)
  · have sub : Icc (album l).s.lo t ⊆ spanX l := Icc_subset_Icc le_rfl ht.2
    obtain ⟨_, m, e⟩ := intermediate_value_Icc ht.1 ((h.continuous_level s).mono sub)
      ⟨(h.early ⟨le_rfl, h.last.1⟩ h.lo s).trans (by price only [g.1]), fall.le⟩
    exact lt.not_ge ((h.unique hu (sub m) g e).ge.trans m.2)

end Almanac
end

section
omit [Epoch]
variable {x y : ℋ (X 4)} {a b : ℝ}

lemma cross_lip (s : Side) (ha : 0 < a) (hx : Ev (rad x ∈ Icc a b)) (h : Fleck x y) :
    ordinary.Dom (cross s x - cross s y) ‖x-y‖ := by
  obtain ⟨z, hz, g⟩ := Fixed.cv_retime hx
  have f := (h.symm.add (.refl _)).cv_of g
  have c : ContDiffAt ℝ 1 (cross s) z :=
    cross_cAt (k := 1) (ha.trans_le hz.1)
  simpa only [cross_tick, add_sub_add_right_eq_sub] using! dom_post_cv c g f

lemma fleck_cross (s : Side) (ha : 0 < a) (hx : Ev (rad x ∈ Icc a b)) (h : Fleck x y) :
    Fleck (cross s x) (cross s y) :=
  h.dom (by dominance only [cross_lip s ha hx h])

end

/-! ## Halo points -/

/-- Halo points are absolute, in the master chart. -/
structure Halo (l : ℋ Kit.Lens) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop extends Tick l t where
  near : Fleck x ((rail l).line t)

variable {l : ℋ Kit.Lens} {t u a : ℋ ℝ} {x : ℋ (X 4)}

lemma Tick.halo (ht : Tick l t) : Halo l t ((rail l).line t) := ⟨ht, .refl _⟩

variable [Tide]

lemma zero_tick (hl : Ev l.Ok) : Tick l 0 := by
  obtain ⟨_, _, _, h⟩ := book hl
  exact ⟨hl, h.mono fun h => h.zero⟩

lemma last_tick (hl : Ev l.Ok) : Tick l (xAlbum l).hi := by
  obtain ⟨_, _, _, h⟩ := book hl
  exact ⟨hl, h.mono fun h => h.last⟩

lemma terminal_tick (hl : Ev l.Ok) : Tick l (album l).hi := by
  obtain ⟨_, _, _, h⟩ := book hl
  exact ⟨hl, h.mono fun h => h.terminal⟩

lemma tick_of_inner (hl : Ev l.Ok)
    (ht : Ev (t ∈ Icc (album l).s.lo (album l).hi)) : Tick l t := by
  obtain ⟨_, _, _, h⟩ := book hl
  refine ⟨hl, ?_⟩
  evt [ht, h]
  exact ⟨ht.1, ht.2.trans h.order.le⟩

lemma Tick.close (ht : Tick l t) (hu : Tick l u) (hf : Fleck t u) :
    Fleck ((rail l).line t) ((rail l).line u) := by
  obtain ⟨_, _, C, h⟩ := book ht.ok
  have w : Ev (dist ((rail l).line t) ((rail l).line u) ≤ C * dist t u) := by
    evt [h, ht.span, hu.span] with h et eu
    exact h.sch.lip _ _ et eu
  exact hf.dom (by vdom [w])

lemma Tick.compact (ht : Tick l t) : Ev (rad ((rail l).line t) ≤ 1.3) := by
  obtain ⟨_, _, _, h⟩ := book ht.ok
  evt [h, ht.span] with h et
  exact h.sch.compact t et

lemma Halo.shift (hx : Halo l t x) (hu : Tick l u) (hf : Fleck t u) : Halo l u x :=
  ⟨hu, hx.near.trans (hx.toTick.close hu hf)⟩

lemma Halo.compact (hx : Halo l t x) : Ev (rad x ≤ 1.4) :=
  (Gap.below (fleck_rad hx.near.symm) hx.toTick.compact (by price only)).le

lemma Tick.finite (ht : Tick l t) (he : Ev (0 ≤ t)) : ordinary.Dom t 1 := by
  have h : Ev (t ≤ (xAlbum l).hi) := ht.span.mono fun ht => ht.2
  dominance only [he, h, (Tide.shop.per ht.ok).bounded]

lemma Tick.warm (ht : Tick l t) (he : Ev (0 ≤ t)) : ¬ Frost (xRail l) t :=
  Frost.not_of_finite (cv_const (a := rates.κ)).dom (ht.finite he)

lemma Tick.depth (ht : Tick l t) (he : Ev (0 ≤ t)) : K.Mag 0 ((xAlbum l).s.d t) := by
  obtain ⟨c, hc⟩ := (ht.finite he).exists_cv
  have g : Cv ((xAlbum l).s.d t) (Real.exp (rates.κ * c)) := (hc.const_mul rates.κ).rexp
  dominance only [g.dom, g.lower_dom (Real.exp_pos _).ne']

lemma Halo.early (hx : Halo l t x) (he : Ev (t ≤ 0)) (s : Side) :
    Ev (gate s x < 0.12) := by
  have n : Fleck (gate s x) (levelAt s l t) := fleck_gate s hx.near
  obtain ⟨_, _, _, h⟩ := book hx.ok
  have w : Ev (levelAt s l t ≤ 0.1) := by
    evt [h, hx.span, he] with h t' he
    exact h.early t' he s
  exact (Gap.below n.symm w (by price only)).lt

lemma exists_cut (s : Side) (hl : Ev l.Ok) (ha : Ev (a ∈ Icc 0.17 40)) :
    ∃ t : ℋ ℝ, Cut s l a t := by
  obtain ⟨_, _, _, h⟩ := book hl
  have he : Ev (∃ t ∈ spanX l, levelAt s l t = a) := by
    evt [h, ha]
    exact h.when s (Icc_subset_Icc (by price only) (by price only) ha)
  simp only [Ev.exists_iff, Ev.and_iff] at he
  obtain ⟨t, ht, het⟩ := he
  exact ⟨@t, ⟨hl, ht⟩, ha, (Fleck.of_eq het).symm⟩

lemma Tick.compare {s : Side} (ht : Tick l t) (hu : Tick l u) (htu : Ahead t u)
    (central : Ev (levelAt s l t ∈ Icc 0.15 60 ∨ levelAt s l u ∈ Icc 0.15 60)) :
    Ahead (levelAt s l t) (levelAt s l u) := by
  rcases htu with e | e
  · left
    obtain ⟨_, _, _, h⟩ := book ht.ok
    evt [h, ht.span, hu.span, e, central] with h st su e c
    exact h.compare st su e c
  · exact .inr (fleck_gate s (ht.close hu e))

lemma Halo.level (hx : Halo l t x) (s : Side) :
    Fleck (gate s x) (levelAt s l t) :=
  fleck_gate s hx.near

namespace Cut

variable {s : Side}

omit [Tide] in
lemma center (ht : Cut s l a t) : Ev (levelAt s l t ∈ Icc 0.15 60) := by
  refine Ev.and_iff.mpr ⟨?_, ?_⟩
  · exact (Gap.above ht.near (ht.range.mono fun h => h.1) (by price only)).le
  · exact (Gap.below ht.near (ht.range.mono fun h => h.2) (by price only)).le

lemma before (ht : Cut s l a t) (hx : Halo l u x) (hu : Ahead u t) :
    Ahead (gate s x) a :=
  Ahead.trans (.inr (hx.level s))
    ((hx.toTick.compare ht.toTick hu (ht.center.mono fun c => .inr c)).trans (.inr ht.near.symm))

lemma after (ht : Cut s l a t) (hx : Halo l u x) (hu : Ahead t u) :
    Ahead a (gate s x) :=
  Ahead.trans (.inr ht.near)
    ((ht.toTick.compare hx.toTick hu (ht.center.mono fun c => .inl c)).trans
      (.inr (hx.level s).symm))

lemma earlier (ht : Cut s l a t) (hx : Halo l u x) (g : Gap (gate s x) a) :
    Gap u t := fun i => g (ht.after hx i)

lemma later (ht : Cut s l a t) (hx : Halo l u x) (g : Gap a (gate s x)) :
    Gap t u := fun i => g (ht.before hx i)

lemma positive (ht : Cut s l a t) : Gap 0 t := by
  have k := (zero_tick ht.ok).halo
  have g := k.early (Ev.all le_rfl) s
  have ga : Gap (gate s ((rail l).line 0)) a :=
    (Ahead.gap (.inl (g.mono fun h => h.le)) (Gap.real (a := 0.12) (b := 0.17)
      (by price only))).ahead (.inl (ht.range.mono fun h => h.1))
  exact ht.earlier k ga

lemma room_of_late (ht : Cut s l a t) (k : Tick l u) (h : Ev (60 < levelAt s l u)) :
    Gap t u :=
  ht.later k.halo ((Ahead.gap (.inl (ht.range.mono fun h => h.2))
    (Gap.real (by price only : (40 : ℝ) < 60))).ahead (.inl (h.mono fun h => h.le)))

lemma room (ht : Cut s l a t) : Gap t (xAlbum l).hi := by
  obtain ⟨_, _, _, h⟩ := book ht.ok
  exact ht.room_of_late (last_tick ht.ok) (h.mono fun h => h.late s)

end Cut

lemma terminal_late (hl : Ev l.Ok) : Ev (60 < levelAt .inner l (album l).hi) := by
  obtain ⟨_, _, _, h⟩ := book hl
  have sp : Ev ((album l).hi ∈ Icc (rail l).c.s.lo (rail l).c.hi) :=
    h.mono fun h => ⟨h.terminal.1, le_rfl⟩
  have w := (terminal_tick hl).warm (h.mono fun h => h.hi.le)
  have g := (Tide.shop.per hl).halo.warm sp w (.refl _) (L := baseLoom) (Fleck.refl _)
  evt [h, g.endpt (.refl _)] with h k
  by_contra! he
  have y := h.toPass.inlet_far ((h.sch.compact _ h.terminal).trans (by price only)) he
  change startX .inner ((rail l).line (album l).hi) ≤ 60 at he
  rw [h.start_annulus] at he
  exact k.1 ⟨y.le.trans (by price only), (div_le_iff₀ h.delta_pos).mp (he.trans (by price only))⟩

lemma Cut.inner_room (ht : Cut .inner l a t) : Gap t (album l).hi :=
  ht.room_of_late (terminal_tick ht.ok) (terminal_late ht.ok)

/-- Halo points early enough to need the old host are strictly
within the uncut span. -/
lemma Halo.inner_room (hx : Halo l t x) (h : Ev (gate .inner x ≤ 32)) : Gap t (album l).hi := by
  obtain ⟨u, c⟩ := exists_cut .inner hx.ok (a := 35) (Ev.all (by norm_num))
  have g : Gap (gate .inner x) 35 := Ahead.gap (.inl h) (Gap.real (by price only))
  exact (c.earlier hx g).trans c.inner_room

lemma Halo.warm_fit {L : ℋ Loom} (hx : Halo l t x) (h : Ev (gate .inner x ≤ 32))
    (hw : ¬ Frost (xRail l) t) (p : Nimble L (x 0)) :
    FitsCase (rail l) t x (L.back x) := by
  have le := (hx.inner_room h).le
  refine (Tide.shop.per hx.ok).halo.warm ?_ hw hx.near p
  evt [hx.span, le] with sp le
  exact ⟨sp.1, le⟩

/-! ## Relevant portions of the halo -/

section
variable [Cur]
omit [Tide]

lemma quay_tube (s : Side) : quay s ⊆ tube 1 := by
  cases s
  · exact fun _ h => h.1
  · exact Subset.rfl

lemma zone_quay (s : Side) {c : ℝ} (hc : 0.2 ≤ c) (b : ℝ) : zoneX s c b ⊆ quay s := by
  cases s
  · exact fun _ h => ⟨h.1, hc.trans h.2.1⟩
  · exact fun _ h => h.1

lemma Pass.past_inlet {A : ℝ} (h : Pass A) {s : Side} {y : X 4}
    (hy : y ∈ quay s) (hm : maps s y) (hc : rad (toMaster s y) ≤ 1.4) :
    0.2 ≤ gate .inner (toMaster s y) := by
  cases s
  · exact hy.2
  · by_contra! he
    have g := h.inlet_far hc (he.le.trans (by price only))
    have e : rad (toMaster .outer y) = 1.5 - rad y := rad_cross hm
    price only [e, g, show rad y ≤ 1 from hy]

end

/-- A chart point to be processed as active by assembly.
Time `t` here is the mixed stamp. -/
structure Sweep (s : Side) (l : ℋ Kit.Lens) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  here : Ev (x ∈ quay s)
  maps : Ev (maps s x)
  halo : Halo l t (toMaster s x)

namespace Sweep

variable {s : Side}

omit [Tide] in
lemma cyl (hx : Sweep s l t x) : Ev (x ∈ tube 1) :=
  hx.here.mono fun hy => quay_tube s hy

lemma reach (hx : Sweep .outer l t x) : Ev (rad x ∈ Icc 0.1 1) := by
  evt [hx.cyl, hx.maps, hx.halo.compact] with hy hm hc
  have e : rad (toMaster .outer x) = 1.5 - rad x := rad_cross hm
  exact ⟨by price only [e, hc], hy⟩

lemma past_inlet (hx : Sweep s l t x) : Ev (0.2 ≤ gate .inner (toMaster s x)) := by
  obtain ⟨_, h⟩ := passes
  evt [h, hx.here, hx.maps, hx.halo.compact] with h hy hm hc
  exact h.past_inlet hy hm hc

lemma positive (hx : Sweep s l t x) : Gap 0 t := by
  obtain ⟨u, c⟩ := exists_cut .inner hx.halo.ok (a := 0.18) (Ev.all (by norm_num))
  have g : Gap 0.18 (gate .inner (toMaster s x)) :=
    (Gap.real (by price only : (0.18 : ℝ) < 0.2)).ahead (.inl hx.past_inlet)
  exact c.positive.trans (c.later hx.halo g)

/-- Chamber points through the post threshold do not see
the terminal part of the tape. -/
lemma room (hx : Sweep s l t x) {b : ℋ ℝ} (hb : Cv b 0)
    (he : Ev (postX s x ≤ b)) : Gap t (xAlbum l).hi := by
  intro hu
  have hf : Fleck t (xAlbum l).hi := by
    rcases hu with hu | hu
    · exact .of_eq (by evt [hu, hx.halo.span] with hu sp; exact sp.2.antisymm hu)
    · exact hu.symm
  let y : ℋ (X 4) := (rail l).line (xAlbum l).hi
  have n : Fleck y (toMaster s x) := (hx.halo.shift (last_tick hx.halo.ok) hf).near.symm
  obtain ⟨_, B, _, h⟩ := book hx.halo.ok
  have bp : 0 < B⁻¹ := by
    have : 1 ≤ B := Ev.const_iff.mp (h.mono fun h => h.oneB)
    positivity
  have ey : Ev (rad y ∈ Icc 1 1.3) :=
    h.mono fun h => ⟨h.across.le, h.sch.compact _ h.last⟩
  have np : Fleck (postX .outer (readCylinder .outer y))
      (postX .outer (readCylinder .outer (toMaster s x))) :=
    fleck_post .outer (fleck_cross .inner zero_lt_one ey n)
  have late : Ev (B⁻¹/2 < postX .outer (readCylinder .outer (toMaster s x))) := by
    evt [h, np.ev (half_pos bp)] with h f
    price only [show _ ≤ postX .outer (readCylinder .outer y) from h.at_last.2, f]
  have far : Ev (0.5 ≤ rad (toMaster s x)) := by
    exact (Gap.above (fleck_rad n) (ey.mono fun h => h.1) (by price only)).le
  apply Ev.const_iff.mp
  evt [h, hx.cyl, hx.maps, he, hb.eventually (ge_mem_nhds (half_pos bp)), late, far]
    with h hc hm he hb' late far
  cases s
  · have m : readCylinder .outer (toMaster .inner x) ∈ over := cross_over ⟨far, hc⟩
    price only [m.1, (h.post_overlap _ m).2, late, bp]
  · rw [through_side hm] at late
    exact late.not_ge (he.trans hb')

/-- Away from the cylinder boundary we may use calibration
and/or arc data at a chart time with this stamp. -/
lemma trace (hx : Sweep s l t x) (hr : Ev (rad x ≤ 0.9999)) :
    Ev (∃ u ∈ l.lineTimes s, stamp l s u = t) := by
  obtain ⟨_, _, _, h⟩ := book hx.halo.ok
  evt [h, hr, hx.halo.span, hx.maps, (fleck_rad hx.halo.near).ev
    (by price only : (0 : ℝ) < 0.0001)] with h hr sp hm n
  apply h.sch.cover t sp s
  cases s
  · have w : rad (toMaster .inner x) ≤ 0.9999 := hr
    change rad _ ≤ 1
    price only [w, n]
  · have e : rad (toMaster .outer x) = 1.5 - rad x := rad_cross hm
    change 0.5 ≤ rad _
    price only [e, n, hr]

end Sweep

lemma zone_short (s : Side) {a : ℝ} {b : ℋ ℝ} (ha : 0.15 ≤ a) (hb : Cv b 0) :
    Ev (∀ x ∈ zoneX s a b, rad x ≤ 0.9999) := by
  obtain ⟨_, h⟩ := passes
  evt [h, hb.eventually (ge_mem_nhds (by price only : (0 : ℝ) < 0.01))] with h b'
  intro x hx
  have bound : ‖x.tail‖ ≤ Real.pi :=
    (norm_le_len _).trans ((tube_mem.mp hx.1).trans (by price only [Real.two_le_pi]))
  exact h.fits s x bound (ha.trans hx.2.1) (hx.2.2.trans b')

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
