module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing.Launch

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochSubpower
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Test.ThirdWedgeUncutAuxLocalAPI
import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Paths through the post layer

In the deliberately wider zone we can transport the constraint through
the post layer by high-order extrapolation. This file constructs short paths
suitable for **one-dimensional** extrapolation: if on a tape use a line of
constant fast phase; otherwise take a straight line, checking that it
misses tape cores.

The post layer `Layer` here is modulo Fleck. The path from a point
in it (`Layer.route`) stays there, is transverse to the post surface
and gives the cheap tangential estimate for the constraint.
Everything reduces to one component (the loose cord):
see `OnDeck.slow_C`. The two technical keys:

* on a tape line, `Layer.helm` for transversality by calibration
  against the ruling;
* for the off-tape choice, `AtCore.close`: around a core the tape
  reaches further than our step.

Hence the rescaled paths `across_post` needed in Part IV.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Dominance Price VDom
open ER Ribbon Cyl Set Filter Topology

/-! ## Post layer -/

variable [Epoch] {s : Side} {x y z : ℋ (X 4)} {l : ℋ Kit.Lens}

structure Layer (s : Side) (y : ℋ (X 4)) : Prop where
  cyl : Ev (y ∈ tube 1)
  thin : Fleck (postX s y) 0

namespace Layer
variable (h : Layer s y)
include h

lemma pinch {δ : ℝ} (hd : 0 < δ) : Ev (|postX s y| ≤ δ) := by
  dominance only [hd, Fleck.zero_iff.mp h.thin]

variable [Underway]

lemma far : Ev (2 ≤ startX s y) := by
  obtain ⟨_, g⟩ := passes
  evt [g, h.pinch (δ := 0.1) (by norm_num)] with g e
  by_contra! a
  price only [e, g.apart s y (by price only [a])]

lemma zone : OnDeck y s := by
  have k : Ev (postX s y ≤ 10 * deck.pad) := by
    dominance only [Fleck.zero_iff.mp h.thin, aperture.2.1, aperture.2.2]
  unfold OnDeck
  evt [k, h.far, h.cyl] with k a c
  exact ⟨c, le_trans (by norm_num) a, k⟩

lemma short : Ev (rad y ≤ 0.9999) := by
  have f := h.zone
  unfold OnDeck at f
  evt [f, zone_short s (a := 0.5) (by norm_num) small_pad] with f k
  exact k y f

lemma move (e : Fleck z y) : Layer s z := by
  refine ⟨?_, (fleck_post s e).trans h.thin⟩
  evt [h.short, (fleck_rad e).ev (c := 0.0001) (by norm_num)] with k d
  show rad z ≤ 1
  price only [k, d]

end Layer

/-! ## Normal directions -/

def normal [Cur] (s : Side) := fderiv ℝ (postX s)

variable {v w : ℋ (X 4)}

section
variable [Bed] [Ladder]

lemma normal_low (s : Side) : (View.all H _).Low 1 0 (normal s) :=
  ((Bed.mark.post s).low.mono (by price only) le_rfl).fderiv

lemma normal_move (s : Side) (e : Fleck y z) (d : Fleck v w) (hb : K.Bd 0 v) :
    Fleck (normal s y v) (normal s z w) := by
  have g := normal_low s
  have f : Fleck (normal s y) (normal s z) := by
    apply e.dom
    apply H_dom.mp
    exact (Gauge.dom_segment (s := 1) fun p _ =>
      ⟨(g.uc p trivial).diff (by decide), fun i =>
        Scale.Bd.zero_iff.mp ((g.jet [i] le_rfl).all_val p)⟩).congr_right (Ev.all (one_mul _))
  apply Fleck.trans (y := normal s z v)
  · apply f.dom
    simp only [← sub_apply]
    exact (Gauge.Dom.self_norm.eval (Scale.Bd.zero_iff.mp hb)).congr_right (Ev.all (mul_one _))
  · apply d.dom
    simp only [← map_sub]
    have u := H_dom.mp (Scale.Bd.zero_iff.mp (g.bd.all_val z))
    exact (u.eval .self_norm).congr_right (Ev.all (one_mul _))

omit [Epoch] [Bed] [Ladder] in
lemma find_dir {L : X 4 →L[ℝ] ℝ} {c : ℝ} (h : c < ‖L‖) :
    ∃ v, ‖v‖ ≤ 1 ∧ c ≤ L v := by
  rw [← L.sSup_unit_ball_eq_norm] at h
  obtain ⟨_, ⟨v, b, rfl⟩, e⟩ := exists_lt_of_lt_csSup
    ((Metric.nonempty_ball.mpr zero_lt_one).image _) h
  rw [Metric.mem_ball, dist_zero_right] at b
  rcases lt_abs.mp e with e|e
  · exact ⟨v, b.le, e.le⟩
  · exact ⟨-v, by rw [norm_neg]; exact b.le, by rw [map_neg]; exact e.le⟩

omit [Ladder] in
lemma Layer.direct (h : Layer s y) :
    ∃ v : ℋ (X 4), K.Bd 0 v ∧ Gap 0 (normal s y v) := by
  obtain ⟨A, a, g⟩ := Bed.mark.point
  have p : 0 < A⁻¹ := by positivity
  have d : Ev (∃ v, ‖v‖ ≤ 1 ∧ A⁻¹/2 ≤ normal s y v) := by
    evt [g, h.cyl, h.pinch p] with g r e
    exact find_dir ((half_lt_self p).trans_le (g.slope s y r e))
  obtain ⟨v, d⟩ := Ev.exists_iff.mp d
  obtain ⟨b, e⟩ := Ev.and_iff.mp d
  exact ⟨@v, by dominance only [b], (Gap.real (half_pos p)).ahead (.inl e)⟩

end

/-! ## Arc transversality -/

lemma Layer.arc [Underway] {u : ℋ ℝ} (hl : Ev l.Ok)
    (h : Layer s (arcPath s l u)) (t : Ev (u ∈ l.lineTimes s)) :
    Gap 0 (normal s (arcPath s l u) (ruleVel l s u)) := by
  obtain ⟨B, b, a⟩ := Tide.arcs
  have p : 0 < B⁻¹ := by positivity
  refine (Gap.real p).ahead (.inl ?_)
  evt [a, hl, t, Tide.velocity s, h.pinch p] with a hl t e m
  rw [← (e l hl u).deriv]
  cases s
  · exact (a l hl).1.slope u t m
  · exact (a l hl).2.slope u t m

def courseMap [Cur] (s : Side) (l : Kit.Lens) :=
  readCylinder s ∘ land pilot l

def helm [Cur] (s : Side) (l : Kit.Lens) := pd 3 (courseMap s l)

lemma Layer.helm [Underway] [Ladder]
    (h : Layer s (courseMap s l x)) (v : Stop s l x (courseMap s l x)) :
    Gap 0 (normal s (courseMap s l x) (helm s l x)) := by
  obtain ⟨u, t⟩ := Ev.exists_iff.mp (v.trace h.short)
  have b : (wall.reed pilot).Builds l (xRail l) (deskSeed l) :=
    ⟨v.ok, .inr ⟨rfl, v.rig.outer⟩, v.rig.loaded⟩
  have f := (Tide.calibration.built b).trace v.onBox v.toSite.warm s u t
  let w : ℋ (X 4) := Dressing.helm s l x
  obtain ⟨bd, p, lo⟩ : ordinary.Dom w 1 ∧ Ev (0 < w 0) ∧
      ordinary.Dom (1 : ℋ ℝ) (w 0) := f.speed
  have n : Fleck (courseMap s l x) (arcPath s l u) := f.near.1
  have d : Fleck w (w 0 • ruleVel l s u) := f.near.2
  have g := Layer.arc v.ok (h.move n.symm) (t.mono fun t => t.1)
  refine Gap.ahead ?_ (.inr (normal_move s n d (by dominance only [bd])).symm)
  simp only [map_smul, smul_eq_mul]
  exact Gap.of_pos ((p.and g.lt).mono fun e => mul_pos e.1 e.2) (by dominance only [lo, g.lo])

/-! ## Reach of tape boxes from their cores -/

variable {x' : ℋ (X 4)}

/-- Spatial step exponent: larger step than post strip, smaller
than tape widths and inverse slow caps. -/
@[price_unfold] def rate := -0.8 * υX

lemma fleck_rate [Ladder] (e : H.Bd rate (x'-x)) : Fleck x' x :=
  .of_not_lo (by dominance only [e])

section
variable [Underway]

lemma Stop.box_near (v : Stop s l x y) (h : OnDeck y s) (f : Fleck x' x)
    (c : Ev ((xAlbum l).s.Cross x')) :
    Ev (x' ∈ (xAlbum l).box) := by
  obtain ⟨_, _, _, a⟩ := book v.ok
  have lo := v.positive.ahead (.inr (f.coord 3).symm)
  have hi := Ahead.gap (.inr (f.coord 3)) (h.room v.toSweep)
  evt [a, lo.le, hi.width l, c] with a p q c
  exact ⟨c, a.lo.trans p, q⟩

lemma Stop.maps_near (v : Stop s l x y) (f : Fleck z y) :
    Ev (maps s z) := by
  cases s
  · exact .all trivial
  · evt [v.reach, (fleck_rad f).ev (c := 0.1) (by norm_num)] with r d
    constructor <;> price only [r.1, r.2, d]

lemma Stop.width_mag (v : Stop s l x y) :
    H.Mag (-0.1 * σ0) (xAlbum l).s.width :=
  v.fair.width_mag

variable [Ladder]

lemma AtCore.box_near (v : AtCore Δ pilot s l x y)
    (hy : OnDeck y s) (e : H.Bd rate (x'-x)) :
    Ev (x' ∈ (xAlbum l).box) := by
  apply v.stop.box_near hy (fleck_rate e)
  have r : H.Mag (-dr) (xAlbum l).s.r := v.fair.r_mag
  have p : Ev (0 < (xAlbum l).s.r) := v.fair.r_pos
  have a : Ev (‖x'-x‖ ≤ (xAlbum l).s.r) := by dominance only [r, p, e]
  have b : Ev (‖x'-x‖ ≤ (xAlbum l).s.width / 2) := by
    dominance only [e, v.stop.width_mag, width_pos v.ok]
  evt [a, b, v.narrow] with a b n
  have u : |x' 0 - x 0| ≤ ‖x'-x‖ := norm_le_pi_norm (x'-x) _
  have t : ‖xx x' - xx x‖ ≤ ‖x'-x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (x'-x) (tx i)
  constructor
  · price +defeq only [u, a, n.1]
  · price +defeq only [t, b, n.2, norm_sub_norm_le (xx x') (xx x)]

lemma Stop.focus_near (v : Stop s l x y) (e : H.Bd rate (z-y)) :
    H.Bd rate (focusAt s l z - pin pilot l x) := by
  have b : H.Bd rate (toMaster s z - toMaster s y) := by
    cases s
    · exact e
    · have k := cross_lip .outer (by norm_num) v.reach (fleck_rate e).symm
      simp only [toMaster]
      vdom [e, k]
  apply b.congr
  evt [v.focus] with p
  rw [← p]
  exact (sub_sub_sub_cancel_right ..).symm

lemma Stop.return_near (v : Stop s l x y) (e : H.Bd rate (z-y)) :
    Ev (pin pilot l (recede s l z) = focusAt s l z) ∧
    H.Bd rate (recede s l z - x) := by
  have f := v.focus_near e
  have b : Ev (dist (focusAt s l z) (pin pilot l x) ≤ (xAlbum l).s.width ^ 2) := by
    simp only [dist_eq_norm]
    dominance only [f, v.width_mag]
  obtain ⟨_, k, d⟩ := v.patch.right _ b
  change K.g.Dom (recede s l z - x) ‖focusAt s l z - pin pilot l x‖ at d
  exact ⟨k.mono fun k => k.self_of_nhds, by dominance only [d, f]⟩

lemma AtCore.close (v : AtCore Δ pilot s l x y)
    (hy : OnDeck y s) (e : H.Bd rate (z-y)) (h : OnDeck z s) :
    Stop s l (recede s l z) z := by
  obtain ⟨p, d⟩ := v.stop.return_near e
  exact pilot_ok.visit h.quay (v.stop.maps_near (fleck_rate e)) v.ok (v.box_near hy d)
    (p.mono fun p => sub_eq_iff_eq_add.mp p.symm)

end

/-! ## Following a tape line -/

lemma Stop.land_near [Underway] (v : Stop s l x y) (e : Fleck x' x)
    (b : Ev (x' ∈ (xAlbum l).box)) :
    Fleck (land pilot l x') (land pilot l x) := by
  have g := (pilot_ok.halo v.ok b).shift v.tick (e.coord 3)
  exact g.near.trans (pilot_ok.halo v.ok v.box).near.symm

lemma Stop.follow [Underway] (v : Stop s l x y) (h : Layer s y) (e : Fleck x' x)
    (c : Ev ((xAlbum l).s.Cross x')) :
    Layer s (courseMap s l x') ∧ Stop s l x' (courseMap s l x') := by
  have b := v.box_near h.zone e c
  have d := v.land_near e b
  have f : Fleck (courseMap s l x') y := by
    refine Fleck.trans ?_ (.of_eq v.read)
    cases s
    · exact d
    · exact (fleck_cross .inner (by norm_num) v.radius d.symm).symm
  have k := h.move f
  refine ⟨k, pilot_ok.visit k.zone.quay (v.maps_near f) v.ok b ?_⟩
  cases s
  · exact .all rfl
  · evt [v.radius, (fleck_rad d).ev (c := 0.1) (by norm_num)] with r g
    apply cross_cross (s := .inner)
    constructor <;> price only [r.1, r.2, g]

lemma Stop.recede_course [Underway] (v : Stop s l x y) :
    Ev (recede s l ∘ courseMap s l =ᶠ[𝓝 x] id) := by
  evt [v.patch.left, Latch.slot_visit v] with k b
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually k, b] with z hz m
  have e : focusAt s l (courseMap s l z) = pin pilot l z :=
    sub_eq_iff_eq_add.mpr (Latch.slot_map m).2.1
  exact (congrArg (unpin pilot l) e).trans hz

lemma Stop.course_slide [Underway] (v : Stop s l x y) :
    Slide pilot.slope (courseMap s l) x :=
  v.land_slide.kthenD (v.read_slide.widen v.slope_pos.le)

/-! ## Price of a straight step -/

abbrev Interval := Icc (-2 : ℝ) 0

section
variable [Cur]

def step (x v : X 4) (t : ℝ) := x + t • (H.val ^ rate • v)

abbrev along (x : X 4) := step x (axis (X 4) 3)

lemma step_deriv (x v : X 4) (t : ℝ) : HasDerivAt (step x v) (H.val ^ rate • v) t :=
  hasDerivAt_affine ..

lemma along_coord (x : X 4) (t : ℝ) {i : Fin 4} (h : i ≠ 3) : along x t i = x i := by
  simp [along, step, h]

lemma along_cross {x : X 4} {q : Span} (c : q.Cross x) (t : ℝ) : q.Cross (along x t) := by
  unfold Span.Cross
  have e : xx (along x t) = xx x :=
    funext fun i => along_coord x t (by fin_cases i <;> decide)
  rw [e, along_coord x t (by decide)]
  exact c

def fee : Unit → ℝ := fun _ => H.val ^ (-υX / 2)

end

variable {t : ℋ ℝ}

lemma step_near (b : K.Bd 0 v) (h : Ev (t ∈ Interval)) :
    H.Bd rate (step x v t - x) := by
  have r : Ev (|t| ≤ 2) := h.mono fun h => by price only [h.1, h.2]
  simp only [step, add_sub_cancel_left]
  dominance only [b, r]

abbrev Stroll (p : ℋ (ℝ → X 4)) (t : ℋ ℝ) : Prop :=
  H.g.Fits ⊤ p t fee (fun _ => H.val ^ pilot.slope)

section
variable [Underway] [Ladder]

lemma step_fits (c : ℋ (X 4)) (b : ∀ j : Fin 4, H.Bd pilot.slope (c j * v j)) :
    H.g.Fits ⊤ (step x v) t fee c := by
  refine (Gauge.Fits.const x).add (Gauge.Fits.of_linear
    (ContinuousLinearMap.toSpanSingleton ℝ (H.val ^ rate • v)) ?_)
  intro i j
  change H.g.Dom (c j * (1 * (H.val ^ rate * v j))) (H.val ^ _)
  dominance only [b j, pilot_slope]

lemma step_stroll (b : K.Bd 0 v) : Stroll (step x v) t :=
  step_fits _ fun j => by dominance only [b, Ev.all (norm_le_pi_norm v j)]

lemma along_gaze : H.g.Fits ⊤ (gaze l ∘ along x) t fee
    (Test.ang ((desk pilot l).s.core (desk pilot l).R)) := by
  simp (disch := decide) only [Function.comp_def, gaze, along_coord]
  refine Gauge.Fits.prodMk (step_fits _ fun j => ?_) (.const _)
  by_cases h : j = 3
  · subst j
    change H.Bd pilot.slope (H.val ^ pilot.slope * 1)
    dominance only
  · simp only [axis_apply, ite_eq_right h, mul_zero]
    dominance only

end

/-! ## Only the local constraint cord needs the tape line -/

section
variable [Underway] [Ladder]

lemma OnDeck.germinal (h : OnDeck y s) : H.Sym pilot.slope 5 (germinal s) y :=
  (pilot_ok.raw_seat s h.cyl).strain.kmono (by rw [pilot_slope]; price only)

lemma parent_null (s : Side) :
    (View.of H (deck.field s)).Null ((stationX s).C (emit pilot s) - parentField s) := by
  apply ((deck_reg s).mono (show (0:ℝ) ≤ 5 by norm_num)).null
  · refine (View.Band.of_sym (b := due 5) ?_).cap
    intro y h
    simp only [View.of, one_mul]
    change OnDeck y s at h
    apply Gauge.Sym.sub (pilot_ok.emit_seat s h.cyl).strain
    apply Gauge.Sym.add (relax h.germinal (by rw [pilot_slope]; price only) (by price only))
    exact relax (((styled_cord Range.seed s).spill Range.seed).blot h.quay)
      (by norm_num) (by price only)
  · intro b y h
    simp only [View.of, one_mul, Pi.sub_apply]
    dominance only [OnDeck.parent h]

lemma OnDeck.slow_C (h : OnDeck y s) (c : Climate) :
    H.Sym pilot.slope 5 (s.region.frozen.C (gX s) - loose s) y := by
  have f := (parent_null s).sym y h pilot.slope 5
  simp only [View.of, one_mul] at f
  apply (Gauge.Sym.add f h.germinal).congr
  evt [zone_mirror c s h (by norm_num) small_pad] with g
  filter_upwards [g] with z m
  rw [Pi.sub_apply, Pi.sub_apply, emission, m.C, parentField, Pi.add_apply]
  abel

lemma OnDeck.remote_loose_slow (h : OnDeck y s) (m : ¬ Active Δ pilot s y) :
    H.Sym pilot.slope 5 (loose s) y := by
  let d : View H (X 4) := ⟨fun z => OnDeck z s ∧ ¬ Active Δ pilot s z, fun _ => 1⟩
  have n : d.Null (loose s) := (View.null_iff_band 0 2).mpr fun b => by
    apply View.Band.of_sym
    rintro z ⟨g, n⟩
    simp only [d, one_mul]
    exact g.remote_loose n b
  simpa only [d, one_mul] using! n.sym y ⟨h, m⟩ pilot.slope 5

end

abbrev ReelPath := ℝ → X 4

def Paid (f : ℋ VecF) (p : ℋ ReelPath) (t : ℋ ℝ) : Prop :=
  H.g.Sym ⊤ (f ∘ p) t fee (H.val ^ (5:ℝ))

def ride [Cur] (s : Side) (l : Kit.Lens) (x : X 4) : ReelPath :=
  courseMap s l ∘ along x

abbrev Riding (s : Side) (l : ℋ Kit.Lens) (x : ℋ (X 4)) (t : ℋ ℝ) :=
  Stop s l (along x t) (ride s l x t)

namespace Riding
variable [Underway] [Ladder] (r : Riding s l x t)
include r

lemma stroll : Stroll (ride s l x) t :=
  (Stop.course_slide r).kfits.comp (step_stroll (by dominance only))

lemma play : H.g.Sym ⊤ (cord pilot l ∘ (gaze l ∘ along x)) t fee
    (H.val ^ (0 - (0.72:ℝ))) :=
  Gauge.Sym.comp (symKH ((r.cord_dual (.inl rfl)).sym r.valid
    (along x t 0 / (spanOf l).lam + 0))) along_gaze

lemma paid : Paid (loose s) (ride s l x) t := by
  have a := r.veil_blot.comp r.stroll
  have j := ((r.slide.widen r.slope_pos.le).jac.comp r.stroll).tp
  unfold Paid
  apply ((a.smul (j.mv r.play)).mono (by dominance only)).congr
  have e : Ev (loose s =ᶠ[𝓝 (ride s l x t)] fun z =>
      veil pilot s l z • stain s l (reveal (cord pilot) l) z) := r.cov_germ _
  evt [e, r.stroll.uc.continuous, Stop.recede_course r] with e c f
  have k := (step_deriv x (axis (X 4) 3) t).continuousAt
  filter_upwards [c.eventually e, k.eventually f] with u g h
  change recede s l (ride s l x u) = along x u at h
  rw [Function.comp_apply, g, stain_apply, h]
  rfl

end Riding

/-! ## Routes -/

structure Passport (s : Side) (p : ℋ ReelPath) (t : ℋ ℝ) : Prop where
  layer : Layer s (p t)
  stroll : Stroll p t
  paid : Paid (loose s) p t
  speed : ∃ v : ℋ (X 4), Ev (HasDerivAt p (H.val ^ rate • v) t) ∧ Gap 0 (normal s (p t) v)

def Route (s : Side) (y : ℋ (X 4)) (p : ℋ ReelPath) : Prop :=
  Ev (p 0 = y) ∧ ∀ t : ℋ ℝ, Ev (t ∈ Interval) → Passport s p t

variable [Underway] [Ladder]

lemma Riding.passport (r : Riding s l x t) (h : Layer s (ride s l x t)) :
    Passport s (ride s l x) t := by
  refine ⟨h, r.stroll, r.paid, _, ?_, h.helm r⟩
  evt [(Stop.course_slide r).uc.diff le_top] with d
  have b := d.hasFDerivAt.comp_hasDerivAt t (step_deriv x (axis (X 4) 3) t)
  rw [map_smul] at b
  exact b

theorem Layer.route (h : Layer s y) : ∃ p : ℋ ReelPath, Route s y p := by
  by_cases on : ∃ (l : ℋ Kit.Lens) (x : ℋ (X 4)), Stop s l x y
  · obtain ⟨l, x, u⟩ := on
    refine ⟨ride s l x, ?_, fun t ht => ?_⟩
    · simp only [ride, Function.comp_apply, along, step, zero_smul, add_zero]
      exact u.read
    · have e : Fleck (along x t) x := fleck_rate (step_near (by dominance only) ht)
      obtain ⟨g, k⟩ := u.follow h e (u.box.mono fun b => along_cross b.1 _)
      exact Riding.passport k g
  · obtain ⟨v, b, g⟩ := h.direct
    refine ⟨step y v, .all (by simp [step]), fun t ht => ?_⟩
    have d := step_near (x := y) b ht
    have e := fleck_rate d
    have k := h.move e
    have m : ¬ Active Δ pilot s (step y v t) := by
      rintro ⟨l, x, u⟩
      exact on ⟨_, _, u.close k.zone (by vdom [d]) h.zone⟩
    exact ⟨k, step_stroll b, (k.zone.remote_loose_slow m).comp (step_stroll b),
      @v, .all (step_deriv ..), g.ahead (.inr (normal_move s e.symm (.refl _) b))⟩

variable {p : ℋ ReelPath}

lemma Passport.budget (r : Passport s p t) (c : Climate) :
    H.g.Sym ⊤ (s.region.frozen.C (gX s) ∘ p) t fee (H.val ^ (5:ℕ)) := by
  have b := ((r.layer.zone.slow_C c).comp r.stroll).add r.paid
  simp only [Function.comp_def, Pi.sub_apply, sub_add_cancel] at b
  simpa only [Real.rpow_ofNat] using! b

omit [Ladder] in
lemma Passport.valid (r : Passport s p t) :
    Ev (p t ∈ tube 1 ∧ 2 ≤ startX s (p t) ∧
      DifferentiableAt ℝ (postX s ∘ p) t ∧ 2000 * widthX ≤ deriv (postX s ∘ p) t) := by
  obtain ⟨v, d, g⟩ := r.speed
  have k : Ev (2000 * widthX ≤ H.val ^ rate * normal s (p t) v) := by
    unfold widthX
    unfold rate
    dominance only [g.lt, g.loH, show 0 < υX from Epoch.tiny_pos _]
  obtain ⟨_, f⟩ := passes
  evt [r.layer.cyl, r.layer.far, d, k, f] with a b d k f
  have u := ((f.post_reg s (p t) trivial).diff le_top).hasFDerivAt.comp_hasDerivAt t d
  refine ⟨a, b, u.differentiableAt, ?_⟩
  rw [u.deriv, map_smul]
  exact k

omit [Ladder] in
lemma Route.aft (r : Route s y p) (h : Ev (postX s y ≤ 1000 * widthX)) :
    Ev (MapsTo p (Icc (-2) (-1)) (zoneX s 2 (-(1000*widthX)))) := by
  have k : Ev (∀ t ∈ Interval, p t ∈ tube 1 ∧ 2 ≤ startX s (p t) ∧
      DifferentiableAt ℝ (postX s ∘ p) t ∧ 2000 * widthX ≤ deriv (postX s ∘ p) t) :=
    Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht => (r.2 _ ht).valid
  evt [r.1, k, h] with e k h
  intro t ht
  have i : t ∈ Interval := ⟨ht.1, ht.2.trans (by norm_num)⟩
  refine ⟨(k t i).1, (k t i).2.1, ?_⟩
  have d : DifferentiableOn ℝ (postX s ∘ p) Interval :=
    fun u hu => (k u hu).2.2.1.differentiableWithinAt
  have g := (convex_Icc (-2 : ℝ) 0).mul_sub_le_image_sub_of_le_deriv d.continuousOn
    (d.mono interior_subset) (fun u hu => (k u (interior_subset hu)).2.2.2)
    t i 0 ⟨by norm_num, le_rfl⟩ i.2
  rw [Function.comp_apply, Function.comp_apply, e] at g
  have w : 0 < widthX := Hpos _
  price only [ht.2, h, g, w]

theorem across_post (c : Climate)
    (h : Ev (y ∈ zoneX s 0.8 (1000*widthX) ∧ -(1000*widthX) ≤ postX s y)) :
    ∃ p : ℋ ReelPath,
      Ev (p 0 = y ∧ MapsTo p (Icc (-2) (-1)) (zoneX s 2 (-(1000*widthX)))) ∧
      ∀ t : ℋ ℝ, Ev (t ∈ Interval) →
        H.g.Sym ⊤ (s.region.frozen.C (gX s) ∘ p) t fee (H.val ^ (5:ℕ)) := by
  have a := h.mono fun h => h.1.2.2
  have f : Layer s y := by
    refine ⟨h.mono fun h => h.1.1, Fleck.zero_iff.mpr ?_⟩
    have g : Ev (|postX s y| ≤ 1000 * widthX) :=
      h.mono fun h => abs_le.mpr ⟨h.2, h.1.2.2⟩
    unfold widthX at g
    dominance only [g]
  obtain ⟨_, r⟩ := f.route
  exact ⟨_, r.1.and (r.aft a), fun _ ht => (r.2 _ ht).budget c⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Dressing
