module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochLadder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Road
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutHost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcReprice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcScaleCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Frame.FrameExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Box.OptInverseLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Transfer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdWedgeCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFixedPoint

/-!
# Tails in the office (EOpt.2)

In a fixed epoch. Using the straight front specification in `Road`
and the site availability specification in `Office`:

* `ThinArc.single`: a single chart through the tail of a
  macroscopic sweep (narrow lane). Center tracking by the axis-matching
  guarantee and the clearance input. Here depth behaves exponentially and
  is at worst inverse-subpower; this bounds duration and costs.
* `MildArc.sectors`: short wide crossings and long wide corridors in mild
  sectors (wide lane), chosen internally for common thresholds.
  Choose depth cap equal to the square of the offered one; it
  goes to zero faster than any power of sector width. Depth again behaves
  exponentially but can now go down to a fixed negative power.
* `Geometry` for both sector charts: comparing optical and comoving
  coordinates. The raw/nice alignment discrepancy is negligible; after the
  optical graph adjustment, time is still exact and the comoving
  coordinates are still close (with room to spare) to the standard target
  through the full domain. Coverage on time-slices follows by a fixed point argument.

From the receipts we then extract the two sector outputs:
plazas for long corridors, with temporal and cone estimates;
and additional host estimates for short crossings, using an exact
Jacobian factorization. The results
are applied in `SweepAPI` and `MildAPI` in a generic epoch.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Finish

set_option autoImplicit false

open Set Filter

open scoped Dominance Price VDom VPrice

open Function Gauge Wedge
open Ep (K H rates shutter rimWidth tuned)
open scoped Accelerate

open Mild (rect Center)

/-! ## Rectangular domains and margins -/

abbrev yPart (x : X 4) : X 2 := X.tail (X.tail x)

def axis (t : ℝ) : X 4 := X.cons 0 (X.cons t 0)

lemma rect_open (u b lo hi : ℝ) : IsOpen (rect u b (Ioo lo hi)) :=
  show IsOpen (_ ∩ (_ ∩ _)) from
    (isOpen_lt (continuous_apply (0 : Fin 4)).abs continuous_const).inter <|
      (isOpen_Ioo.preimage (continuous_apply (1 : Fin 4))).inter <|
        isOpen_lt (X.continuous_tail.comp X.continuous_tail).norm continuous_const

lemma rect_convex (u b lo hi : ℝ) : Convex ℝ (rect u b (Ioo lo hi)) := by
  intro x hx y hy a c ha hc h
  refine ⟨abs_lt.mpr ((convex_Ioo (-u) u) (abs_lt.mp hx.1) (abs_lt.mp hy.1) ha hc h),
    convex_Ioo lo hi hx.2.1 hy.2.1 ha hc h, ?_⟩
  simpa [Metric.mem_ball] using convex_ball (0 : X 2) b (x := yPart x) (y := yPart y)
    (by simpa [Metric.mem_ball] using hx.2.2) (by simpa [Metric.mem_ball] using hy.2.2) ha hc h

lemma axis_ball {r u b lo hi t : ℝ} (hu : r < u) (hb : r < b)
    (hl : lo < t-r) (hh : t+r < hi) :
    Metric.closedBall (axis t) r ⊆ rect u b (Ioo lo hi) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h0 : |x 0 - 0| ≤ r := (norm_le_pi_norm (x - axis t) 0).trans hx
  have h1 : |x 1 - t| ≤ r := (norm_le_pi_norm (x - axis t) 1).trans hx
  have h2 : ‖X.tail (X.tail x)‖ ≤ r := by
    simpa [axis] using (X.norm_tail_le _).trans ((X.norm_tail_le _).trans hx)
  exact ⟨by price!, ⟨by price!, by price!⟩, h2.trans_lt hb⟩

/-- Rectangular target; `p` is a small margin we can afford beyond.
Lo/hi are endpoints in the *relative* time coordinate. -/
structure Window where
  u : ℝ
  b : ℝ
  lo : ℝ
  hi : ℝ
  lag : ℝ
  mark : ℝ
  mid : X 2
  p : ℝ

namespace Window

section
variable (w : Window)

def raw : Shape where
  q := id
  dom := rect (w.u + w.p) (w.b + w.p) (Ioo (w.lo - 2*w.p) (w.hi + w.p))
  target := rect w.u w.b (Ioo w.lo w.hi)
  start := w.lo - w.p
  lag := w.lag
  mark := w.mark
  mid := w.mid

def start := w.lag + w.lo - 4*w.p

def stop := w.lag + w.hi + 4*w.p

def span := Icc w.start w.stop

structure Regular : Prop where
  pos : 0 < w.p
  u : 0 < w.u
  b : 0 < w.b
  lt : w.lo < w.hi

variable {w}

lemma Regular.ordered (h : w.Regular) : w.start ≤ w.stop := by
  unfold start stop
  price only [h.lt, h.pos]

lemma Regular.nonempty (h : w.Regular) : w.raw.dom.Nonempty := by
  have pp := h.pos
  exact ⟨axis w.lo, axis_ball (r := 0) (by price [h.u]) (by price [h.b])
    (by price) (by price [h.lt]) (Metric.mem_closedBall_self le_rfl)⟩

lemma Regular.subset (h : w.Regular) : w.raw.target ⊆ w.raw.dom := by
  simp only [raw, rect]
  rintro x ⟨hu, ⟨hl, hh⟩, hb⟩
  exact ⟨by price [h.pos], ⟨by price [h.pos], by price [h.pos]⟩, by price [h.pos]⟩

lemma Regular.times (h : w.Regular) {x : X 4} (hx : x ∈ w.raw.dom) :
    w.lag + x 1 ∈ w.span := by
  have ⟨hl, hh⟩ := hx.2.1
  unfold span start stop
  exact ⟨by price! [h.pos], by price! [h.pos]⟩

lemma Regular.cost (h : w.Regular) {x : X 4} (hx : x ∈ w.raw.target) :
    0 < x 1 - w.raw.start ∧ x 1 - w.raw.start ≤ w.stop - w.start := by
  have ⟨hl, hh⟩ := hx.2.1
  simp only [raw, start, stop]
  exact ⟨by price! [h.pos], by price! [h.pos]⟩

lemma Regular.fits (h : w.Regular) (P : Warp.Panel) (hst : P.start = w.raw.start)
    (pr : P.R⁻¹ ≤ w.p) {x : X 4} (hx : x ∈ w.raw.target) :
    Warp.service P x ⊆ w.raw.dom := by
  simp only [raw, rect] at hst hx ⊢
  rcases hx with ⟨hu, ⟨hl, hh⟩, hb⟩
  rintro y ⟨⟨yl, yh⟩, yu, yb⟩
  rw [Real.dist_eq] at yu
  have pp := h.pos
  exact ⟨by price!, ⟨by price!, by price!⟩, by vprice! only [yb, hb, pr]⟩

end

variable [Epoch]

def gap : ℋ ℝ := (Real.sqrt (light .interior))⁻¹

lemma Regular.hem_time [Cur] {w : Window} (h : w.Regular) (hg : gap ≤ w.p)
    {j : Task} {v : Site} {x : X 4} (hx : x ∈ hem .interior j v w.raw) :
    w.lag + x 1 ∈ w.span ∧ |x 0| < w.u + 2*w.p := by
  obtain ⟨z, ⟨hu, ⟨hl, hh⟩, -⟩, xu, xt, -⟩ := hx
  rw [Real.dist_eq] at xu xt
  have pp := h.pos
  unfold span start stop
  unfold gap at hg
  exact ⟨⟨by price!, by price!⟩, by price!⟩

structure Good (w : ℋ Window) : Prop where
  reg : Ev w.Regular
  mag : K.Mag 0 w.p

variable {w : ℋ Window} {j : Task} {o : Office .interior j}

lemma Good.gap_le (h : Good w) : Ev (gap ≤ w.p) := by
  have hp : Ev (0 < w.p) := h.reg.mono fun r => r.pos
  change Ev ((Real.sqrt (H.val ^ Epoch.tiny 70_500_000))⁻¹ ≤ w.p)
  dominance only [h.mag, hp, Epoch.tiny_pos 70_500_000]

def chart (W : Writer) [Cur] (j : Task) (v : Site) (w : Window) :=
  W.draw j v w.raw w.start

variable {v : ℋ Site} {V : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {r : ℋ ℝ}

/-- Once in lane, the growth condition already bounds the whole duration. -/
lemma duration (lane : Lane o v V w.raw I w.start w.stop r) :
    K.Bd 0 (w.stop - w.start) := by
  have fee (t : ℋ ℝ) (ht : Ev (t ∈ w.span)) : K.Bd 0 (t - w.raw.mark) := by
    have g := lane.growth _ ht
    unfold Task.heavy at g
    obtain ⟨a, ha⟩ : K.Modt (Real.exp |t - w.raw.mark|) := by dominance only [g]
    have b : Ev (|t - w.raw.mark| ≤ (a+1) * Real.log K.val) := by
      evt [ha _ (show a < a + 1 by price)] with p
      price +logs [K.pos]
    dominance only [b, K.log_mag]
  vdom [fee _ (lane.span.mono fun p => left_mem_Icc.mpr p.1),
    fee _ (lane.span.mono fun p => right_mem_Icc.mpr p.1)]

lemma Good.extended (h : Good w) (W : Writer) (lane : Lane o v V w.raw I w.start w.stop r) :
    Extended (o.panel v (chart W j v w)) where
  nonempty := h.reg.mono fun r => r.nonempty
  open_target := .all (rect_open ..)
  convex := .all (fun [_] {_} hx => rect_convex _ _ _ _ hx)
  start := h.reg.mono fun r _ hx => sub_pos.mp (r.cost hx).1
  fits := by
    have dg : K.g.Dom (o.B.loss .sharp 0) (o.B.loss .sharp 980) :=
      o.B.growth .sharp (by decide)
    have hc : Ev (o.B.loss .sharp 0 = H.val ^ Epoch.tiny 70_500_000) := lane.valid.sharp
    have hp : Ev (0 < w.p) := h.reg.mono fun r => r.pos
    have pr : Ev ((o.B.loss .sharp 980)⁻¹ ≤ w.p) := by
      dominance only [h.mag, hp, dg, hc, Epoch.tiny_pos 70_500_000]
    evt [pr, h.reg] with hp' hr
    exact fun _ hx => hr.fits _ rfl hp' hx
  duration x hx := by
    change K.Bd 0 (x 1 - w.raw.start)
    have := (h.reg.and hx).mono fun ⟨r, z⟩ => r.cost z
    obtain ⟨h1, h2⟩ := Ev.and_iff.mp this
    dominance only [h1, h2, Window.duration lane]

end Window

section
variable [Epoch]
variable {j : Task} (o : Office .interior j) (v : ℋ Site) (s : ℋ Shape)

/-- The successful output of honoring the request drawn by the tail construction. -/
structure Report : Prop extends Honors o v s where
  valid : Valid o
  done : ∃ V : ℋ (Set (X 4)), Done o v V s
  dummy : Ev (v.dummy = false)
  tail : j.tail
  subset : Ev (s.target ⊆ s.dom)

variable {o v s}

lemma report {V : ℋ (Set (X 4))} {I : ℋ (Set ℝ)} {w : ℋ Window} {r : ℋ ℝ} {W : Writer}
    (hw : W.OK) (ht : j.tail) (hd : Ev (v.dummy = false))
    (good : Window.Good w) (lane : Lane o v V w.raw I w.start w.stop r) :
    Report o v (w.chart W j v) := by
  have done := hw lane (good.extended W lane)
  exact ⟨lane.honors _ done.toRequest, lane.valid, ⟨V, done⟩, hd, ht,
    good.reg.mono fun h => h.subset⟩

lemma Report.clock (h : Report o v s) : Ev (∀ x ∈ s.dom, s.q x 0 = s.lag + x 1) :=
  h.shape.mono fun c _ hx => c.clock _ hx (by rintro rfl; cases h.tail)

lemma Report.time (h : Report o v s) :
    Ev (∀ x ∈ s.dom, j.y v.a s x 0 = s.lag + x 1) := by
  evt [h.clock, h.valid.ambient.smooth] with c g
  exact fun x hx => ((g v.a).2.2 (s.q x)).trans (c x hx)

end

/-! ## More on growth and duration -/

section
variable [Epoch] {x : ℋ ℝ}

lemma duration_little (hp : Ev (0 ≤ x)) (h : K.Bd 0 (Real.exp x)) :
    Cv (x / Real.log H.val) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  change Ev (dist (x / Real.log H.val) 0 < ε)
  have b : Ev (Real.exp x < H.val ^ ε) := by dominance only [h, hε]
  evt [hp, b] with hx h
  rw [Real.dist_eq]
  price +logs only [hx, h, H.one_lt, hε]

variable [Climate]

omit [Epoch] [Climate] in
lemma exp_abs (s t : ℋ ℝ) :
    Ev (Real.exp |t-s| = max (Real.exp (t-s)) (Real.exp (s-t))) := by
  evt []
  rw [abs_eq_max_neg, neg_sub, Real.exp_monotone.map_max]

lemma gap_exp (a s t : ℋ ℝ) :
    Ev (Real.exp (t-s) = (depth rates a t / depth rates a s) ^ rates.κ⁻¹) := by
  evt []
  unfold depth
  rw [← Real.exp_sub, ← Real.exp_mul]
  congr 1
  price +ideal only [Climate.κ]

end

/-! ## Comoving coordinate changes at negligible error -/

section
variable [Epoch]

/-- Uncut field estimates; we just use the alignment maps part (nice and raw,
and comparison). -/
abbrev Book := Ep.UncutBook tuned

lemma nice_negl (bk : Book) {x y : ℋ (X 4)} (h : K.Negl (x-y)) :
    K.Negl (Ep.chartNiceOn tuned x - Ep.chartNiceOn tuned y) := by
  have dg := dom_segment (x := y) (y := x) fun z _ =>
    let e := (bk.nice.maps.speed_chart z).high
    ⟨e.uc.diff le_top, fun i => (e.pd i (l := ⊤) le_top).val⟩
  dominance only [dg, h]

lemma radial_negl {d : ℋ ℝ} {x y : ℋ (X 4)}
    (dp : Ev (0 < d)) (dpow : ∀ r : ℝ, K.Modt (d ^ r)) (ht : Ev (x 0 = y 0))
    (h : K.Negl (X.tail x - X.tail y)) {u : ℋ (X 4)}
    (ut : Ev (u 0 = x 0 - y 0))
    (us : Ev (X.tail u = dil rates d (X.tail x - X.tail y))) :
    K.Negl u := by
  apply Scale.Negl.of_pi
  intro i
  induction i using Fin.cases with
  | zero =>
    have : Ev (u 0 = 0) := (ut.and ht).mono fun ⟨e, t⟩ => e.trans (sub_eq_zero.mpr t)
    dominance! only [this]
  | succ i =>
    change K.Negl (X.tail u i)
    have e : Ev (X.tail u i = d ^ wt rates i * (X.tail x - X.tail y) i) :=
      us.mono fun e => congrFun e i
    dominance only [dp, dpow (wt rates i), e, h.apply i]

lemma narrow_negl (bk : Book) {x y : ℋ (X 4)} {a : ℋ ℝ}
    (d : K.Mag 0 (depth rates a (y 0))) (ht : Ev (x 0 = y 0))
    (h : K.Negl (X.tail x - X.tail y)) :
    K.Negl (Task.narrow.place a x - Task.narrow.place a y) := by
  have dp : Ev (0 < depth rates a (y 0)) := .all (Real.exp_pos _)
  refine nice_negl bk (radial_negl dp (fun _ => by dominance only [dp, d]) ht h (.all rfl) ?_)
  evt [ht] with t
  simp only [com, t, X.tail_sub, X.tail_cons, add_sub_add_left_eq_sub]
  funext i
  exact (mul_sub ..).symm

end

/-! ## A single chart through the narrow arc -/

namespace ThinArc

variable [Epoch]

local notation "J" => (Task.narrow)

def window (s e w : ℝ) : Window where
  u := w^3
  b := w^3
  lo := s - w^3
  hi := e + w^3
  lag := 0
  mark := s
  mid := 0
  p := w^3

/-- Conditions to run the narrow front. `w` is possibly smaller than the
clearance radius `r` of `Narrow.Live`, chosen vanishing. -/
structure Plan (o : Office .interior J) (v : ℋ Site) (l : ℋ Ruling)
    (s e r w : ℋ ℝ) : Prop extends Narrow.Live o l s e r v where
  valid : Valid o
  le : Ev (s ≤ e)
  margin : Margin w
  small : Tiny w
  room : Ev (w ≤ r)

variable {o : Office .interior J} {v : ℋ Site} {l : ℋ Ruling} {s e r w : ℋ ℝ}

namespace Plan

variable (h : Plan o v l s e r w)
include h

lemma pos : Ev (0 < r) := (h.margin.2.and h.room).mono fun ⟨a, b⟩ => a.trans_le b

lemma cubic : Ev (0 < w^3) := h.margin.2.mono fun p => pow_pos p _

lemma left : Ev (s ∈ Narrow.times s e r) :=
  (h.pos.and h.le).mono fun ⟨a, b⟩ => ⟨by price, by price⟩

lemma right : Ev (e ∈ Narrow.times s e r) :=
  (h.pos.and h.le).mono fun ⟨a, b⟩ => ⟨by price, by price⟩

lemma span : Ev ((window s e w).span ⊆ Narrow.times s e r) := by
  have c : Ev (6*w^3 ≤ w) := by dominance only [h.margin.2, h.small]
  evt [h.room, h.cubic, c] with room p c
  simp only [Window.span, Window.start, Window.stop, window, Narrow.times]
  exact Icc_subset_Icc (by price) (by price)

lemma gap_bd [Climate] (x y : ℋ ℝ) (hx : Ev (x ∈ Narrow.times s e r))
    (hy : Ev (y ∈ Narrow.times s e r)) :
    K.Bd 0 (Real.exp (y-x)) := by
  have bx : K.Mag 0 (depth rates v.a x) := h.depth _ hx
  have bY : K.Mag 0 (depth rates v.a y) := h.depth _ hy
  have px : Ev (0 < depth rates v.a x) := .all (Real.exp_pos _)
  have py : Ev (0 < depth rates v.a y) := .all (Real.exp_pos _)
  dominance only [gap_exp v.a x y, bx, bY, px, py]

lemma good : Window.Good (window s e w) where
  reg := by
    evt [h.le, h.cubic] with le p
    exact ⟨p, p, p, by simp only [window]; price⟩
  mag := by
    change K.Mag 0 (w^3)
    dominance only [h.margin.1]

lemma thin : Thin J v (Narrow.space s e r v) (window s e w).raw
    (window s e w).start (window s e w).stop w where
  kind := rfl
  active := h.site.mono fun a => a.1
  room := by
    evt [h.span, h.room] with t b
    exact fun _ q d => ⟨t q, d.trans b⟩
  reach := by
    have c : Ev (3*w^3 ≤ w^2) := by dominance only [h.margin.2, h.small]
    evt [h.good.reg, h.good.gap_le, c] with reg g c
    intro x hx
    have hu : |x 0| < w^3 + 2*w^3 := (reg.hem_time g hx).2
    obtain ⟨z, hz, -, -, d⟩ := hx
    have hside (y) : side J v (window s e w).raw y = X.tail (X.tail y) := by
      change 1 * (_ - 0) = _
      rw [sub_zero, one_mul]
    rw [hside, hside] at d
    rw [hside]
    have t := dist_triangle (X.tail (X.tail x)) (X.tail (X.tail z)) 0
    rw [dist_zero_right, dist_zero_right] at t
    have b : ‖X.tail (X.tail z)‖ < w^3 + w^3 := hz.2.2
    have e : dist (X.tail (X.tail x)) (X.tail (X.tail z)) ≤ w^3 := d.trans g
    exact ⟨by price, by price⟩

lemma lane [Climate] : Lane o v (Narrow.space s e r v) (window s e w).raw (Narrow.times s e r)
    (window s e w).start (window s e w).stop w where
  toVenue := h.toVenue
  toTailAxis := h.toTailAxis
  valid := h.valid
  span := (h.good.reg.mono fun reg => reg.ordered).and h.span
  open_dom := .all (rect_open ..)
  times := by
    evt [h.good.reg, h.good.gap_le] with reg g
    exact fun _ hx => (reg.hem_time g hx).1
  growth t ht := by
    have a : Ev (t ∈ Narrow.times s e r) := (h.span.and ht).mono fun ⟨f, x⟩ => f x
    change K.g.Dom (Real.exp |t-s|) (H.val ^ (100 : ℝ))
    dominance only [h.gap_bd s t h.left a, h.gap_bd t s a h.left, exp_abs s t]
  quick _ _ h := by cases h
  margin := h.margin
  small := h.small
  route := .inl h.thin

end Plan

def segment (l : Ruling) (T : X 4 → ℝ) (s e : ℝ) : Segment where
  l := l
  clock := T
  lo := s
  hi := e
  μ := 0

def shape (W : Writer) [Cur] (s e w : ℝ) (v : Site) :=
  (window s e w).chart W J v

omit [Epoch] in
lemma segment_center (l : Ruling) (s e t : ℝ) :
    (segment l Bad.cyl s e).center t = axis t := by
  change Function.update (0 : X 4) (1 : Fin 4) (t-0) = _
  funext i
  fin_cases i <;> simp [axis, Function.update] <;> rfl

namespace Plan

variable (h : Plan o v l s e r w) {W : Writer}
include h

lemma target (W : Writer) : Ev (∀ t ∈ Icc s e,
    Metric.closedBall (axis t) (w^3 / 2) ⊆ (shape W s e w v).target) := by
  evt [h.cubic] with hp
  rintro t ⟨tl, tu⟩
  change _ ⊆ rect (w^3) (w^3) (Ioo (s-w^3) (e+w^3))
  exact axis_ball (by price) (by price) (by price) (by price)

lemma follows (bk : Book) (rep : Report o v (shape W s e w v))
    (t : ℋ ℝ) (ht : Ev (t ∈ Icc s e)) :
    K.g.Dom ((J).y v.a (shape W s e w v) (axis t) - l.pt t) shutter := by
  let S : ℋ Shape := shape W s e w v
  let x : ℋ (X 4) := axis t
  have hx : Ev (x ∈ S.dom) := by
    evt [h.target W, ht, h.cubic, rep.subset] with b ht p u
    exact u (b t ht (Metric.mem_closedBall_self (by positivity)))
  have hx' : Ev (x ∈ hem .interior J v S) := hx.mono fun hx =>
    ⟨_, hx, by rw [dist_self]; positivity, by rw [dist_self]; positivity,
      by rw [dist_self]; positivity⟩
  have tx : Ev (S.q x 0 = t) := by
    evt [rep.clock, hx] with clk hx
    exact (clk x hx).trans (zero_add t)
  have z : Ev (v.ν * x 0 = 0) := .all (mul_zero _)
  obtain ⟨V, done⟩ := rep.done
  have middle := done.active (h.site.mono fun a => a.1)
  have test : Ev (X.tail (X.tail x) = S.mid ∧ innerRange (v.ν * x 0)) := by
    evt [z] with z
    refine ⟨?_, ?_⟩
    · change X.tail (X.tail (axis t)) = 0
      simp [axis]
    · unfold innerRange Ep.shutter
      rw [z, abs_zero]
      have := H.pos
      positivity
  let y : ℋ (X 4) := Ray.event t (v.ray 0 t)
  have d := h.depth t (by
    evt [h.pos, ht] with p ht
    obtain ⟨a, b⟩ := ht
    exact ⟨by price, by price⟩)
  have ne : K.Negl (X.tail (S.q x) - X.tail y) := by
    refine (middle.middle x hx' test).1.congr ?_
    change Ev (X.tail (S.q x) - (v.ray (v.ν * x 0) (S.q x 0)).1 = _)
    evt [tx, z] with tx z
    simp only [tx, z, y, Ray.event, X.tail_cons]
  have n : K.Negl ((J).place v.a (S.q x) - (J).place v.a y) := narrow_negl bk d tx ne
  have u : K.g.Dom ((J).place v.a (S.q x) - (J).place v.a y) shutter := by
    unfold Ep.shutter
    dominance only [n]
  exact (u.add (h.track _ ht)).congr (by
    evt []
    exact sub_add_sub_cancel ..)

variable [Climate]

lemma runs (bk : Book) (rep : Report o v (shape W s e w v))
    {T : ℋ (X 4 → ℝ)} (ht : Ev (T = Bad.cyl)) :
    Runs (o.panel v (shape W s e w v)) (segment l T s e) where
  time := by
    have little := duration_little (h.le.mono fun a => sub_nonneg.mpr a)
      (h.gap_bd _ _ h.left h.right)
    exact little.congr_ev (ht.mono fun t => by rw [t]; rfl)
  clock := by
    evt [rep.time, ht] with clock ht
    rw [ht]
    refine ⟨continuousOn_id, monotoneOn_id, fun x hx => ?_⟩
    exact (clock x hx).trans (add_comm 0 _)
  room := by
    refine ⟨w^3/2, by dominance only [h.margin.1], ?_⟩
    evt [h.target W, h.cubic, ht] with tar c ht
    rw [ht]
    refine ⟨by positivity, fun t tt => ?_⟩
    rw [segment_center]
    exact tar _ tt
  track t tt := by
    refine (h.follows bk rep t tt).congr ?_
    evt [ht] with ht
    rw [ht, segment_center]
    rfl
  depth x hx := by
    apply h.depth (0 + x 1)
    evt [rep.subset, hx, h.span, h.good.reg] with sub hx t reg
    exact t (reg.times (sub hx))

end Plan

/-- A cleared narrow site gives a single sweep chart. -/
public theorem single [Climate] (bk : Ep.UncutBook tuned) {W : Writer} (hw : W.OK)
    (valid : Valid o) (live : Narrow.Live o l s e r v) (m : Margin r) (le : Ev (s ≤ e))
    {T : ℋ (X 4 → ℝ)} (ht : Ev (T = Bad.cyl)) (ps : List Rough.Probe) (N : ℕ) :
    Sweep.Single .interior l T s e ps N := by
  have lp : Ev (0 < (Real.log K.val)⁻¹) := .all (inv_pos.mpr (Real.log_pos K.one_lt))
  have lt : Cv (Real.log K.val)⁻¹ 0 := tendsto_inv_atTop_zero.comp K.log_tendsto
  have h : Plan o v l s e r (min r (Real.log K.val)⁻¹) :=
    ⟨live, valid, le, ⟨by dominance only [m.1, m.2, K.log_mag, lp],
      (m.2.and lp).mono fun p => lt_min p.1 p.2⟩,
      by dominance only [m.2, lp, cv_zero_iff.mp lt], .all (min_le_left ..)⟩
  have rep := report hw rfl (h.site.mono fun a => a.2) h.good h.lane
  exact rep.loft (.inr rfl) rep.dummy _ (h.runs bk rep ht) _ _

end ThinArc

/-! ## Whole sectors in one chart -/

namespace MildArc

open Mild (threshold)

variable [Epoch]

lemma threshold_pos : Ev (0 < threshold) := .all (Real.rpow_pos_of_pos H.pos _)

/-- A usable depth: vanishing faster than any power of width (in our applications
`w > 0`), but above a negative-power floor in the epoch scale. -/
structure Range (w d : ℋ ℝ) : Prop where
  deep : Deep w⁻¹ d
  rim : Deep rimWidth d
  floor : Ev (threshold^2 ≤ d)

namespace Range

variable {w d : ℋ ℝ}

lemma pos (h : Range w d) : Ev (0 < d) :=
  (threshold_pos.and h.floor).mono fun ⟨p, f⟩ => (pow_pos p 2).trans_le f

lemma tiny (h : Range w d) : Tiny d := deep_tiny h.deep

lemma modt (h : Range w d) (r : ℝ) : K.Modt (d ^ r) := by
  have : K.Modt threshold⁻¹ := by unfold Mild.threshold; dominance only
  dominance only [this, threshold_pos, h.floor, h.pos, h.tiny]

lemma margin (h : Range w d) {r : ℝ} (hp : 0 < r) : Tiny (d ^ r * w⁻¹) :=
  deep_pow h.deep h.pos hp

end Range

lemma rim_pos [Climate] : Ev (0 < rimWidth) :=
  (Climate.rim_large 1).mono fun b => lt_of_lt_of_le zero_lt_one b

lemma rim_inv_tiny [Climate] : Tiny rimWidth⁻¹ :=
  cv_zero_iff.mp <| tendsto_inv_atTop_zero.comp (tendsto_atTop.mpr Climate.rim_large)

lemma dpos (c : ℋ Center) (t : ℋ ℝ) : Ev (0 < c.d t) :=
  .all (Real.exp_pos _)

lemma scale_pos [Climate] (c : ℋ Center) (t : ℋ ℝ) (i) : Ev (0 < c.T t i) :=
  ti_pos .wide c.time t i

lemma Range.scale [Climate] [Ladder] {c : ℋ Center} {t w : ℋ ℝ}
    (h : Range w (c.d t)) (i) :
    ordinary.Dom (c.T t i) (c.d t ^ (0.48 : ℝ)) ∧
    ordinary.Dom (c.d t ^ (0.5 : ℝ)) (c.T t i) := by
  refine Dusk.ti (j := .wide) (a := c.time) (t := t) ⟨rfl, h.rim, ?_⟩ _
  change K.g.Dom (c.d t)⁻¹ (H.val ^ Epoch.big 47_140_000)
  have f := h.floor
  unfold Mild.threshold at f
  dominance only [h.pos, f]

/-- For the growth condition in these tasks the reciprocal redshift rate
determines how long, hence how high an exponential, we might have to pay. -/
lemma Range.growth [Climate] [Ladder] (k : rates.κ = Ep.κ) {c : ℋ Center} {s t w : ℋ ℝ}
    (hs : Range w (c.d s)) (ht : Range w (c.d t)) :
    K.g.Dom (Real.exp (t-s)) (H.val ^ Epoch.big 47_140_000) := by
  have f := hs.floor
  unfold Mild.threshold at f
  have g : Ev (Real.exp (t-s) = (c.d t / c.d s) ^ rates.κ⁻¹) := gap_exp ..
  rw [k] at g
  have ratio : Ev (c.d t / c.d s ≤ H.val ^ (Epoch.big 47_100_000 * 2)) := by
    dominance only [ht.tiny, hs.pos, ht.pos, f]
  have bound : Ev (Real.exp (t-s) ≤ H.val ^ (Epoch.big 47_100_000 * 2 * Ep.κ⁻¹)) := by
    evt [ratio, g, hs.pos, ht.pos] with r g p q
    rw [g, Real.rpow_mul H.pos.le]
    exact Real.rpow_le_rpow (by positivity) r (by price only)
  dominance only [bound]

/-! The request window. Its screen origin should match the
sector's angular center, even though the reference line of the
construction itself may have a different angular coordinate. -/

def S [Cur] (j : Task) (c : Center) (s : ℝ) := if j.quick then c.T s else 1

def lag (j : Task) (s : ℝ) := if j.quick then s else 0

def radius (j : Task) (w : ℝ) := if j.quick then 1 else w

def lo (j : Task) (s : ℝ) := if j.quick then (-1) else s-2

def hi (j : Task) (e : ℝ) := if j.quick then 1 else e+2

def times (j : Task) (s e : ℝ) := Ioo (lo j s) (hi j e)

def window [Cur] (j : Task) (v : Site) (c : Center) (w s e : ℝ) : Window where
  u := 0.5
  b := radius j w
  lo := lo j s
  hi := hi j e
  lag := lag j s
  mark := s
  mid := (v.y - c.y) / S j c s
  p := w^3

/-- Deterministically chosen front. -/
def shape (W : Writer) [Cur] (j : Task) (v : Site) (c : Center) (w s e : ℝ) :=
  (window j v c w s e).chart W j v

def Kind (j : Task) := j = .short ∨ j = .wide

variable {j : Task}

omit [Epoch] in
lemma Kind.mild (h : Kind j) : j.mild := by rcases h with rfl | rfl <;> rfl

omit [Epoch] in
lemma Kind.tail (h : Kind j) : j.tail := by rcases h with rfl | rfl <;> rfl

/-- Data for the subsequent estimates in both cases. In
particular the window placement is centered as desired in outer
angular coordinates (we'll still have small angular errors for
the chart itself). -/
structure Receipt (o : Office .interior j) (v : ℋ Site) (q : ℋ Shape)
    (c : ℋ Center) (w s e : ℋ ℝ) : Prop extends Report o v q where
  kind : Kind j
  wp : Ev (0 < w)
  anchor : Ev (v.a = c.time)
  mark : Ev (q.mark = s)
  shift : Ev (q.lag = lag j s)
  target : Ev (q.target = rect 0.5 (radius j w) (times j s e))
  center : Ev (∀ x, v.y + side j v q x = c.y + S j c s * yPart x)
  base : Range w (c.d s)
  range (x : ℋ (X 4)) : Ev (x ∈ q.dom) → Range w (c.d (lag j s + x 1))

lemma S_pos [Climate] (j : Task) (c : ℋ Center) (s : ℋ ℝ) :
    Ev (∀ i, 0 < S j c s i) := by
  apply Ev.forall_finite.mpr
  intro i
  unfold S
  split
  · exact scale_pos ..
  · exact .all zero_lt_one

lemma center [Cur] (v : Site) (c : Center) (w s e : ℝ)
    (kind : Kind j) (anchor : v.a = c.time) (hp : ∀ i, 0 < S j c s i)
    (x : X 4) :
    v.y + side j v (window j v c w s e).raw x = c.y + S j c s * yPart x := by
  have chi : j.χ v.a (window j v c w s e).raw = S j c s := by
    rw [anchor]
    rcases kind with rfl | rfl <;> rfl
  unfold side
  rw [chi]
  funext i
  change v.y i + S j c s i * (yPart x i - (v.y i - c.y i) / S j c s i) =
    c.y i + S j c s i * yPart x i
  rw [mul_sub, mul_div_cancel₀ _ (hp i).ne']
  price only

omit [Epoch] in
lemma radius_pos {w : ℋ ℝ} (h : Ev (0 < w)) : Ev (0 < radius j w) := by
  unfold radius
  split
  · exact .all zero_lt_one
  · exact h

/-- Conditions to run either mild front, with time range restricted
to allow padding. -/
structure Plan (o : Office .interior j) (v : ℋ Site) (c : ℋ Center)
    (ζ w s e : ℋ ℝ) : Prop extends Sector.Climate ζ w, Sector.Live o ζ w c v where
  valid : Valid o
  kind : Kind j
  left : Ev (s ∈ c.range (ζ^2))
  right : Ev (e ∈ c.range (ζ^2))
  le : Ev (s ≤ e)

omit [Epoch] in
lemma deep_mono {x y z : ℋ ℝ} (hx : Ev (0 < x)) (hs : Ev (x ≤ y)) (d : Deep z y) :
    Deep z x := by
  intro n
  rw [cv_zero_iff]
  dominance only [hx, hs, cv_zero_iff.mp (d n)]

variable {o : Office .interior j} {v : ℋ Site} {c : ℋ Center} {ζ w s e : ℋ ℝ}

namespace Plan

variable (h : Plan o v c ζ w s e)
include h

lemma anchor : Ev (v.a = c.time) := h.site.mono fun a => a.2.1

lemma tiny : Tiny w := cv_zero_iff.mp h.small

lemma wp : Ev (0 < w) := h.width.2

lemma cubic : Ev (0 < w^3) := h.wp.mono fun p => pow_pos p _

lemma tiny_p : Ev (w^3 ≤ 0.001) := by dominance only [h.tiny, show (0 : ℝ) < 0.001 by price]

variable [Climate]

lemma pad : Ev (Icc (s-4) (e+4) ⊆ Sector.times ζ c) := by
  let C := Real.exp (4 * rates.κ)
  have cp : 0 < C := Real.exp_pos _
  have a : Ev (threshold^2 * C ≤ threshold) := by
    unfold Mild.threshold
    dominance only [Epoch.big_pos 47_100_000, cp]
  have b : Ev (ζ^2 * C ≤ ζ) := by dominance only [h.pos.2, deep_tiny h.deep, cp]
  evt [a, b, h.left, h.right] with a b hl hr
  rintro t ⟨lt, gt⟩
  have us : c.d s ≤ c.d t * C := by
    unfold Mild.Center.d depth C
    rw [← Real.exp_add, Real.exp_le_exp]
    price only [lt, Climate.κ]
  have ue : c.d t ≤ c.d e * C := by
    unfold Mild.Center.d depth C
    rw [← Real.exp_add, Real.exp_le_exp]
    price only [gt, Climate.κ]
  exact ⟨le_of_mul_le_mul_right (a.trans (hl.1.trans us)) cp,
    ue.trans ((mul_le_mul_of_nonneg_right hr.2 cp.le).trans b)⟩

omit [Climate] in
lemma range {t : ℋ ℝ} (ht : Ev (t ∈ Sector.times ζ c)) : Range w (c.d t) where
  floor := ht.mono fun a => a.1
  deep := deep_mono (dpos c t) (ht.mono fun a => a.2) h.deep
  rim := deep_mono (dpos c t) (ht.mono fun a => a.2) h.rim

lemma base : Range w (c.d s) := h.range (by
  evt [h.pad, h.le] with p le
  exact p ⟨by price, by price⟩)

local notation "win" => (window j v c w s e)

lemma span : Ev ((win).span ⊆ Sector.times ζ c) := by
  evt [h.pad, h.le, h.tiny_p] with p le wp
  refine subset_trans (Icc_subset_Icc ?_ ?_) p <;>
    simp only [Window.start, Window.stop, window, lo, hi, lag] <;> split <;> price

omit [Climate] in
lemma good : Window.Good (win) where
  reg := by
    evt [h.cubic, radius_pos (j := j) h.wp, h.le] with p b le
    refine ⟨p, by change (0 : ℝ) < 0.5; price, b, ?_⟩
    simp only [window, lo, hi]
    split <;> price
  mag := by
    change K.Mag 0 (w^3)
    dominance only [h.width.1]

lemma growth [Ladder] (k : rates.κ = Ep.κ) (t : ℋ ℝ) (ht : Ev (t ∈ (win).span)) :
    K.g.Dom (Real.exp |t-s|) j.heavy := by
  have t' := h.range ((h.span.and ht).mono fun ⟨a, b⟩ => a b)
  simp only [Task.heavy, h.kind.mild, ↓reduceIte]
  dominance only [h.base.growth k t', t'.growth k h.base, exp_abs s t]

omit [Climate] in
lemma quick (t : ℋ ℝ) (ht : Ev (t ∈ (win).span)) (q : j.quick) :
    ordinary.Dom (t - (win).lag) 1 := by
  have b : Ev (|t - (win).lag| ≤ 4) := by
    evt [ht, h.tiny_p] with ht p
    simp only [Window.span, Window.start, Window.stop, mem_Icc, window, lo, hi, lag,
      ite_eq_left q] at ht ⊢
    price
  dominance only [b]

variable [Ladder]

lemma screen : Ev (∀ x : X 2, ‖x‖ < radius j w + w^3 → ‖S j c s * x‖ ≤ 1.5*w) := by
  unfold S radius
  split
  · have b : Ev (∀ i, c.T s i ≤ w/2) := by
      refine Ev.forall_finite.mpr fun i => ?_
      dominance only [h.wp, (h.base.scale i).1,
        h.base.margin (r := 0.48) (by price)]
    evt [b, h.wp, h.tiny_p, Ev.forall_finite.mpr (scale_pos c s)] with b wp p pos
    intro x hx
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (pos i).le]
    have l : ‖x i‖ ≤ 2 := (norm_le_pi_norm x i).trans (by price)
    exact (mul_le_mul (b i) l (norm_nonneg _) (by positivity)).trans (by price)
  · have p : Ev (2*w^3 ≤ w) := by dominance only [h.wp, h.tiny]
    evt [p] with p
    intro x hx
    rw [one_mul]
    price

omit [Ladder] in
lemma centered : Ev (∀ x, v.y + side j v (win).raw x = c.y + S j c s * yPart x) :=
  (h.anchor.and (S_pos _ _ _)).mono fun ⟨a, p⟩ => center _ _ _ _ _ h.kind a p

lemma wide : Wide j v (Sector.space ζ w c) (win).raw (win).start (win).stop w c.y where
  kind := h.kind.mild
  center := h.site.mono fun a => a.2.2
  deep t ht n := by
    refine ((h.range ((h.span.and ht).mono fun ⟨a, b⟩ => a b)).deep n).congr_ev ?_
    evt [h.anchor] with a
    rw [a, Task.d, ite_eq_left h.kind.tail]
    rfl
  room := by
    simp only [Task.N, ite_eq_left h.kind.mild]
    evt [h.span] with u
    exact fun q qt qz qy => ⟨u qt, qz, qy⟩
  extra q hq := by
    apply h.extra
    simp only [Task.N, ite_eq_left h.kind.mild] at hq
    evt [h.span, hq] with u q
    exact ⟨u q.1, q.2.1, q.2.2.trans (by price)⟩
  reach := by
    have p : Ev (10*w^3 ≤ w) := by dominance only [h.wp, h.tiny]
    evt [h.good.reg, h.good.gap_le, h.tiny_p, h.centered, h.screen, p, h.wp]
      with reg g tiny cen screen p wp
    intro x hx
    have u : |x 0| < 0.5 + 2*w^3 := (reg.hem_time g hx).2
    refine ⟨by price, ?_⟩
    obtain ⟨z, hz, -, -, d⟩ := hx
    apply (dist_triangle _ (v.y + side j v (win).raw z) _).trans
    rw [dist_add_left, cen, dist_eq_norm _ c.y, add_sub_cancel_left]
    exact (add_le_add (show _ ≤ w^3 from d.trans g) (screen _ hz.2.2)).trans (by price)

variable (k : rates.κ = Ep.κ)
include k

lemma lane : Lane o v (Sector.space ζ w c) (win).raw (Sector.times ζ c)
    (win).start (win).stop w where
  toVenue := h.toVenue
  toTailAxis := h.toTailAxis
  valid := h.valid
  span := (h.good.reg.mono fun r => r.ordered).and h.span
  open_dom := .all (rect_open ..)
  times := by
    evt [h.good.reg, h.good.gap_le] with reg g
    exact fun _ hx => (reg.hem_time g hx).1
  growth := h.growth k
  quick := h.quick
  margin := h.width
  small := h.tiny
  route := .inr ⟨_, h.wide⟩

lemma receipt {W : Writer} (hw : W.OK) :
    Receipt o v (shape W j v c w s e) c w s e where
  toReport := report hw h.kind.tail (h.site.mono fun a => a.1) h.good (h.lane k)
  kind := h.kind
  wp := h.wp
  anchor := h.anchor
  mark := .all rfl
  shift := .all rfl
  target := .all rfl
  center := h.centered
  base := h.base
  range x hx := h.range (by
    evt [h.good.reg, h.span, hx] with reg u x
    exact u (reg.times x))

end Plan

end MildArc

/-! ## From close labels to coverage -/

namespace MildArc

/-- Coverage from the small coordinate errors, by Brouwer on displacements. -/
lemma cover {r : ℝ} (rp : 0 < r) {I : Set ℝ} {b : Box} (v : b.Valid)
    (dom : b.dom = rect 0.5 r I)
    {f g : X 4 → X 4} (cg : Continuous g) (right : RightInverse g f)
    (near : ∀ x ∈ b.dom, |g (b.y x) 0 - x 0| ≤ 0.0001 ∧ g (b.y x) 1 = x 1 ∧
      ∀ i, |g (b.y x) (screen i) - x (screen i)| ≤ r/4) :
    MapsTo f (rect 0.49 (r/2) I) b.patch := by
  rintro x ⟨u, time, w⟩
  let a : X 4 := X.cons 0.0001 (X.cons 0 (fun _ => r/4))
  let s := Icc (-a) a
  let err := fun y => g (b.y y) - y
  have bound : MapsTo err b.dom s := by
    intro y hy
    obtain ⟨z, t, side⟩ := near _ hy
    have h : ∀ i, |err y i| ≤ a i := by
      refine Fin.cases z (Fin.cases ?_ ?_)
      · change |g (b.y y) 1 - y 1| ≤ 0
        rw [t, sub_self, abs_zero]
      · simpa only [screen.eq_succ, err, Pi.sub_apply, a, X.cons_succ] using side
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  have mem : x ∈ b.dom := dom.symm ▸ (show x ∈ rect 0.5 r I from ⟨by price, time, by price⟩)
  have room : MapsTo (x - ·) s b.dom := by
    rw [dom]
    intro d hd
    have h (i) : |d i| ≤ a i := abs_le.mpr ⟨hd.1 i, hd.2 i⟩
    have dy : ‖yPart d‖ ≤ r/4 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        have qi := h i.succ.succ
        simp only [a, X.cons_succ] at qi
        exact qi
    have t : d 1 = 0 := abs_nonpos_iff.mp (h 1)
    change |x 0 - d 0| < _ ∧ x 1 - d 1 ∈ I ∧ ‖yPart x - yPart d‖ < _
    rw [t, sub_zero]
    exact ⟨by price! only [u, show |d 0| ≤ 0.0001 from h 0], time, by vprice! only [w, rp, dy]⟩
  have cy : ContinuousOn b.y b.dom :=
    fun _ hy => (v.smooth_y _ hy).continuousAt.continuousWithinAt
  have cont : ContinuousOn err b.dom := (cg.comp_continuousOn cy).sub continuousOn_id
  obtain ⟨d, hd, eq⟩ := fixedPoint ⟨_, bound mem⟩ isCompact_Icc (convex_Icc ..)
    (bound.comp room) (cont.comp (continuousOn_const.sub continuousOn_id) room)
  refine ⟨_, room hd, ?_⟩
  have hit : g (b.y (x-d)) = x := (sub_eq_iff_eq_add.mp eq).trans (add_sub_cancel ..)
  exact (right _).symm.trans (congrArg f hit)

/-! ### Exact formulas and round-trips -/

variable [Epoch]

def align (j : Task) [Cur] :=
  if j.quick then Ep.chartNiceOn tuned else Ep.chart

def back (j : Task) [Cur] :=
  if j.quick then Ep.chartInvNiceOn tuned else Ep.chartInv

def event (j : Task) [Cur] (c : Center) (s : ℝ) :=
  align j ∘ com Cyl.focus rates c.time ∘ c.point (lag j s) (S j c s)

def locate (j : Task) [Cur] (c : Center) :=
  uncom Cyl.focus rates c.time ∘ back j

def coord (j : Task) [Cur] (c : Center) (s : ℝ) :=
  c.label (lag j s) (S j c s) ∘ locate j c

lemma back_time (j : Task) [Cur] (y : X 4) : back j y 0 = y 0 := by
  unfold back
  split <;> exact Source.unchart_time _ _

lemma back_props (bk : Book) (j : Task) :
    Ev (Continuous (back j) ∧ RightInverse (back j) (align j)) := by
  have cont : Ev (∀ x, ContinuousAt (back j) x) := by
    refine Ev.forall_iff.mpr fun x => ?_
    have uc : UCAt ⊤ (back j) x := by
      unfold back
      split
      · exact (bk.nice.maps.speed_inv x).high.uc
      · exact (bk.raw.maps.speed_inv x).high.uc
    exact (uc 0 le_top).mono fun h => h.continuousAt
  refine (cont.mono fun h => continuous_iff_continuousAt.mpr h).and ?_
  unfold back align
  split
  · exact bk.nice.maps.right
  · exact bk.raw.maps.right

lemma label_cont [Cur] (c : Center) (a : ℝ) (U : X 2) : Continuous (c.label a U) := by
  have z : Continuous fun x : X 4 => x 1 / rimWidth := (continuous_apply 1).div_const _
  have t : Continuous fun x : X 4 => x 0 - a := (continuous_apply 0).sub continuous_const
  have y : Continuous fun x : X 4 => fun i => (x (screen i) - c.y i) / U i :=
    continuous_pi fun i => ((continuous_apply (screen i)).sub continuous_const).div_const _
  exact X.continuous_cons.comp (z.prodMk (X.continuous_cons.comp (t.prodMk y)))

lemma coordinate_props [Climate] (bk : Book) (j : Task) (c : ℋ Center) (s : ℋ ℝ) :
    Ev (Continuous (coord j c s) ∧ RightInverse (coord j c s) (event j c s)) := by
  evt [back_props bk j, S_pos j c s, rim_pos] with h p n
  have m := Mild.Center.labels c (lag j s) _ n.ne' p
  have cont := continuous_iff_continuousAt.mpr
    fun x => (uncom_reg Cyl.focus rates c.time x).continuousAt
  refine ⟨(label_cont ..).comp (cont.comp h.1), fun _ => ?_⟩
  simp only [event, coord, locate, comp_apply, m.2 _, com_uncom, h.2 _]

lemma raw_error (bk : Book) (j : Task) (p : ℋ (X 4)) :
    K.Negl (back j p - back .short p) := by
  change K.Negl (back j p - Ep.chartInvNiceOn tuned p)
  unfold back
  split
  · simp only [sub_self]
    dominance only
  have h : K.Negl (Ep.chartInvNiceOn tuned p - Ep.chartInv p) :=
    (bk.smooth.inv p).bound [] le_top
  vdom [h]

lemma locate_error (bk : Book) (j : Task) {c : ℋ Center} {p : ℋ (X 4)} {w t : ℋ ℝ}
    (r : Range w (c.d t)) (h : Ev (p 0 = t)) :
    K.Negl (locate j c p - locate .short c p) := by
  refine radial_negl (d := (c.d t)⁻¹) ?_ ?_ (x := back j p) (y := back .short p)
    (.all (by intro; rw [back_time, back_time])) ?_ (.all rfl) ?_
  · exact r.pos.mono fun p => inv_pos.mpr p
  · intro a
    dominance only [r.modt (-a), r.pos]
  · exact .of_pi fun i => (raw_error bk j p).apply i.succ
  · evt [h] with h
    simp only [locate, comp_apply, X.tail_sub, uncom, X.tail_cons, back_time, h, Mild.Center.d]
    funext i
    simp only [Pi.sub_apply, dil]
    price only

/-- The angular error allowance for close labels. -/
def allowance (j : Task) [Cur] (c : Center) (s t : ℝ) : ℝ :=
  if j.quick then c.d s ^ (0.1 : ℝ) else c.d t ^ (0.6 : ℝ)

/-- Closeness in wide coordinates, i.e. `Mild.Close` with the applicable allowance. -/
def Close (j : Task) [Cur] (c : Center) (s : ℝ) (x p : X 4) : Prop :=
  let wide := coord j c s p
  |wide 0 - x 0| ≤ 0.0001 ∧ wide 1 = x 1 ∧
    ∀ i, |wide (screen i) - x (screen i)| ≤ allowance j c s (x 1)

namespace Receipt

variable {j : Task} {o : Office .interior j} {v : ℋ Site} {q : ℋ Shape}
    {c : ℋ Center} {w s e : ℋ ℝ}

variable (h : Receipt o v q c w s e)
include h

lemma locate_eq (bk : Book) :
    Ev (∀ z, locate .short c (j.y v.a q z) = q.q z) := by
  evt [h.anchor, bk.nice.maps.left] with a left
  intro z
  simp only [locate, Task.y, Task.place, a, ite_eq_left h.tail, comp_apply]
  change uncom _ _ _ (Ep.chartInvNiceOn tuned _) = _
  rw [left _, uncom_com]

lemma dom {x : ℋ (X 4)} (hx : Ev (x ∈ q.target)) : Ev (x ∈ q.dom) :=
  (h.subset.and hx).mono fun ⟨s, x⟩ => s x

lemma depth : Ev (∀ x, j.gain v.a q x = c.d (lag j s + x 1)) := by
  evt [h.shift, h.anchor] with t a
  intro x
  rw [Task.gain, a, t, Task.d, ite_eq_left h.tail]
  rfl

variable {x : ℋ (X 4)}

lemma short_time (qk : j.quick) (hx : Ev (x ∈ q.target)) :
    Ev (|x 1| < 1) := by
  evt [h.target, hx] with tar hx
  rw [tar] at hx
  have a := hx.2.1
  simp only [times, lo, hi, ite_eq_left qk] at a
  exact abs_lt.mpr a

lemma short_d (qk : j.quick) (hx : Ev (x ∈ q.target)) :
    ordinary.Dom (c.d (lag j s + x 1)) (c.d s) :=
  d_comparable .wide c.time (by
    simp only [lag, ite_eq_left qk, add_sub_cancel_left]
    dominance only [h.short_time qk hx])

lemma allowance_le (hx : Ev (x ∈ q.target)) :
    Ev (allowance j c s (x 1) ≤ radius j w / 4) := by
  have r := h.range x (h.dom hx)
  unfold allowance radius
  split
  · dominance only [h.base.pos, h.base.tiny]
  next nq =>
    simp only [lag, ite_eq_right nq, zero_add] at r
    dominance only [r.pos, r.margin (r := 0.6) (by price), h.wp]

variable [Climate] [Ladder]

lemma allowance_of {y : ℋ ℝ} (hx : Ev (x ∈ q.target)) (i : Fin 2)
    (g : ordinary.Dom (S j c s i * y) (c.d (lag j s + x 1) ^ (0.67 : ℝ))) :
    Ev (|y| ≤ allowance j c s (x 1)) := by
  have r := h.range x (h.dom hx)
  unfold allowance
  split
  next qk =>
    simp only [S, ite_eq_left qk] at g
    dominance only [r.pos, g, h.short_d qk hx, h.base.pos, h.base.tiny, (h.base.scale i).2]
  next nq =>
    simp only [lag, S, ite_eq_right nq, zero_add, Pi.one_apply] at g r
    dominance only [r.pos, r.tiny, g]

/-- For either the host or the adjusted chart, labels match up to the
small longitudinal and even smaller angular allowances. -/
lemma match_labels (bk : Book)
    (hx : Ev (x ∈ q.target)) {z : ℋ (X 4)} (hz : Ev (z ∈ q.dom))
    (line : Ev (X.tail z = X.tail x)) (tiny : Tiny (z 0 - x 0)) :
    Ev (let p := j.y v.a q z
        p 0 = lag j s + x 1 ∧ Close j c s x p) := by
  let p : ℋ (X 4) := j.y v.a q z
  let l : ℋ (X 4) := locate j c p
  let wide : ℋ (X 4) := coord j c s p
  have r := h.range x (h.dom hx)
  have zx : Ev (z 1 = x 1) := line.mono fun e => congrFun e 0
  have t : Ev (p 0 = lag j s + x 1) := by
    evt [h.time, h.shift, zx, hz] with time shift zx hz
    exact (time _ hz).trans (by rw [shift, zx])
  have n : K.Negl (l - q.q z) :=
    (locate_error bk j r t).congr ((h.locate_eq bk).mono fun e => congrArg (l - ·) (e z))
  obtain ⟨_, done⟩ := h.done
  obtain ⟨u, a⟩ := done.close z hz
  unfold Close
  refine t.and (Ev.and ?_ (Ev.and ?_ (Ev.forall_finite.mpr fun i => ?_)))
  · change Ev (|wide 0 - x 0| ≤ 0.0001)
    simp only [Task.N, ite_eq_left h.kind.mild] at u
    have eq : Ev (wide 0 - x 0 =
        (l 1 - q.q z 1 + (q.q z 1 - rimWidth * z 0))/rimWidth + (z 0 - x 0)) := by
      evt [rim_pos] with rp
      change l 1 / rimWidth - x 0 = _
      price +ideal only [rp]
    have nj : K.Negl (l 1 - q.q z 1) := n.apply 1
    dominance only [eq, tiny, nj, u, rim_pos, rim_inv_tiny,
      show (0 : ℝ) < 0.0001 by price]
  · evt [t] with t
    change (locate j c p) 0 - lag j s = _
    rw [locate, comp_apply, time_uncom, back_time, t, add_sub_cancel_left]
  · refine h.allowance_of hx i (y := wide (screen i) - x (screen i)) ?_
    let err : ℋ (X 2) := yPart (q.q z) - (v.y + side j v q z)
    have ae : ordinary.Dom (err i) (c.d (lag j s + x 1) ^ (0.67 : ℝ)) := by
      have dt : Ev (j.d v.a (q.lag + z 1) = c.d (lag j s + x 1)) := by
        evt [h.anchor, h.shift, zx] with anchor shift zx
        rw [anchor, shift, zx, Task.d, ite_eq_left h.tail]; rfl
      change ordinary.Dom err _ at a
      have b : Ev (‖err i‖ ≤ ‖err‖) := .all (norm_le_pi_norm _ _)
      dominance only [a, dt, b, r.pos, d_pos j v.a (q.lag + z 1)]
    have eq : Ev (S j c s i * (wide (screen i) - x (screen i)) =
        (l - q.q z) (screen i) + err i) := by
      evt [h.center, line, S_pos j c s] with cen line pos
      have wl : wide (screen i) = (l (screen i) - c.y i) / S j c s i := by
        change c.label (lag j s) (S j c s) l (screen i) = _
        simp [Mild.Center.label, screen.eq_succ]
      rw [wl, mul_sub, mul_div_cancel₀ _ (pos i).ne']
      unfold err
      rw [cen, show yPart z = yPart x from congrArg X.tail line]
      simp only [yPart, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, screen.eq_succ, X.tail_apply]
      price only
    dominance only [eq, ae, n.apply (screen i), r.modt (-0.67), r.pos]

end Receipt

omit [Epoch] in
lemma k_ge (j : Task) : 25 ≤ j.k := by
  unfold Task.k; split <;> simp

/-- Exact domain and relation to the wide coordinates for either the
host or adjusted box. -/
structure Geometry (j : Task) [Cur] (c : Center) (w s e : ℝ) (b : Box) : Prop where
  valid : b.Valid
  dom : b.dom = rect 0.5 (radius j w) (times j s e)
  time : ∀ x ∈ b.dom, b.y x 0 = lag j s + x 1
  close : ∀ x ∈ b.dom, Close j c s x (b.y x)
  cover : MapsTo (event j c s) (rect 0.49 (radius j w / 2) (times j s e)) b.patch

lemma Geometry.size [Cur] {c : Center} {w s e : ℝ} {b : Box}
    (g : Geometry .short c w s e b) : Mild.Size c s b := by
  refine ⟨g.dom, g.time, g.close, ?_⟩
  rw [show (0.5 : ℝ) = radius .short w / 2 by change 0.5 = (1 : ℝ) / 2; price]
  exact g.cover

namespace Receipt

variable {j : Task} {o : Office .interior j} {v : ℋ Site} {q : ℋ Shape}
    {c : ℋ Center} {w s e : ℋ ℝ}
variable (h : Receipt o v q c w s e)
include h

lemma input' : Frame.Input K (o.pack v q) j.k := h.input

lemma shift_tiny (x : ℋ (X 4)) (hx : Ev (x ∈ q.target)) :
    Tiny ((o.move v q).shift x 0 - x 0) := by
  let P : ℋ Frame.Pack := o.pack v q
  have i : Frame.Input K P j.k := h.input'
  have n : K.g.Dom ((o.move v q).shift x - x) (P.d x ^ 2 * Real.sqrt P.ℓ) :=
    (h.near x hx).1
  have p : Ev (0 < P.ℓ) := i.base.mono fun b => b.pos.1
  have u : Ev (‖(o.move v q).shift x 0 - x 0‖ ≤ ‖(o.move v q).shift x - x‖) :=
    .all (norm_le_pi_norm ((o.move v q).shift x - x) 0)
  dominance only [u, n, i.r, i.margin, (i.gain x hx).1, p]

lemma taken :
    Ev (Taken .interior s Region.interior.host (o.deck v q).host ∧
      Taken .interior s Region.interior.actual (o.deck v q).act) := by
  evt [h.dummy, h.mark] with d m
  rw [← m]
  refine ⟨⟨rfl, rfl, fun _ _ => rfl⟩, ?_, rfl, fun _ _ => rfl⟩
  change (if v.dummy then _ else _) = _
  rw [d]
  rfl

variable [Climate] [Ladder]

lemma geometry (bk : Book) {b : ℋ Box} (z : ℋ (X 4 → X 4))
    (valid : Ev b.Valid) (dom : Ev (b.dom = q.target))
    (map : Ev (b.y = j.y v.a q ∘ z))
    (line : Ev (∀ x ∈ q.target, z x ∈ q.dom ∧ X.tail (z x) = X.tail x))
    (tiny : ∀ x : ℋ (X 4), Ev (x ∈ q.target) → Tiny (z x 0 - x 0)) :
    Ev (Geometry j c w s e b) := by
  have key : Ev (∀ x ∈ b.dom,
      let p := b.y x
      allowance j c s (x 1) ≤ radius j w / 4 ∧
      p 0 = lag j s + x 1 ∧ Close j c s x p) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun xd => ?_
    have hx : Ev (x ∈ q.target) := by
      evt [xd, dom] with xd d
      exact d ▸ xd
    have l := (line.and hx).mono fun ⟨a, p⟩ => a _ p
    obtain ⟨hz, lt⟩ := Ev.and_iff.mp l
    evt [map, h.allowance_le hx, h.match_labels bk hx hz lt (tiny x hx)] with mp le ok
    rw [mp]
    exact ⟨le, ok⟩
  evt [key, valid, dom, h.target, radius_pos (j := j) h.wp, coordinate_props bk j c s]
    with ok valid d target rp props
  have dm := d.trans target
  refine ⟨valid, dm, fun x hx => (ok x hx).2.1, fun x hx => (ok x hx).2.2, ?_⟩
  refine cover rp valid dm props.1 props.2 fun x hx => ?_
  obtain ⟨a, -, u, t, m⟩ := ok x hx
  exact ⟨u, t, fun i => (m i).trans a⟩

lemma host_geometry (bk : Book) : Ev (Geometry j c w s e (o.deck v q).host) := by
  refine h.geometry bk id ((h.input'.valid (k_ge j)).mono fun p => p.1)
    (.all rfl) (.all rfl) (h.subset.mono fun sub _ hx => ⟨sub hx, rfl⟩) ?_
  intro x _
  simp only [id_eq, sub_self]
  dominance only

lemma act_geometry (bk : Book) : Ev (Geometry j c w s e (o.deck v q).act) :=
  h.geometry bk (o.move v q).shift ((h.input'.valid (k_ge j)).mono fun p => p.2.1)
    (.all rfl) (.all rfl)
    (h.in_place.mono fun a x hx => ⟨a.inside x hx, a.line x hx⟩)
    h.shift_tiny

end Receipt
end MildArc

open scoped Topology
open Axial Rough ER

namespace MildArc

/-! ## Temporal and cone estimates in a wide corridor -/

section

open Mat

variable {B : Box} {x : X 4}

/-- Read the contravariant metric in the time slots two ways.
Clock agreement in a neighborhood is essential here. -/
lemma flux (valid : B.Valid) (hx : x ∈ B.dom)
    (ht : ∀ z ∈ B.dom, B.y z 0 = z 1) :
    B.depth x * CF.u 0 0 B x = -2 * B.L x 1 := by
  have clock : (fun z => B.y z 0) =ᶠ[𝓝 x] (fun z => z 1) :=
    eventually_of_mem (valid.open_dom.mem_nhds hx) ht
  have row : (B.J x).tp.mv (StableAttractors.axis _ 0) = StableAttractors.axis _ 1 := by
    funext i
    rw [mv_axis_apply]
    change pd i B.y x 0 = _
    rw [← pd_apply i ((valid.smooth_y x hx).diff le_top), pd_congr i clock]
    simpa only [pd_id, axis_apply, eq_comm] using
      pd_apply i (f := fun y => y) (x := x) differentiableAt_id 1
  have inv : (B.J x).inv.tp.mv (StableAttractors.axis _ 1) = StableAttractors.axis _ 0 := by
    rw [← row, tp_inv, inv_mv_mv]
    simpa using valid.det_J x hx
  calc
    _ = (B.metric x).inv 1 1 := by
      rw [Box.metric, inv_smul, inv_pull, _root_.inv_inv]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← bil_axis_axis (pull _ _), pull_bil, inv, bil_axis_axis]
      rfl
    _ = _ := by
      rw [Box.frame_entry valid hx, valid.D_t x hx, valid.E_t _ x hx, valid.E_t _ x hx]
      price only

/-- Cone dimensions in the optical chart. Since v is causal with v^t
nonnegative, its two null frame coefficients are nonnegative. The t
and U components thus control those coefficients, hence also both
screen coefficients; and the frame vectors all have small angular
components. Here A is an ordinary constant. -/
lemma calm (valid : B.Valid) (hx : x ∈ B.dom) {A d : ℝ}
    (large : 1 ≤ A) (ht : 0 < B.L x 1) (hU : A⁻¹ ≤ B.L x 0)
    (screen_small : ∀ i j,
      |B.fr j x (screen i)| * A ≤ d ^ (0.2 : ℝ) / 4) :
    Mild.Plaza.Calm B x d := by
  intro v causal pos
  obtain ⟨u, hu⟩ := mv_surjective
    (show (B.frame x).tp.det ≠ 0 by simpa using valid.det_fr x hx) v
  have comp (i) :
      B.D x i * u 0 + B.L x i * u 1 + B.E 0 x i * u 2 + B.E 1 x i * u 3 = v i := by
    rw [← hu, mv_apply, Fin.sum_univ_four]
    rfl
  have t : u 0 + B.L x 1 * u 1 = v 1 := by
    simpa only [valid.D_t x hx, valid.E_t _ x hx, zero_mul, one_mul, add_zero] using comp 1
  have U : B.L x 0 * u 1 = v 0 := by
    simpa only [valid.D_U x hx, valid.E_U _ x hx, zero_mul, zero_add, add_zero] using comp 0
  rw [← hu, ← pull_bil, Box.box_frame valid hx, Box.eta_bil] at causal

  obtain ⟨n, m⟩ : 0 ≤ u 0 ∧ 0 ≤ u 1 := by price only [causal, ht, pos.trans t.ge]
  have vp : 0 ≤ v 0 := by price only [U, hU, m, large]
  have size : u 0 + u 1 ≤ A * (v 1 + v 0) := by
    rw [mul_add]
    exact add_le_add (by price only [t, ht, n, m, large]) (by price +logs only [U, hU, m, large])
  have sum : ∑ j, u j ^ 2 ≤ (u 0 + u 1)^2 := by
    rw [Fin.sum_univ_four]
    linarith only [causal]
  have norm (j) : |u j| ≤ A * (v 1 + v 0) := by
    refine le_trans (le_of_sq_le_sq ?_ (add_nonneg n m)) size
    rw [sq_abs]
    exact (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ j)).trans sum
  refine ⟨vp, fun i => ?_⟩
  rw [← congrFun hu (screen i), mv_apply]
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (g := fun _ => d ^ (0.2 : ℝ) / 4 * (v 1 + v 0)) ?_).trans ?_)
  · intro j _
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (norm j) (abs_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (screen_small i j) (add_nonneg pos vp)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    apply le_of_eq
    ring

end

variable [Epoch]

def plaza [Cur] (o : Office .interior .wide) (v : Site) (q : Shape) : Mild.Plaza where
  B := (o.deck v q).act
  r := Frame.radius (o.pack v q)

namespace Receipt

variable {v : ℋ Site} {q : ℋ Shape} {c : ℋ Center} {w s e : ℋ ℝ} {x : ℋ (X 4)}

section

variable {j : Task} {o : Office .interior j}
    (h : Receipt o v q c w s e)
include h

lemma charted : Charted .interior j v.a q o.B (o.panel v q) :=
  h.valid.ambient.chart _ _ _ _ _ _ h.toFits

lemma mild_pack (hx : Ev (x ∈ q.target)) :
    Frame.Mild ordinary (o.pack v q) x := by
  have m := (h.charted.base x (h.dom hx)).2
  rw [show j.gauge = ordinary by rcases h.kind with rfl | rfl <;> rfl] at m
  exact { m with }

lemma act_frame (hx : Ev (x ∈ q.target)) (i k : Fin 4) :
    ordinary.Dom ((o.deck v q).act.fr i x k) (Frame.unit (o.pack v q) k x) := by
  let P : ℋ Frame.Pack := o.pack v q
  have b : Frame.Input K P j.k := h.input'
  change ordinary.Dom ((Frame.deck P).act.fr i x k) (Frame.unit P k x)
  have host := Frame.mild_frame b.base hx (h.mild_pack hx) i k
  have pert := (b.frame (k_ge j) hx i k).2.2
  have p : Ev (0 < P.ℓ) := b.base.mono fun a => a.pos.1
  dominance only [p, host, pert, b.r, b.margin, (b.gain x hx).1]

end

section

lemma large [Ladder] : 1 ≤ Mild.A := by unfold Mild.A; price

/-- The depth floor supplies the (coarse) lower bound also in this
time slot, since u00 stays bounded away from zero. -/
lemma temporal [Climate] [Ladder] {B : ℋ Box} {d : ℋ ℝ}
    (valid : Ev B.Valid) (hx : Ev (x ∈ B.dom))
    (r : Range w d)
    (dep : Ev (B.depth x = rimWidth * d))
    (time : Ev (∀ z ∈ B.dom, B.y z 0 = z 1))
    (u : Ev (CF.u 0 0 B x ≤ -Mild.A⁻¹)) :
    Ev (Mild.cost⁻¹ ≤ B.L x 1) := by
  have b : Ev (Mild.cost⁻¹ ≤ rimWidth * d * Mild.A⁻¹ / 2) := by
    unfold Mild.cost
    have f := r.floor
    unfold Mild.threshold at f
    have a : 0 < Mild.A := zero_lt_one.trans_le large
    dominance only [a, f, r.pos, Climate.rim_large 1, rim_pos]
  evt [valid, hx, dep, time, u, b] with valid hx dep time u b
  rw [← dep] at b
  refine b.trans ?_
  linarith only [flux valid hx time, mul_le_mul_of_nonneg_left u (valid.depth_pos x hx).le]

variable [Climate] [Ladder]
variable {o : Office .interior .wide}
    (h : Receipt o v q c w s e)
include h

omit [Climate] [Ladder] in
lemma range_wide (hx : Ev (x ∈ q.target)) : Range w (c.d (x 1)) := by
  have r : Range w (c.d (0 + x 1)) := h.range x (h.dom hx)
  simpa only [zero_add] using r

lemma screen_small (hx : Ev (x ∈ q.target)) (i : Fin 2) (k : Fin 4) :
    Ev (|(o.deck v q).act.fr k x (screen i)| * Mild.A ≤
      c.d (x 1) ^ (0.2 : ℝ) / 4) := by
  have r := h.range_wide hx
  have unit : Ev (Frame.unit (o.pack v q) (screen i) x = c.T (x 1) i) := by
    evt [h.anchor, h.shift] with a l
    simp only [Frame.unit, screen.eq_succ, X.cons_succ]
    change Task.wide.ti v.a (q.lag + x 1) i = _
    change q.lag = 0 at l
    rw [a, l, zero_add]
    rfl
  dominance only [r.pos, r.tiny, (r.scale i).1, h.act_frame hx k (screen i), unit]

/-- The long through-ribbon output is a good plaza. -/
lemma long (bk : Book) (ps : List Rough.Probe) (budget : Budget ps o.B) :
    Mild.Plaza.Good ps w c s e (plaza o v q) := by
  refine ⟨?_, h.coarse rfl⟩
  let B : ℋ Box := (o.deck v q).act
  have g : Ev (Geometry .wide c w s e B) := h.act_geometry bk
  have valid : Ev B.Valid := g.mono fun g => g.valid
  have t : Ev (∀ x ∈ B.dom, B.y x 0 = x 1) :=
    g.mono fun g x hx => (g.time x hx).trans (zero_add _)
  have key : Ev (∀ x ∈ B.dom,
      LowAt ps B (Frame.radius (o.pack v q)) Mild.A x ∧
      Mild.cost⁻¹ ≤ B.L x 1 ∧ Mild.Plaza.Calm B x (c.d (x 1))) := by
    refine Ev.forall_iff.mpr fun x => Ev.imp_iff.mpr fun hx => ?_
    have xd := h.dom hx
    have low : Ev (LowAt ps B (Frame.radius (o.pack v q)) Mild.A x) := by
      obtain ⟨_, done⟩ := h.done
      exact budget v.a q (o.pack v q) h.toFits h.input'
        (.all rfl) (.all ⟨rfl, rfl⟩) x hx xd (done.settled x xd rfl)
    have d : Ev (B.depth x = rimWidth * c.d (x 1)) := by
      evt [h.depth] with dep
      change rimWidth * Task.wide.gain v.a q x = _
      rw [dep, show lag .wide s = 0 by rfl, zero_add]
    have u := temporal valid hx (h.range_wide hx) d t (low.mono fun l => l.inv00)

    have small : Ev (∀ i k, |B.fr k x (screen i)| * Mild.A ≤ c.d (x 1) ^ (0.2 : ℝ) / 4) :=
      Ev.forall_finite.mpr fun i => Ev.forall_finite.mpr (h.screen_small hx i)
    evt [low, valid, hx, u, small] with low valid hx u small
    have p : 0 < Mild.cost⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos H.pos _)
    exact ⟨low, u, calm valid hx large (p.trans_le u) low.L small⟩
  evt [g, h.taken, t, key] with g taken t k
  exact ⟨g.valid, taken.2, g.dom, t, g.close, g.cover, fun x hx => (k x hx).2.2,
    fun x hx => (k x hx).2.1, fun x hx => (k x hx).1⟩

end

end Receipt

/-! ## Wide short-box bounds -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mild symbol (two tiers) at a point. -/
def Gentle (x : ℋ (X 4)) (f : ℋ (X 4 → E)) : Prop :=
  ordinary.Sym 4 f x 1 1 tang ∧
  K.g.Sym ⊤ f x (fun _ => Mild.loss) 1

variable {x : ℋ (X 4)}

namespace Gentle

lemma inv {f : ℋ (X 4 → ℝ)} (h : Gentle x f)
    (p : ordinary.Dom (1 : ℋ ℝ) (f x)) : Gentle x (fun z => (f z)⁻¹) := by
  have n := p.ne_of_ne (.all one_ne_zero)
  have d : ordinary.Dom (1 : ℋ ℝ) ‖f x‖ := by dominance only [p]
  constructor
  · simpa only [inv_one] using h.1.inv d n
  · simpa only [inv_one] using h.2.inv d.of_ordinary n

variable {f : ℋ (X 4 → Mat 4)}

lemma minv (h : Gentle x f)
    (p : ordinary.Dom (1 : ℋ ℝ) (f x).det) : Gentle x (fun z => (f z).inv) := by
  have n := p.ne_of_ne (.all one_ne_zero)
  have d : ordinary.Dom (f x).det⁻¹ 1 := by dominance only [p]
  have i : ordinary.Dom (f x).inv 1 := by simpa using h.1.val.mat_inv d
  exact ⟨h.1.mat_inv n i, h.2.mat_inv n i.of_ordinary⟩

end Gentle

def Balanced (x : ℋ (X 4)) (f : ℋ (X 4 → Mat 4)) : Prop :=
  Gentle x f ∧ Gentle x (fun z => (f z).inv)

lemma Balanced.product {f g h : ℋ (X 4 → Mat 4)}
    (a : Balanced x f) (b : Balanced x g)
    (m : Ev (∀ᶠ z in 𝓝 x, h z = (f z).mm (g z))) : Balanced x h := by
  have n : Ev (∀ᶠ z in 𝓝 x, (h z).inv = (g z).inv.mm (f z).inv) :=
    m.mono fun hm => hm.mono fun z e => by rw [e, Mat.inv_mm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [one_mul] using (a.1.1.mm b.1.1).congr m
  · simpa only [one_mul] using (a.1.2.mm b.1.2).congr m
  · simpa only [one_mul] using (b.2.1.mm a.2.1).congr (g := fun z => (h z).inv) n
  · simpa only [one_mul] using (b.2.2.mm a.2.2).congr (g := fun z => (h z).inv) n

end

/-! ### Converting the wide Jacobian

The chart and inverse chart cancel exactly; the comoving labels on
the host are (solely) an affine map of the straight optical chart in
outer coordinates. The Jacobian therefore factors as a fixed smooth
function of relative time (permute two rows and rescale angular
rows) times the dimensionless Jacobian.
-/

def swap := Equiv.swap (0 : Fin 4) 1

def growth : X 4 := X.cons 0 (X.cons 0 (fun i => rates.κ * (0.5 - αs rates i)))

def twist (t : ℝ) : Mat 4 :=
  fun i k => if swap i = k then Real.exp (growth i * t) else 0

omit [Epoch] in
lemma swap_tail (i : Fin 2) : swap i.succ.succ = i.succ.succ := by fin_cases i <;> rfl

lemma twist_mm (t : ℝ) (b : Mat 4) (i k) :
    (twist t).mm b i k = Real.exp (growth i * t) * b (swap i) k := by
  simp [Mat.mm, twist, ite_mul]

lemma twist_inv (t : ℝ) : (twist t).inv = twist (-t) := by
  apply Mat.inv_eq_right_inv
  funext i k
  have g : growth (swap i) = growth i := by fin_cases i <;> rfl
  have s : swap (swap i) = i := by fin_cases i <;> rfl
  simp [twist_mm, twist, Mat.one, s, g, mul_ite, ← Real.exp_add]

lemma twist_diff (t : ℝ) : CAt ⊤ twist t := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => ?_
  unfold twist
  split
  · exact (contDiffAt_const.mul contDiffAt_id).exp
  · exact contDiffAt_const

lemma twist_bounds {x : ℋ (X 4)} (t : Ev (|x 1| < 1))
    (cost : K.g.Dom (1 : ℋ ℝ) Mild.loss) :
    Balanced x (fun z => twist (z 1)) := by
  have safe : ordinary.Safe (Icc (-1) 1) (x 1) :=
    .of_compact isCompact_Icc (t.mono fun p => abs_le.mp p.le)
  have g {f : ℝ → Mat 4} (hf : COn ⊤ f (Icc (-1) 1)) :
      Gentle x (fun z => f (z 1)) := by
    have time : ordinary.Drift ⊤ (fun z => z 1) x 1 1 := Drift.id.apply 1
    have s := time.smooth hf safe
    exact ⟨(s.lower le_top).mask le_top, s.of_ordinary.cost fun _ => cost⟩
  refine ⟨g (fun t _ => twist_diff t), ?_⟩
  simp only [twist_inv]
  exact g (f := fun t => twist (-t)) (fun t _ => ContDiffAt.comp t (twist_diff _) contDiffAt_id.neg)

/-! The factorization itself. -/

lemma scales_eq [Cur] (a : ℝ) (q : Shape) (x : X 4) :
    Task.short.scales a q x = 1 := by funext i; fin_cases i <;> rfl

lemma label [Cur] (c : Center) (s : ℝ) (p : X 4) (i) :
    c.label s (c.T s) p i = (p (swap i) - X.cons 0 (X.cons s c.y) i)
      / Task.short.V c.time s (swap i) := by
  revert i
  refine Fin.cases ?_ (Fin.cases (div_one _).symm ?_)
  · rw [show X.cons 0 (X.cons s c.y) 0 = 0 by rfl, sub_zero]
    rfl
  · intro j
    simp only [Mild.Center.label, Task.V, swap_tail, X.cons_succ, screen.eq_succ]
    rfl

lemma ratio [Cur] (c : Center) (s t : ℝ) (i) :
    Task.short.V c.time (s+t) (swap i) =
      Task.short.V c.time s (swap i) * Real.exp (growth i * t) := by
  have zero (r : ℝ) : r = r * Real.exp (0 * t) := by simp
  revert i
  refine Fin.cases (zero rimWidth) (Fin.cases (zero 1) ?_)
  intro j
  simp only [swap_tail, Task.V, growth, X.cons_succ]
  change c.T (s+t) j = c.T s j * _
  simp only [Mild.Center.T, Mild.Center.d, depth, ← Real.exp_mul]
  rw [mul_assoc (Real.sqrt rimWidth), ← Real.exp_add]
  congr 2
  price only

lemma factor [Cur] (c : Center) (s : ℝ) (q : Shape) (z : X 4)
    (hq : DifferentiableAt ℝ q.q z)
    (ht : q.q z 0 = s + z 1) :
    jac (c.label s (c.T s) ∘ q.q) z =
      (twist (z 1)).mm (Task.short.basis c.time q z) := by
  have diff := differentiableAt_pi.mp hq
  have dl : DifferentiableAt ℝ (c.label s (c.T s) ∘ q.q) z := by
    refine differentiableAt_pi.mpr fun i => ?_
    simp only [comp_apply, label, div_eq_mul_inv]
    exact ((diff _).sub_const _).mul_const _
  funext i k
  rw [twist_mm, Task.basis, scales_eq, Pi.one_apply, mul_one, ht, ratio]
  rw [mul_comm (Task.short.V ..), div_mul_eq_div_div_swap,
    mul_div_cancel₀ _ (Real.exp_pos _).ne']
  change pd k (c.label s (c.T s) ∘ q.q) z i = pd k q.q z (swap i) / _
  simp only [← pd_apply k dl, comp_apply, label, ← pd_apply k hq]
  simp only [pd, div_eq_mul_inv, fderiv_mul_const ((diff _).sub_const _), fderiv_sub_const]
  exact mul_comm ..

namespace Receipt

variable {v : ℋ Site} {q : ℋ Shape} {c : ℋ Center} {w s e : ℋ ℝ} {x : ℋ (X 4)}
    {o : Office .interior .short}
    (h : Receipt o v q c w s e)
include h

lemma basis (hx : Ev (x ∈ q.target)) : Balanced x (Task.short.basis v.a q) := by
  have b := h.toFits.builds x (h.dom hx)
  have low := (b.low.lower (l := 4) (by decide))
  simp only [Task.uc, scales_eq, inv_one] at low
  change ordinary.Sym _ _ _ _ _ _ at low
  have hi := b.basis .sharp
  have full : o.B.full = true := h.valid.full
  rw [Ledger.order, ite_eq_left (Or.inl full)] at hi
  simp only [Pi.one_apply, mul_one] at hi

  let a : ℋ ℝ := o.B.loss .sharp 500
  change K.g.Sym ⊤ (Task.short.basis v.a q) x (fun _ => a) a at hi
  have budget : K.g.Dom (o.B.loss .sharp 1200 ^ (10^50 : ℝ)) Mild.loss :=
    h.valid.budget
  have p : K.g.Dom a (o.B.loss .sharp 1200) := o.B.growth _ (by decide)
  have costs : K.g.Dom a Mild.loss ∧ K.g.Dom (a*a) (1 * Mild.loss) := by
    have r : Ev (0 < o.B.loss .sharp 1200) :=
      (h.valid.large .sharp 1200).1.mono fun b => zero_lt_one.trans_le b
    constructor <;> dominance only [budget, p, r, (h.valid.large .sharp 1200).1]
  have g : Gentle x (Task.short.basis v.a q) :=
    ⟨low, (hi.drift.reprice (fun _ => costs.1) (fun _ => costs.2)).sym low.val.of_ordinary⟩
  exact ⟨g, g.minv b.tight⟩

lemma jac (bk : Book) (hx : Ev (x ∈ q.target)) :
    Balanced x (Mild.wideJac c s (o.deck v q).host) := by
  have ge : Ev (1 ≤ Mild.loss) := h.valid.loss_ge
  refine (twist_bounds (h.short_time rfl hx) (by dominance only [ge])).product (h.basis hx) ?_
  evt [h.shape, h.locate_eq bk, h.anchor, h.shift, h.dom hx] with shape loc a l xd
  apply eventually_of_mem (shape.open_dom.mem_nhds xd)
  intro z hz
  have e : c.coord s ∘ (o.deck v q).host.y = c.label s (c.T s) ∘ q.q :=
    funext fun p => congrArg (c.label s (c.T s)) (loc p)
  rw [Mild.wideJac, e, a]
  refine factor _ _ _ _ ((shape.smooth z hz).diff le_top) ?_
  rw [shape.clock z hz (by decide), l]
  rfl

/-! ### Collecting the short bounds -/

lemma fields (k : List (Fin 4)) (hk : k.length ≤ 2) (hx : Ev (x ∈ q.target)) :
    let B : ℋ Box := (o.deck v q).host
    Gentle x (pds k B.g ∘ B.y) ∧ Gentle x (pds k B.a ∘ B.y) :=
  let p := h.charted.fields rfl k hk
  ⟨p.1 x (h.dom hx), p.2 x (h.dom hx)⟩

lemma inverse_est (hx : Ev (x ∈ q.target)) :
    let B : ℋ Box := (o.deck v q).host
    Gentle x (fun y => (tensor B.g (B.y y)).inv) ∧
    Gentle x (fun y => ((tensor B.g (B.y y)).inv 0 0)⁻¹) := by
  intro B
  have g : Gentle x (B.g ∘ B.y) := (h.fields [] (by simp) hx).1
  have t : Gentle x (fun y => tensor B.g (B.y y)) :=
    ⟨.pi fun i => .pi fun j => g.1.apply s(i, j), .pi fun i => .pi fun j => g.2.apply s(i, j)⟩
  have inv := t.minv (h.mild_pack hx).gdet
  refine ⟨inv, Gentle.inv ?_ (h.mild_pack hx).inv00⟩
  exact ⟨(inv.1.apply 0).apply 0, (inv.2.apply 0).apply 0⟩

lemma table : Table K (o.deck v q) Mild.loss Mild.price :=
  (h.short rfl).table

omit h in
/-- Combine estimates on the host's domain using agreement with the actual domain.
Working abstractly avoids a very slow kernel comparison of concrete host/actual charts. -/
lemma mildly {d : ℋ Deck} (tab : Table K d Mild.loss Mild.price)
    {f : ℋ (X 4 → ℝ)} {z : ℋ ℝ}
    (lo : ∀ x : ℋ (X 4), Ev (x ∈ d.dom) → ordinary.Sym 4 f x 1 z tang)
    (hi : Slow K d Mild.loss 1 f) :
    Mild.Mildly d.host f z := by
  intro x hx
  have xd : Ev (x ∈ d.dom) := by
    evt [tab.valid, hx] with a b
    rwa [← a.same]
  exact ⟨lo x xd, hi x xd⟩

lemma wide (bk : Book) : Mild.Wide c s (o.deck v q).host := by
  let P : ℋ Frame.Pack := o.pack v q
  have base : Ev (Frame.Base P) := h.input'.base
  have scale : Ev (P.T = 1) := .all rfl
  have shifts (x : ℋ (X 4)) (hx : Ev (x ∈ P.dom)) (i : Fin 4) (hi : i ≠ 1) :
      ordinary.Sym 4 (Frame.m P P.host 0 i) x 1 (c.d s ^ (0.1 : ℝ)) tang := by
    obtain ⟨_, done⟩ := h.done
    have xd := h.dom hx
    refine (h.charted.shift rfl x xd (done.steep x xd rfl) i hi).mono ?_
    refine Dom.of_le ?_
    evt [h.anchor, h.shift] with a l
    rw [a, l]
    exact le_rfl
  have low := fun x hx =>
    Frame.mild_shift base scale hx (h.mild_pack hx) (c.d s ^ (0.1 : ℝ))
      (shifts x hx 0 (by decide))
      (fun i => shifts x hx (screen i) (screen.ne_one i))
  have tab := h.table
  refine
    { jac := fun x hx => (h.jac bk hx).1
      jac_inv := fun x hx => (h.jac bk hx).2
      lapse := mildly tab (fun x hx => (low x hx).1) tab.lapse.slow
      lapse_inv := ?_
      gamma := fun i j => mildly tab (fun x hx => (low x hx).2.2.1 i j) (tab.gamma i j).slow
      ell := Frame.mild_ell base scale (fun _ => h.mild_pack)
      shift := fun i => mildly tab (fun x hx => (low x hx).2.2.2.1 i) (tab.shift i).slow
      v := mildly tab (fun x hx => (low x hx).2.2.2.2) tab.v.slow
      g := fun k hk _ hx => (h.fields k hk hx).1
      a := fun k hk _ hx => (h.fields k hk hx).2
      inv := fun _ hx => (h.inverse_est hx).1
      inv00 := fun _ hx => (h.inverse_est hx).2 }
  refine mildly tab (fun x hx => (low x hx).2.1) ?_
  exact fun x hx =>
    (tab.lapse_inv.slow x hx).congr (.all (Eventually.of_forall fun _ => inv_inv _))

lemma crossing [Climate] [Ladder] (bk : Book) : Mild.Short c s (o.deck v q) where
  toTable := h.table
  toFast := h.fast
  host := h.taken.mono fun p => p.1
  act := h.taken.mono fun p => p.2
  size_host := (h.host_geometry bk).mono fun g => g.size
  size_act := (h.act_geometry bk).mono fun g => g.size
  wide := h.wide bk
  depth := h.depth.mono fun d x _ =>
    let e := congrArg (rimWidth * ·) (d x)
    ⟨e, e⟩
  registered := (Mild.registered_iff _).mpr (h.transfer rfl rfl h.dummy)
  empty := h.empty rfl

end Receipt

/-! ## Assembly for mild sectors -/

/-- Collect both outputs (short crossings and long plazas). -/
public theorem sectors [Climate] [Ladder] (k : rates.κ = Ep.κ) (bk : Ep.UncutBook tuned)
    {W : Writer} (hw : W.OK) (op : Openings) (ps : List Probe)
    (budgets : ∀ b : Bill, Paid .interior .wide b.book → Budget ps b.book) :
    ∃ η w short long, Mild.Both ps η w short long := by
  obtain ⟨ζ, w, h, sites⟩ := op.sector
  obtain ⟨o, ov, v, short⟩ := sites .short (.inl rfl)
  obtain ⟨p, py, y, long⟩ := sites .wide (.inr rfl)
  refine ⟨ζ^2, w,
    (fun c s => o.deck (v c) (shape W .short (v c) c w s s)),
    (fun c s e => plaza p (y c) (shape W .wide (y c) c w s e)),
    ?_, ⟨?_, h.width.1⟩, ?_, ?_, ?_⟩
  · refine (h.pos.2.mono fun p => pow_pos p _).and (h.width.2.and ?_)
    dominance only [deep_tiny h.deep, h.width.2, cv_zero_iff.mp (h.deep 1000)]
  · dominance only [h.pos.1]
  · dominance only [cv_zero_iff.mp h.small]
  · intro c s query
    obtain ⟨ok, left⟩ := Ev.and_iff.mp query
    have plan : Plan o (v c) c ζ w s s := ⟨h, short c ok, ov, .inl rfl, left, left, .all le_rfl⟩
    exact (plan.receipt k hw).crossing bk
  · intro c s e query
    simp only [Ev.and_iff] at query
    obtain ⟨ok, left, right, le⟩ := query
    have plan : Plan p (y c) c ζ w s e := ⟨h, long c ok, py, .inr rfl, left, right, le⟩
    exact (plan.receipt k hw).long bk ps (budgets p.toBill py.toPaid)

end MildArc

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Front.Milieu.Finish
