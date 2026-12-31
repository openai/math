module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.SeamHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Fleet
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Setting the sizes and constructing the trial metric

PRS I.D (paired cap solver). Starting from a `Run` and a required depth,
pick the frame parameters: the deck in the fitted coordinate, the shear
coefficient, a small exponent, the stationary input arcs. We also check some
properties of the stations, including continuity through the moving horizon
along the path in low norms, and stronger regularity at both endpoints.

A `Boat` will be a frame with the desired sizing and with a seam harness.

Then, from path inputs, the trial metric with horizon fitted:

* `Cord`: one side's input, including its port (seam traces). Defines
  an extended trial metric and associated drift.
* `Cord.Ready`: ordinary bounds and continuity for the trial.
  `Cord.Flows` will give more properties after the gas transform.
* `Stern.cord` is from a path, `Stern.camp` specifically at a still path.
  Here we identify the metric at still paths; the secant estimates and
  passage to gas come later.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff FastInstances

open scoped RealArith

open Ultra

open Sphere Pace Sphere.Adia Finish
open scoped FastInstances.Normed Swift

/-- Selector range. -/
abbrev span : Set ℝ := Icc (-1) 1

lemma first_span : -1 ∈ span := ⟨le_rfl, by norm_num⟩
lemma last_span : 1 ∈ span := ⟨by norm_num, le_rfl⟩

namespace Shore
variable (s : Shore)

lemma half : 1 / 2 < s.h := lt_of_eq_of_lt (by norm_num) s.h_gt

def x (y : ℝ) : ℝ := 1 + y / s.h

lemma y_x (t) : s.y (s.x t) = t := by
  rw [y, x, add_sub_cancel_left, mul_div_cancel₀ _ s.h_pos.ne']

lemma x_y (t) : s.x (s.y t) = t := by
  rw [x, y, mul_div_cancel_left₀ _ s.h_pos.ne', add_sub_cancel]

lemma open_chart : IsOpen s.chart := isOpen_Iio

lemma dy (t) : HasDerivAt s.y s.h t := by
  simpa only [mul_one] using! ((hasDerivAt_id' t).sub_const 1).const_mul s.h

lemma continuous_y : Continuous s.y :=
  continuous_iff_continuousAt.2 fun t => (s.dy t).continuousAt

lemma dx (t) : HasDerivAt s.x (1 / s.h) t :=
  ((hasDerivAt_id' t).div_const s.h).const_add _

lemma continuous_x : Continuous s.x :=
  continuous_iff_continuousAt.2 fun t => (s.dx t).continuousAt

variable {t : ℝ}

lemma k_two (ht : t ∈ s.chart) : ContDiffAt ℝ 2 s.r.k t := by
  -- Sometimes use an intermediate have like this to ease unification
  -- (no expected type, then the conclusion is definitionally equal).
  have h := (s.valid.k_two _ _ (s.y_dom ht)).comp t (contDiffAt_id.add contDiffAt_const)
  exact h

lemma dk_one (ht : t ∈ s.chart) : ContDiffAt ℝ 1 (deriv s.r.k) t :=
  (s.k_two ht).derivWithin (by decide)

lemma q_upper (ht : t ∈ s.chart) : s.r.q t < 20 := by
  rcases le_total (-3.5) (t+s.m) with h | h
  · exact (s.valid.q_bound _ _ (le_trans (by norm_num) h) (s.y_dom ht)).2
  exact (s.q_deep h).trans (by norm_num)

/-- Stationary bulk unknown in fitted coordinates. -/
def χ (x : ℝ) : ℝ := s.h * deriv s.r.k (s.y x)

lemma pulse_f (ht : t ∈ s.chart) (r z : ℝ) : s.r.pulse.f (r, t) z = s.r.f t z := by
  rw [Pulse.f]
  split_ifs with hz
  · change z^2 * (s.r.f t (√(z^2)) / (√(z^2))^2) = _
    rw [Real.sqrt_sq hz.le, mul_div_cancel₀ _ (pow_ne_zero _ hz.ne')]
  · exact (not_ne_iff.mp (fun h => hz ((s.frozen ht).support z h).1)).symm

lemma support (ht : t ∈ s.chart) (r) : s.r.pulse.Support (10000^2) (r, t) := by
  intro u hu
  have hz := (s.frozen ht).support (√u) (left_ne_zero_of_mul hu)
  have hp : 0 < u := Real.sqrt_pos.mp hz.1
  exact ⟨hp, (Real.sqrt_lt hp.le (by norm_num : (0:ℝ) ≤ 10000)).mp hz.2⟩

lemma f_empty (hv : ¬ s.p.Live) (ht : t ∈ s.chart) (z) : s.r.f t z = 0 := by
  rw [f, ((s.valid.vacuum hv s.i).2.2 _ (s.y_dom ht)).f, mul_zero]

/-! ## Endpoint regularity -/

/-- Needed for early or late endpoints, including exponential comparisons. -/
structure Strong (n : ℕ) : Prop where
  regular : ∀ r, ∀ y ∈ s.chart, s.r.pulse.Regular n (r, y)
  f : ∀ y ∈ s.chart, ∀ z, ContDiffAt ℝ n (Function.uncurry s.r.f) (y, z)

private theorem mkStrong {n : ℕ}
    (hq : ∀ y ∈ s.chart, ContDiffAt ℝ n s.r.q y)
    (hk : ∀ y ∈ s.chart, ContDiffAt ℝ n s.r.k y)
    (hR : ∀ y ∈ s.chart, ContDiffAt ℝ n s.r.R y)
    (hl : ∀ y ∈ s.chart, ContDiffAt ℝ n s.r.l y)
    (hg : ∀ r, ∀ y ∈ s.chart, ∀ u, ContDiffAt ℝ n s.r.pulse.gas ((r, y), u))
    (hf : ∀ y ∈ s.chart, ∀ z, ContDiffAt ℝ n (Function.uncurry s.r.f) (y, z)) :
    s.Strong n where
  f := hf
  regular r y hy := by
    have h : ContDiffAt ℝ n Prod.snd (r, y) := contDiffAt_snd
    have q := (hq _ hy).comp _ h
    have k := (hk _ hy).comp _ h
    have R := (hR _ hy).comp _ h
    have l := (hl _ hy).comp _ h
    have P := (contDiffAt_const (c := (1:ℝ))).sub (q.mul l)
    refine ⟨⟨q, k, R, hg _ _ hy, ⟨10000^2, ?_⟩⟩, l, P⟩
    filter_upwards [continuousAt_snd (s.open_chart.mem_nhds hy)] with p hp
    exact s.support hp p.1

theorem strong_vacuum (hv : ¬ s.p.Live) (n : ℕ) : s.Strong n := by
  have hc y hy := (s.valid.vacuum hv s.i).2.2 _ (s.y_dom (t := y) hy)
  have d (y : ℝ) : ContDiffAt ℝ n (fun y => y+s.m) y :=
    contDiffAt_id.add contDiffAt_const
  have ne y (hy : y ∈ s.chart) : y+s.m ≠ 0 := by
    have h := (s.orig hy).R_pos
    rw [(hc y hy).R] at h
    exact (neg_pos.mp h).ne
  apply s.mkStrong
  · intro y hy
    have cd : ContDiffAt ℝ n (fun y => -((y+s.m)^2 + 2*(y+s.m))/2) y :=
      (((d y).pow _).add (contDiffAt_const.mul (d y))).neg.div_const _
    apply cd.congr_of_eventuallyEq
    filter_upwards [s.open_chart.mem_nhds hy] with t ht
    exact (hc t ht).q
  · intro y hy
    apply ((d y).add (contDiffAt_const (c := (1:ℝ)))).congr_of_eventuallyEq
    filter_upwards [s.open_chart.mem_nhds hy] with t ht
    exact (hc t ht).k
  · intro y hy
    apply ((d y).neg.div_const s.o).congr_of_eventuallyEq
    filter_upwards [s.open_chart.mem_nhds hy] with t ht
    rw [R, (hc t ht).R]
  · intro y hy
    apply ((contDiffAt_const (c := (-1:ℝ))).div (d y) (ne y hy)).congr_of_eventuallyEq
    filter_upwards [s.open_chart.mem_nhds hy] with t ht
    exact (hc t ht).l
  · intro r y hy u
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.snd (s.open_chart.mem_nhds hy)] with p hp
    exact div_eq_zero_iff.mpr (.inl (s.f_empty hv hp _))
  · intro y hy z
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst (s.open_chart.mem_nhds hy)] with p hp
    exact s.f_empty hv hp _

theorem strong_small {n : ℕ} (hn : 2 ≤ n) (hs : s.p.Small s.i n) : s.Strong n := by
  have c y hy := s.valid.smooth.high _ _ _ hs (s.y_dom (t := y) hy)
  have e (y : ℝ) : ContDiffAt ℝ n (fun y => ((0:ℝ), y+s.m)) y :=
    contDiffAt_const.prodMk (contDiffAt_id.add contDiffAt_const)
  apply s.mkStrong
  · intro y hy
    have h := (c _ hy).q.comp y (e y)
    exact h
  · intro y hy
    have h := (c _ hy).k.comp y (e y)
    exact h
  · intro y hy
    have h := ((c _ hy).R.comp y (e y)).div_const s.o
    exact h
  · intro y hy
    have h := (c _ hy).l.comp y (e y)
    exact h
  · intro r y hy u
    have d : ContDiffAt ℝ n (fun p => ((0:ℝ), p.1.2+s.m, p.2)) ((r, y), u) :=
      contDiffAt_const.prodMk ((contDiffAt_fst.snd.add contDiffAt_const).prodMk contDiffAt_snd)
    have h := ((c _ hy).rad _ hn u).comp ((r, y), u) d
    have eqn : s.r.pulse.gas = fun p =>
        s.o * ((s.p.rad s.i).f (p.1.2+s.m) (√p.2) / (√p.2)^2) := by
      ext; rw [← mul_div_assoc]; rfl
    rw [eqn]
    exact contDiffAt_const.mul h
  · intro y hy z
    have d : ContDiffAt ℝ n (fun p => ((0:ℝ), p.1+s.m, p.2)) (y, z) :=
      contDiffAt_const.prodMk ((contDiffAt_fst.add contDiffAt_const).prodMk contDiffAt_snd)
    have h := (contDiffAt_const (c := s.o)).mul (((c _ hy).f z).comp (y, z) d)
    exact h

end Shore

namespace Run
variable (R : Run) (i : Bool) {a : ℝ}

theorem endpoint (ha : a = -1 ∨ a = 1) : (R.shore i a).Strong (R.n+2) := by
  have halt : R.ξ a = 0 ∨ R.ξ a = R.T := by
    rcases ha with rfl | rfl
    · rw [R.trip.early _ (by norm_num)]; split; exact Or.inr rfl; exact Or.inl rfl
    rw [R.trip.late _ le_rfl]; split; exact Or.inl rfl; exact Or.inr rfl
  rcases halt with h | h
  · apply Shore.strong_vacuum
    change ¬ (R.G (R.ξ a)).Live
    rw [h, R.trip.stair.live]
    exact lt_irrefl _
  apply Shore.strong_small _ (by omega)
  change (R.G (R.ξ a)).Small i (R.n+2)
  rw [h]
  have hs := R.trip.small i
  unfold Pair.Small at *
  push_cast at *
  rarith [hs]

lemma left_rate (hi : R.inner = true) :
    let s := R.shore i (-1)
    0 < -s.r.k (-s.h) ∧ 100*((R.n:ℝ)+10) * -s.r.k (-s.h) < 1 := by
  dsimp only
  rw [Shore.k_root, neg_neg]
  have hp := (R.shore i (-1)).valid.κ_pos i
  refine ⟨hp, (lt_div_iff₀ hp).mp ?_⟩
  rw [one_div]
  change _ < (R.G (R.ξ (-1))).b i
  rw [R.trip.early _ (by norm_num), ite_eq_left hi]
  have hs := R.trip.small i
  unfold Pair.Small at hs
  push_cast at hs
  rarith [hs]

/-! ## Low continuity on path -/

lemma other_h : Continuous (fun a => (R.shore i a).other.h) :=
  (R.h (!i)).continuous

lemma open_chart : IsOpen {p : ℝ × ℝ | p.2 ∈ (R.shore i p.1).chart} :=
  isOpen_lt continuous_snd ((R.other_h i).comp continuous_fst)

lemma y : Continuous (fun p : ℝ × ℝ => (R.shore i p.1).y p.2) :=
  ((R.h i).continuous.comp continuous_fst).mul (continuous_snd.sub continuous_const)

structure Low (a t : ℝ) : Prop where
  q : ContinuousAt (fun p => (R.shore i p.1).r.q p.2) (a, t)
  k : ContinuousAt (fun p => (R.shore i p.1).r.k p.2) (a, t)
  l : ContinuousAt (fun p => (R.shore i p.1).r.l p.2) (a, t)
  rad : ContinuousAt (fun p => (R.shore i p.1).r.R p.2) (a, t)
  C : ContinuousAt (fun p => (R.shore i p.1).r.C p.2) (a, t)
  P : ContinuousAt (fun p => (R.shore i p.1).r.P p.2) (a, t)
  dk : ContinuousAt (fun p => deriv (R.shore i p.1).r.k p.2) (a, t)

theorem low {t} (ht : t ∈ (R.shore i a).chart) : R.Low i a t := by
  have d : ContinuousAt (fun p => (R.ξ p.1, p.2+(R.shore i p.1).m)) (a, t) :=
    (R.trip.smooth.continuous.comp continuous_fst).continuousAt.prodMk
      (continuousAt_snd.add (((R.m i).continuous.comp continuous_fst).continuousAt))
  have r := R.trip.stair.smooth (R.ξ a)
  have ht' := (R.shore i a).y_dom ht
  have l := r.low 0 _ _ ht'
  have q := l.q.comp_of_eq d rfl
  have k := l.k.comp_of_eq d rfl
  have e := l.l.comp_of_eq d rfl
  have C : ContinuousAt (fun p => (R.shore i p.1).r.C p.2) (a, t) := by
    simp only [Shore.C]
    have h := l.C.comp_of_eq d rfl
    exact h
  have P := (continuousAt_const (y := (1:ℝ))).sub (q.mul e)
  refine ⟨q, k, e, ?_, C, P, ?_⟩
  · have h := (l.R.comp_of_eq d rfl).div ((R.o i).continuous.comp continuous_fst).continuousAt
      (R.shore i a).o_pos.ne'
    exact h
  · have A := ((continuousAt_const (y := (2:ℝ))).mul e).mul P
    have dk := ((continuousAt_const (y := (-2:ℝ))).add
      ((continuousAt_const (y := (3:ℝ))).mul A)).add
        ((continuousAt_const (y := (3:ℝ))).mul C)
    apply dk.congr_of_eventuallyEq
    filter_upwards [(R.open_chart i).mem_nhds ht] with p hp
    exact ((R.shore i p.1).frozen hp).dk.deriv

lemma chi {x} (hx : (R.shore i a).y x ∈ (R.shore i a).chart) :
    ContinuousAt (fun p => (R.shore i p.1).χ p.2) (a, x) := by
  have d := (continuous_fst.prodMk (R.y i)).continuousAt (x := (a, x))
  have h := ((R.h i).continuous.comp continuous_fst).continuousAt.mul
    ((R.low i hx).dk.comp_of_eq d rfl)
  exact h

end Run

/-! ## Sizing -/

/-- Coverage in raw y by the larger fitted deck. -/
structure Room (d : Deck) (L c : ℝ) (s : Shore) : Prop extends Deck.Safe d s where
  left : s.y d.left < -L
  floor : -L + 1 + s.m < -4
  horizon : -L < -s.h
  right : c < s.y d.right

namespace Room
variable {d : Deck} {L c : ℝ} {s : Shore} (h : Room d L c s)

include h

lemma mono {b} (hbc : b ≤ c) : Room d L b s :=
  ⟨h.toSafe, h.left, h.floor, h.horizon, hbc.trans_lt h.right⟩

lemma x_open {y} (hy : y ∈ Icc (-L) c) : s.x y ∈ Ioo d.left d.right :=
  ⟨s.y_strict.lt_iff_lt.mp (by rw [s.y_x]; exact h.left.trans_le hy.1),
    s.y_strict.lt_iff_lt.mp (by rw [s.y_x]; exact hy.2.trans_lt h.right)⟩

lemma x_mem {y} (hy : y ∈ Icc (-L) c) : s.x y ∈ d.J :=
  Ioo_subset_Icc_self (h.x_open hy)

lemma chart {y} (hy : y ≤ c) : y ∈ s.chart :=
  (hy.trans_lt h.right).trans h.high

end Room

/-- Speed on the outer part of the deck. -/
def Wide (d : Deck) (c : ℝ) (s : Shore) : Prop :=
  ∀ x ∈ d.J, 1/2 ≤ x → 2*c < s.r.q (s.y x) / s.h

/-- Frame with good parameters and harness. -/
structure Boat extends Frame where
  /-- Depth: y will range in [-L, c]. -/
  L : ℝ
  deep : 1 < L
  room : ∀ i, ∀ a ∈ span, Room deck L c (toFrame.shore i a)
  wide : ∀ i, ∀ a ∈ span, Wide deck c (toFrame.shore i a)
  D_eq : D = (2*c)⁻¹
  arc_eq : ∀ i, ∀ a ∈ span, ∀ x, arc i a x = (toFrame.shore i a).χ x
  arc_cont : ∀ i, ContinuousOn (arc i) span
  H : Harness toFrame
  works : H.Works

/-- Focus on one side. -/
structure Stern extends Boat where
  i : Bool

def Boat.side (B : Boat) (i : Bool) : Stern := ⟨B, i⟩

def Stern.S (B : Stern) (a : ℝ) : Shore := B.shore B.i a

namespace Run

variable (R : Run)

private lemma depth (r : ℝ) :
    ∃ L, 1 < L ∧ r < L ∧
      ∀ i, ∀ a ∈ span, (R.shore i a).h < L ∧ (R.shore i a).m + 5 < L := by
  let f (i) (a) := max (R.shore i a).h ((R.shore i a).m + 5)
  have hc i : Continuous (f i) :=
    (R.h i).continuous.max ((R.m i).continuous.add continuous_const)
  have b : BddAbove (⋃ i, f i '' span) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (hc i)).bddAbove
  obtain ⟨t, ht⟩ := b
  obtain ⟨L, hL⟩ := exists_gt (max (max 1 r) t)
  rcases max_lt_iff.mp hL with ⟨h, htL⟩
  refine ⟨L, (max_lt_iff.mp h).1, (max_lt_iff.mp h).2, fun i a ha => ?_⟩
  have le : f i a ≤ t := ht (mem_iUnion.mpr ⟨i, a, ha, rfl⟩)
  exact max_lt_iff.mp (le.trans_lt htL)

private lemma exists_room (r : ℝ) :
    ∃ L, 1 < L ∧ r < L ∧ ∃ (d : Deck) (b : ℝ), 0 < b ∧
      ∀ i, ∀ a ∈ span, Room d L b (R.shore i a) := by
  obtain ⟨L, h, hr, hb⟩ := R.depth r
  have hp : 0 < L := by rarith [h]
  let t := (1/4) / L
  have ht : 0 < t := div_pos (by norm_num) hp
  have htL : t * L = 1/4 := div_mul_cancel₀ _ hp.ne'
  let d : Deck := ⟨-2*L, 1+t, by rarith [hp], by rarith [ht]⟩
  refine ⟨L, h, hr, d, t/2, by rarith [ht], fun i a ha => ?_⟩
  generalize hs : R.shore i a = s
  obtain ⟨hl, hm⟩ := hs ▸ hb i a ha
  have hleft : s.y d.left < -L := by
    change s.h * (-2*L - 1) < _
    rarith [s.half * hp, s.h_pos]
  have eqn : s.y d.right = s.h * t := by rw [Shore.y]; dsimp [d]; rarith
  exact {
    left := hleft
    deep := by rarith [hleft, hm]
    high := by
      change _ < s.other.h
      rw [eqn]; rarith [s.other.half, hl * ht, htL]
    floor := by rarith [hm]
    horizon := neg_lt_neg hl
    right := by rw [eqn]; rarith [s.half * ht] }

private lemma exists_wide {d : Deck} (h : ∀ i, ∀ a ∈ span, d.Safe (R.shore i a)) :
    ∃ b, 0 < b ∧ ∀ c, c ≤ b → ∀ i, ∀ a ∈ span, Wide d c (R.shore i a) := by
  let K := span ×ˢ (d.J ∩ Ici (1/2))
  have Kc : IsCompact K := isCompact_Icc.prod (d.compact.inter_right isClosed_Ici)
  let f i (p : ℝ × ℝ) := (R.shore i p.1).r.q ((R.shore i p.1).y p.2) / (R.shore i p.1).h
  have fc i : ContinuousOn (f i) K := by
    intro p hp
    have l := R.low i ((h i _ hp.1).mem hp.2.1)
    have e := (continuous_fst.prodMk (R.y i)).continuousAt (x := p)
    have c := (l.q.comp_of_eq e rfl).div
      ((R.h i).continuous.comp continuous_fst).continuousAt (R.shore i p.1).h_pos.ne'
    exact c.continuousWithinAt
  have c := isCompact_iUnion fun i => Kc.image_of_continuousOn (fc i)
  have pos (y) (hy : y ∈ ⋃ i, f i '' K) : 0 < y := by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.mp hy
    have pp : 0 < p.2 := lt_of_lt_of_le (by norm_num) hp.2.2
    let s := R.shore i p.1
    have lt := s.y_strict pp
    rw [s.y_zero] at lt
    exact div_pos (s.q_pos lt ((h i _ hp.1).mem hp.2.1)) s.h_pos
  obtain ⟨b, hb, le⟩ := c.exists_forall_le' continuousOn_id pos
  refine ⟨b/4, by rarith [hb], fun x hx i a ha z hz hz' => ?_⟩
  have lt : 2*x < b := by rarith [hb, hx]
  exact lt.trans_le (le _ (mem_iUnion.mpr ⟨i, (a, z), ⟨ha, hz, hz'⟩, rfl⟩))

end Run

def Deck.page (d : Deck) (f : ℝ → ℝ → ℝ) (a : ℝ) : C(d.J, ℝ) :=
  .mkD (fun x => f a x) 0

lemma Deck.page_spec (d : Deck) (f : ℝ → ℝ → ℝ) {s : Set ℝ}
    (h : ∀ a ∈ s, ∀ x ∈ d.J, ContinuousAt (Function.uncurry f) (a, x)) :
    ContinuousOn (d.page f) s ∧ ∀ a ∈ s, ∀ x : d.J, d.page f a x = f a x := by
  have e (a) (ha : a ∈ s) (x : d.J) : d.page f a x = f a x := by
    apply ContinuousMap.mkD_apply_of_continuous
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have c : ContinuousAt (fun z : d.J => (a, z.val)) y :=
      continuousAt_const.prodMk continuous_subtype_val.continuousAt
    have k := (h a ha _ y.property).comp_of_eq c rfl
    exact k
  refine ⟨ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_, e⟩
  have c : ContinuousOn (fun z : ℝ × d.J => f z.1 z.2) (s ×ˢ univ) := by
    intro p hp
    have d : ContinuousAt (fun z : ℝ × d.J => (z.1, z.2.val)) p :=
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    have k := (h _ hp.1 _ p.2.property).comp_of_eq d rfl
    exact k.continuousWithinAt
  exact c.congr fun p hp => e _ hp.1 _

/-- Choose parameters and harness. -/
theorem Run.outfit [Harness.API] (R : Run) (r : ℝ) :
    ∃ B : Boat, B.toRun = R ∧ r < B.L := by
  obtain ⟨L, hL, hr, d, b, hb, room⟩ := R.exists_room r
  obtain ⟨u, hu, wide⟩ := R.exists_wide fun i a ha => (room i a ha).toSafe
  let c := min 0.01 (min b u)
  have hp : 0 < c := lt_min (by norm_num) (lt_min hb hu)
  obtain ⟨hc, h⟩ := le_min_iff.mp (show c ≤ min 0.01 (min b u) from le_rfl)
  obtain ⟨hcb, hcu⟩ := le_min_iff.mp h
  let F : Frame :=
    ⟨R, d, (2*c)⁻¹, c, hp, hc, fun i => d.page (fun a => (R.shore i a).χ)⟩
  obtain ⟨H, hH⟩ := Harness.API.make F
  have arc i := d.page_spec (fun a => (R.shore i a).χ) (s := span)
    (fun a ha _ hx => R.chi i ((room i a ha).mem hx))
  let B : Boat := ⟨F, L, hL, fun i a ha => (room i a ha).mono hcb, wide c hcu, rfl,
    fun i => (arc i).2, fun i => (arc i).1, H, hH⟩
  exact ⟨B, rfl, hr⟩

/-! ## Margins -/

namespace Boat
variable (B : Boat)

lemma D_pos : 0 < B.D := by
  rw [B.D_eq, inv_pos]
  exact mul_pos (by norm_num) B.c_pos

lemma hundred : B.c ≤ 1/100 := B.cheap.trans (by norm_num)

/-- Final seam collar. -/
def η : ℝ := (B.c/4)^2

lemma η_pos : 0 < B.η := pow_pos (div_pos B.c_pos (by norm_num)) _

lemma η_lt : B.η < B.c := by
  rw [η]; rarith [B.c_pos, B.hundred * B.c_pos]

lemma η_small : B.η ∈ Ioo 0 0.1 := ⟨B.η_pos, B.η_lt.trans_le (B.cheap.trans (by norm_num))⟩

end Boat

namespace Stern
variable (B : Stern) {a : ℝ}

lemma room_at (ha : a ∈ span) : Room B.deck B.L B.c (B.S a) := B.room _ _ ha

lemma safe (ha : a ∈ span) : B.deck.Safe (B.S a) := (B.room_at ha).toSafe

lemma mem (ha : a ∈ span) {x} (hx : x ∈ B.deck.J) : (B.S a).y x ∈ (B.S a).chart :=
  (B.safe ha).mem hx

lemma ratio (ha : a ∈ span) : 2*B.c < (B.S a).r.q 0 / (B.S a).h := by
  rw [← (B.S a).y_one]
  exact B.wide _ _ ha _ B.deck.one_mem (by norm_num)

lemma steep_at (ha : a ∈ span) {x} (hx : x ∈ B.deck.J) (hh : 1 ≤ x) :
    1 < B.D * ((B.S a).r.q ((B.S a).y x) / (B.S a).h) := by
  rw [B.D_eq, lt_inv_mul_iff₀ (mul_pos (by norm_num) B.c_pos), mul_one]
  exact B.wide _ _ ha _ hx (le_trans (by norm_num) hh)

lemma near (ha : a ∈ span) {y} (hy : |y| ≤ B.c) : B.c < (B.S a).r.q y := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  have xj := (B.room_at ha).x_mem ⟨by rarith [hl, B.deep, B.hundred], hu⟩
  have xh : 1/2 ≤ (B.S a).x y := by
    apply (B.S a).y_strict.le_iff_le.mp
    rw [(B.S a).y_x, Shore.y]
    rarith [hl, B.hundred, (B.S a).half]
  have h : 2*B.c < (B.S a).r.q y / (B.S a).h := by
    rw [← (B.S a).y_x y]
    exact B.wide _ _ ha _ xj xh
  rarith [(lt_div_iff₀ (B.S a).h_pos).mp h, (B.S a).half * B.c_pos]

end Stern

namespace Boat

variable {q z : ℝ}

lemma marked_floor (h : Fleet.Marked q z) : -2 ≤ q := by
  rarith [(abs_le.mp h).2, sq_nonneg (z-2)]

lemma marked_bound (h : Fleet.Marked q z) (hq : q < 20) : z^2 < 121 := by
  rarith [(abs_le.mp h).2, hq, sq_nonneg (z-4)]

lemma marked_gap (B : Boat) (h : Fleet.Marked q z) (hq : B.c < q) : B.η < z^2 := by
  by_contra! hs
  have lt : B.c/4 < z := by
    rarith [(abs_le.mp h).1, hq, hs, B.η_lt]
  exact not_lt_of_ge hs (pow_lt_pow_left₀ lt (by rarith [B.c_pos]) (by decide))

end Boat

/-! ## Trial metric

For a single trial the data are a port and a path of bulk inputs.
In the fitted radial variable x, first undo a shear in time to read
the input χ (intended radial derivative of k here). Twice integrating
gives q up to the height h; h itself is determined by a backwards
linear ODE making x=0 a horizon. The shear is for causality around
the seam.

For the global flow we extend beyond the fitted deck by tapering χ.
-/

namespace Deck
variable (d : Deck)

lemma left_le : d.left ≤ d.right := d.one_mem.1.trans d.one_mem.2

def clamp (x : ℝ) : d.J := projIcc _ _ d.left_le x

lemma clamp_mem {x} (hx : x ∈ d.J) : d.clamp x = ⟨x, hx⟩ :=
  projIcc_of_mem _ hx

lemma continuous_clamp : Continuous d.clamp := continuous_projIcc (h := d.left_le)

def taper (x : ℝ) : ℝ := max 0 (1 - |x - d.clamp x|)

lemma continuous_taper : Continuous d.taper :=
  continuous_const.max (continuous_const.sub
    (continuous_id.sub (continuous_subtype_val.comp d.continuous_clamp)).abs)

lemma taper_mem {x} (hx : x ∈ d.J) : d.taper x = 1 := by
  simp [taper, d.clamp_mem hx]

lemma taper_left {x} (hx : x ≤ d.left - 1) : d.taper x = 0 := by
  unfold taper
  apply max_eq_left
  rarith [hx, (d.clamp x).property.1, neg_le_abs (x - d.clamp x)]

lemma taper_right {x} (hx : d.right + 1 ≤ x) : d.taper x = 0 := by
  unfold taper
  apply max_eq_left
  rarith [hx, (d.clamp x).property.2, le_abs_self (x - d.clamp x)]

end Deck

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in 1..x, f t

lemma prim_start (f) : prim f 1 = 0 := intervalIntegral.integral_same

lemma prim_congr {f g} {x} (h : EqOn f g (uIcc 1 x)) : prim f x = prim g x :=
  intervalIntegral.integral_congr h

lemma prim_diff {f} (hf : Continuous f) (x y : ℝ) :
    prim f y - prim f x = ∫ t in x..y, f t :=
  sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

lemma prim_deriv {f} (hf : Continuous f) (x) : HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma cont_prim {A : Type} [TopologicalSpace A] {f : A → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry fun a => prim (f a)) := by
  have h : Continuous (Function.uncurry (fun p : A × ℝ => f p.1)) := by
    have k := hf.comp ((continuous_fst.fst (Z := ℝ)).prodMk continuous_snd)
    exact k
  have k := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 1) h continuous_snd
  exact k

structure Cord (d : Deck) (D : ℝ) where
  bulk : ℝ → C(d.J, ℝ)
  port : Port

namespace Cord

variable {d : Deck} {D : ℝ} (b : Cord d D)

/-- Bulk input in unsheared coordinates, tapered off beyond the deck. -/
def χ (s x : ℝ) : ℝ :=
  d.taper x * b.bulk (shear D s x) (d.clamp x)

def k (s x : ℝ) : ℝ := b.port.k s + prim (b.χ s) x

def m (s : ℝ) : ℝ → ℝ := prim (b.k s)

def coef (s : ℝ) : ℝ := b.m s 0

def h : ℝ → ℝ := back b.coef b.port.q

def hd (s : ℝ) : ℝ := b.coef s * b.h s - b.port.q s

def q (s x : ℝ) : ℝ := b.port.q s - b.h s * b.m s x

def y (s x : ℝ) : ℝ := b.h s * (x-1)
def x (s y : ℝ) : ℝ := 1 + y / b.h s

def pot : Pot where
  q t := b.q t.1 (b.x t.1 t.2)
  k t := b.k t.1 (b.x t.1 t.2)
  ky t := b.χ t.1 (b.x t.1 t.2) / b.h t.1

def drift : Drift where
  h := b.h
  hd := b.hd
  pot := b.pot
  feed := b.port.feed

lemma χ_mem (s) {u} (hu : u ∈ d.J) :
    b.χ s u = b.bulk (shear D s u) ⟨u, hu⟩ := by
  rw [χ, d.clamp_mem hu, d.taper_mem hu, one_mul]

lemma k_start (s) : b.k s 1 = b.port.k s := by rw [k, prim_start, add_zero]

lemma q_start (s) : b.q s 1 = b.port.q s := by
  rw [q, m, prim_start, mul_zero, sub_zero]

lemma q_root (s) : b.q s 0 = -b.hd s := by rw [q, hd, coef, mul_comm, neg_sub]

lemma y_zero (s) : b.y s 0 = -b.h s := by simp [y]

lemma y_one (s) : b.y s 1 = 0 := by simp [y]

lemma x_zero (s) : b.x s 0 = 1 := by simp [x]

lemma pot_q_seam (s) : b.pot.q (s, 0) = b.port.q s := by
  change b.q s (b.x s 0) = _
  rw [x_zero, q_start]

lemma pot_k_seam (s) : b.pot.k (s, 0) = b.port.k s := by
  change b.k s (b.x s 0) = _
  rw [x_zero, k_start]

lemma dx (s t) : HasDerivAt (b.x s) (1 / b.h s) t :=
  ((hasDerivAt_id' t).div_const _).const_add _

structure Input (n : ℕ) : Prop where
  bulk : Continuous b.bulk
  port : b.port.Regular (n+3)

/-- Admissible trial through metric construction. -/
structure Ready (n : ℕ) : Prop extends b.Input n where
  lower : ∃ c, 0 < c ∧ ∀ s, c ≤ b.coef s
  returns : Returns b.coef b.port.q b.h
  pos : ∀ s, 0 < b.h s
  bound : ∃ K, ∀ s, ∀ u ∈ Icc (d.left-1) (d.right+1),
    |b.k s u| ≤ K ∧ |b.χ s u / b.h s| ≤ K

variable {b} {n : ℕ}

namespace Input
variable (g : b.Input n)

include g

lemma port_q : Continuous b.port.q := g.port.q.cd.continuous

lemma chi : Continuous (Function.uncurry b.χ) := by
  have cs : Continuous (Function.uncurry (shear D)) :=
    continuous_fst.sub (continuous_const.mul
      ((continuous_snd.sub continuous_const).max continuous_const))
  have ce := (g.bulk.comp cs).eval (d.continuous_clamp.comp continuous_snd)
  have h := (d.continuous_taper.comp continuous_snd).mul ce
  exact h

lemma k : Continuous (Function.uncurry b.k) := by
  have h := (g.port.k.cd.continuous.comp continuous_fst).add (cont_prim g.chi)
  exact h

lemma m : Continuous (Function.uncurry b.m) := cont_prim g.k

lemma coef : Continuous b.coef := by
  have h := g.m.comp (continuous_id.prodMk (continuous_const (y := (0:ℝ))))
  exact h

lemma chi_s (s) : Continuous (b.χ s) := by
  have h := g.chi.comp ((continuous_const (y := s)).prodMk continuous_id)
  exact h

lemma k_s (s) : Continuous (b.k s) := by
  have h := g.k.comp ((continuous_const (y := s)).prodMk continuous_id)
  exact h

lemma dk (s u) : HasDerivAt (b.k s) (b.χ s u) u :=
  (prim_deriv (g.chi_s s) u).const_add _

lemma dm (s u) : HasDerivAt (b.m s) (b.k s u) u :=
  prim_deriv (g.k_s s) u

lemma dq (s u) : HasDerivAt (b.q s) (-(b.h s * b.k s u)) u :=
  ((g.dm s u).const_mul _).const_sub _

private lemma congr (s u v) (h : ∀ t ∈ uIcc u v, d.taper t = 0) :
    b.k s u = b.k s v ∧ b.χ s u = b.χ s v := by
  have z t (ht : t ∈ uIcc u v) : b.χ s t = 0 := by rw [χ, h t ht, zero_mul]
  have e : (∫ t in u..v, b.χ s t) = ∫ _t in u..v, (0:ℝ) :=
    intervalIntegral.integral_congr (fun t ht => z t ht)
  rw [← prim_diff (g.chi_s s), intervalIntegral.integral_zero, sub_eq_zero] at e
  rw [Cord.k, Cord.k, e, z u left_mem_uIcc, z v right_mem_uIcc]
  exact ⟨rfl, rfl⟩

lemma clip (s u) : ∃ v ∈ Icc (d.left-1) (d.right+1),
    b.k s u = b.k s v ∧ b.χ s u = b.χ s v := by
  have h : d.left-1 ≤ d.right+1 := by rarith [d.left_le]
  rcases le_total u (d.left-1) with l | l
  · refine ⟨_, left_mem_Icc.mpr h, g.congr s u _ ?_⟩
    rw [uIcc_of_le l]
    exact fun t ht => d.taper_left ht.2
  rcases le_total (d.right+1) u with r | r
  · refine ⟨_, right_mem_Icc.mpr h, g.congr s u _ ?_⟩
    rw [uIcc_of_ge r]
    exact fun t ht => d.taper_right ht.1
  exact ⟨u, ⟨l, r⟩, rfl, rfl⟩

end Input

namespace Ready
variable (g : b.Ready n)
include g

lemma y_x (s t) : b.y s (b.x s t) = t := by
  rw [y, x, add_sub_cancel_left, mul_div_cancel₀ _ (g.pos s).ne']

lemma x_y (s u) : b.x s (b.y s u) = u := by
  rw [x, y, mul_div_cancel_left₀ _ (g.pos s).ne', add_sub_cancel]

lemma x_root (s) : b.x s (-b.h s) = 0 := by rw [← b.y_zero, g.x_y]

lemma strict (s) : StrictMono (b.y s) :=
  fun _ _ h => mul_lt_mul_of_pos_left (sub_lt_sub_right h _) (g.pos s)

lemma pot_q (s u) : b.pot.q (s, b.y s u) = b.q s u := congrArg (b.q s) (g.x_y s u)
lemma pot_k (s u) : b.pot.k (s, b.y s u) = b.k s u := congrArg (b.k s) (g.x_y s u)

lemma pot_ky (s u) : b.pot.ky (s, b.y s u) = b.χ s u / b.h s := by
  change b.χ s (b.x s (b.y s u)) / _ = _
  rw [g.x_y]

lemma drift_q (s u) : b.drift.q s u = b.q s u := g.pot_q ..
lemma drift_k (s u) : b.drift.k s u = b.k s u := g.pot_k ..

lemma dh (s) : HasDerivAt b.h (b.hd s) s := g.returns.deriv s

lemma horizon (s) : HasDerivAt (fun r => -b.h r) (b.pot.q (s, -b.h s)) s := by
  rw [← b.y_zero, g.pot_q, b.q_root]
  exact (g.dh s).neg

lemma cont_h : Continuous b.h :=
  continuous_iff_continuousAt.mpr fun s => (g.dh s).continuousAt

lemma cont_hd : Continuous b.hd := (g.coef.mul g.cont_h).sub g.port_q

lemma cont_x : Continuous (Function.uncurry b.x) :=
  continuous_const.add (continuous_snd.div (g.cont_h.comp continuous_fst)
    (fun p => (g.pos p.1).ne'))

lemma cont_y : Continuous (Function.uncurry b.y) :=
  (g.cont_h.comp continuous_fst).mul (continuous_snd.sub continuous_const)

lemma q : Continuous (Function.uncurry b.q) := by
  have h := (g.port_q.comp continuous_fst).sub ((g.cont_h.comp continuous_fst).mul g.m)
  exact h

lemma good : ∃ K, b.pot.Good K := by
  obtain ⟨K, hK⟩ := g.bound
  have bd s u : |b.k s u| ≤ K ∧ |b.χ s u / b.h s| ≤ K := by
    obtain ⟨v, hv, k, c⟩ := g.clip s u
    rw [k, c]
    exact hK s v hv
  have d := continuous_fst.prodMk g.cont_x
  have q := g.q.comp d
  have k := g.k.comp d
  have ky := (g.chi.comp d).div (g.cont_h.comp continuous_fst) (fun p => (g.pos p.1).ne')
  refine ⟨K, q, k, ky, ?_, ?_, fun _ => (bd _ _).1, fun _ => (bd _ _).2⟩
  · intro s t
    have h := (g.dq s (b.x s t)).comp t (b.dx s t)
    rw [neg_mul, ← mul_div_assoc, mul_one, mul_div_cancel_left₀ _ (g.pos s).ne'] at h
    exact h
  · intro s t
    have h := (g.dk s (b.x s t)).comp t (b.dx s t)
    rw [← mul_div_assoc, mul_one] at h
    exact h

lemma nice : b.drift.Nice where
  pos := g.pos
  dh := g.dh
  c_hd := g.cont_hd
  fit s := (g.drift_q s 0).trans (b.q_root s)
  good := g.good
  seam s := show 0 < b.pot.q (s, 0) from (b.pot_q_seam s).symm ▸ g.port.pos s
  feed := g.port.feed
  nonneg := g.port.nonneg

end Ready

/-- After gas transform. -/
structure Flows (b : Cord d D) (n : ℕ) : Prop extends b.Ready n where
  slope : 0 < D
  steep : Steep d D b.drift
  arrival : Arrival d b.drift

/-! ### Causality -/

def clock (D t x : ℝ) : ℝ := t + D * max (x-1) 0

lemma shear_clock (D t x) : shear D (clock D t x) x = t := add_sub_cancel_right ..
lemma clock_shear (D s x) : clock D (shear D s x) x = s := sub_add_cancel ..

/-- A point in the causal region after r. -/
structure Future (d : Deck) (D r s u : ℝ) : Prop where
  pos : 0 < D
  mem : u ∈ d.J
  after : r ≤ shear D s u

variable {r s u : ℝ}

lemma Future.now (h : Future d D r s u) : r ≤ s :=
  h.after.trans (sub_le_self _ (mul_nonneg h.pos.le (le_max_right _ _)))

lemma Future.between (h : Future d D r s u) {v} (hv : v ∈ uIcc 1 u) :
    Future d D r s v where
  pos := h.pos
  mem := (ordConnected_Icc.uIcc_subset d.one_mem h.mem) hv
  after := by
    apply h.after.trans
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_left _ h.pos.le
    refine max_le ?_ (le_max_right _ _)
    rcases le_max_iff.mp hv.2 with l | r
    · exact le_max_of_le_right (sub_nonpos.mpr l)
    exact le_max_of_le_left (sub_le_sub_right r _)

lemma eventually_future (d : Deck) (hp : 0 < D) (r : ℝ) :
    ∀ᶠ s in atTop, ∀ u ∈ d.J, Future d D r s u := by
  have hr : 0 ≤ d.right-1 := sub_nonneg.mpr d.right_gt.le
  filter_upwards [eventually_ge_atTop (r + D*(d.right-1))] with s hs
  intro u hu
  refine ⟨hp, hu, le_sub_iff_add_le.mpr ((add_le_add_right ?_ _).trans hs)⟩
  exact mul_le_mul_of_nonneg_left (max_le (sub_le_sub_right hu.2 _) hr) hp.le

structure Coincide (n : ℕ) (b c : Cord d D) (r : ℝ) : Prop where
  first : b.Flows n
  second : c.Flows n
  bulk : ∀ s, r ≤ s → b.bulk s = c.bulk s
  port : ∀ s, r ≤ s → b.port.Same c.port s

namespace Coincide
variable {c : Cord d D} (e : Coincide n b c r)
include e

lemma chi (h : Future d D r s u) : b.χ s u = c.χ s u := by
  rw [b.χ_mem _ h.mem, c.χ_mem _ h.mem, e.bulk _ h.after]

lemma k (h : Future d D r s u) : b.k s u = c.k s u := by
  rw [Cord.k, Cord.k, (e.port _ h.now).k]
  congr 1
  exact prim_congr fun _ hv => e.chi (h.between hv)

lemma m (h : Future d D r s u) : b.m s u = c.m s u :=
  prim_congr fun _ hv => e.k (h.between hv)

lemma coef (hs : r ≤ s) : b.coef s = c.coef s := by
  apply e.m
  exact ⟨e.first.slope, d.zero_mem, by simpa [shear]⟩

lemma height (hs : r ≤ s) : b.h s = c.h s := by
  obtain ⟨p, hp, l⟩ := e.first.lower
  exact e.first.returns.causal e.second.returns hp l fun t ht =>
    ⟨e.coef (hs.trans ht), (e.port _ (hs.trans ht)).q⟩

lemma q (h : Future d D r s u) : b.q s u = c.q s u := by
  rw [Cord.q, Cord.q, (e.port _ h.now).q, e.height h.now, e.m h]

lemma agree : Agree d D r b.drift c.drift where
  h _ := e.height
  feed _ hs := (e.port _ hs).feed
  pot s u hu ha := by
    rw [e.first.drift_q, e.second.drift_q, e.first.drift_k, e.second.drift_k]
    have h : Future d D r s u := ⟨e.first.slope, hu, ha⟩
    exact ⟨e.q h, e.k h⟩

lemma fit [Fleet.API] (h : Future d D r s u) : b.drift.fit s u = c.drift.fit s u :=
  Fleet.API.agree h.pos e.first.nice e.second.nice e.first.arrival e.second.arrival
    e.first.steep e.second.steep e.agree s u h.mem h.after

lemma load [Fleet.API] (h : Future d D r s u) : b.drift.load s u = c.drift.load s u :=
  congrArg (loadAt u) (e.fit h)

end Coincide
end Cord

/-! ## The metric on a still path -/

namespace Stern
variable (B : Stern)

abbrev eye := B.H.eye B.i

def cord (p : B.Path) : Cord B.deck B.D where
  bulk := B.bulk B.i p
  port := B.H.port B.i p

def camp (a : ℝ) : Cord B.deck B.D := B.cord (B.base.still a)

lemma input {p : Hy B.Path} (hp : B.scene.good p) : Ev ((B.cord p).Input B.n) := by
  have hc := Base.Good.cont hp
  have hr := B.works.regular B.i p hp
  filter_upwards [hc, hr] with _ c r
  refine ⟨?_, r.1⟩
  suffices ∀ i, Continuous (B.bulk i p) from this _
  intro i
  cases i
  · exact c.snd.snd.fst
  · exact c.snd.snd.snd

variable {a : ℝ}

lemma camp_input (ha : a ∈ span) : (B.camp a).Input B.n :=
  ev_const.mp (B.input (B.base.still_mark ha 0).good)

lemma exact_of_plays {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : B.Path → ℝ → E} {g : ℝ → E} (ha : a ∈ span)
    (h : B.eye.Plays f g) (s : ℝ) : f (B.base.still a) s = g a :=
  (Near.const _).unique (h.lim (B.base.still_mark ha s))

lemma plays_bulk :
    B.eye.Plays (fun p => (B.cord p).bulk) (B.arc B.i) :=
  B.works.bulk B.i

lemma camp_bulk (ha : a ∈ span) (s) :
    (B.camp a).bulk s = B.arc B.i a :=
  B.exact_of_plays ha B.plays_bulk s

lemma plays_q :
    B.eye.Plays (fun p => (B.cord p).port.q) (fun u => (B.S u).r.q 0) :=
  B.works.q B.i

lemma camp_port_q (ha : a ∈ span) (s) :
    (B.camp a).port.q s = (B.S a).r.q 0 :=
  B.exact_of_plays ha B.plays_q s

lemma plays_k :
    B.eye.Plays (fun p => (B.cord p).port.k) (fun u => (B.S u).r.k 0) :=
  B.works.k B.i

lemma camp_port_k (ha : a ∈ span) (s) :
    (B.camp a).port.k s = (B.S a).r.k 0 :=
  B.exact_of_plays ha B.plays_k s

lemma glows_R :
    B.eye.Glows (fun p => (B.cord p).port.R) (fun _ => 1) :=
  B.works.R B.i

lemma camp_port_R (ha : a ∈ span) (s) :
    (B.camp a).port.R s = 1 :=
  B.exact_of_plays ha B.glows_R.plays s

lemma glows_l :
    B.eye.Glows (fun p => (B.cord p).port.l) (fun u => (B.S u).r.l 0) :=
  B.works.l B.i

lemma camp_port_l (ha : a ∈ span) (s) :
    (B.camp a).port.l s = (B.S a).r.l 0 :=
  B.exact_of_plays ha B.glows_l.plays s

lemma glows_P :
    B.eye.Glows (fun p => (B.cord p).port.P) (fun u => (B.S u).r.P 0) :=
  B.works.P B.i

lemma camp_port_P (ha : a ∈ span) (s) :
    (B.camp a).port.P s = (B.S a).r.P 0 :=
  B.exact_of_plays ha B.glows_P.plays s

variable (ha : a ∈ span)
include ha

lemma camp_χ (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).χ s x = (B.S a).χ x := by
  rw [Cord.χ_mem _ _ hx, B.camp_bulk ha]
  exact B.arc_eq _ _ ha ⟨x, hx⟩

lemma camp_k (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).k s x = (B.S a).r.k ((B.S a).y x) := by
  let S := B.S a
  have d u (hu : u ∈ uIcc 1 x) :
      HasDerivAt (fun v => S.r.k (S.y v)) ((B.camp a).χ s u) u := by
    have hj := (ordConnected_Icc.uIcc_subset B.deck.one_mem hx) hu
    rw [B.camp_χ ha _ hj, Shore.χ, mul_comm]
    have h := ((S.frozen (B.mem ha hj)).dk.differentiableAt.hasDerivAt).comp u (S.dy u)
    exact h
  rw [Cord.k, prim, intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((B.camp_input ha).chi_s s).intervalIntegrable _ _), S.y_one, B.camp_port_k ha]
  exact add_sub_cancel _ _

lemma camp_m (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).m s x =
      ((B.S a).r.q 0 - (B.S a).r.q ((B.S a).y x)) / (B.S a).h := by
  let S := B.S a
  have d u (hu : u ∈ uIcc 1 x) :
      HasDerivAt (fun v => -S.r.q (S.y v) / S.h) ((B.camp a).k s u) u := by
    have hj := (ordConnected_Icc.uIcc_subset B.deck.one_mem hx) hu
    rw [B.camp_k ha _ hj]
    have h := ((S.frozen (B.mem ha hj)).dq.comp u (S.dy u)).neg.div_const S.h
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ S.h_pos.ne'] at h
    exact h
  rw [Cord.m, prim, intervalIntegral.integral_eq_sub_of_hasDerivAt d
    (((B.camp_input ha).k_s s).intervalIntegrable _ _), S.y_one, ← sub_div, neg_sub_neg]

lemma camp_coef (s) : (B.camp a).coef s = (B.S a).r.q 0 / (B.S a).h := by
  rw [Cord.coef, B.camp_m ha _ B.deck.zero_mem, Shore.y_zero, Shore.q_root, sub_zero]

lemma camp_h (s) : (B.camp a).h s = (B.S a).h := by
  rw [Cord.h, funext (B.camp_coef ha), funext (B.camp_port_q ha)]
  rw [back_const (div_pos (B.S a).q_seam (B.S a).h_pos) _ (B.S a).h
    (div_mul_cancel₀ _ (B.S a).h_pos.ne')]

lemma camp_y (s) : (B.camp a).y s = (B.S a).y := by
  ext; rw [Cord.y, Shore.y, B.camp_h ha]

lemma camp_x (s) : (B.camp a).x s = (B.S a).x := by
  ext; rw [Cord.x, Shore.x, B.camp_h ha]

lemma camp_q (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).q s x = (B.S a).r.q ((B.S a).y x) := by
  rw [Cord.q, B.camp_port_q ha, B.camp_h ha, B.camp_m ha s hx,
    mul_div_cancel₀ _ (B.S a).h_pos.ne', sub_sub_cancel]

lemma camp_stationary (s y) :
    coords (B.camp a).pot (s, y) = coords (B.camp a).pot (0, y) := by
  have χ : (B.camp a).χ s = (B.camp a).χ 0 := by
    ext; rw [Cord.χ, Cord.χ, B.camp_bulk ha, B.camp_bulk ha]
  have k : (B.camp a).k s = (B.camp a).k 0 := by
    ext; rw [Cord.k, Cord.k, B.camp_port_k ha, B.camp_port_k ha, χ]
  have q : (B.camp a).q s = (B.camp a).q 0 := by
    ext; simp only [Cord.q, Cord.m, B.camp_h ha, B.camp_port_q ha, k]
  simp only [coords, Cord.pot, B.camp_x ha, B.camp_h ha, χ, k, q]

lemma camp_pot (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).pot.q (s, (B.S a).y x) = (B.S a).r.q ((B.S a).y x) ∧
    (B.camp a).pot.k (s, (B.S a).y x) = (B.S a).r.k ((B.S a).y x) := by
  simp only [Cord.pot, B.camp_x ha, Shore.x_y]
  exact ⟨B.camp_q ha _ hx, B.camp_k ha _ hx⟩

lemma camp_pot_ky (s) {x} (hx : x ∈ B.deck.J) :
    (B.camp a).pot.ky (s, (B.S a).y x) = deriv (B.S a).r.k ((B.S a).y x) := by
  simp only [Cord.pot, B.camp_x ha, B.camp_h ha, Shore.x_y]
  rw [B.camp_χ ha s hx, Shore.χ, mul_div_cancel_left₀ _ (B.S a).h_pos.ne']

end Stern

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam
