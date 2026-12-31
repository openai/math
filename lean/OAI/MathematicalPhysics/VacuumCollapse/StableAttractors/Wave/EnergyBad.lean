module

public import Mathlib.Topology.Algebra.Group.Order
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyNoTop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Estimate
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

-- internal

/-!
# Local backward propagation of support

Given finitely many C¹ time functions with temporal differential at x,
we construct arbitrarily small energy windows around x. On their
initial floors, all time functions are strictly earlier. We also
intersect with spacelike past faces, and in that setting the floors can be
made to lie entirely in the interior of the domain. This yields a
local support principle for a wave (or other candidate good sets with a
propagation property).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false

namespace Energy
open Set Filter
open scoped Topology

namespace Chop
open Extensions
open scoped Price

variable {g : X 4 → Mat 4} {x : X 4} {f : X 4 → ℝ}
  {s t U : Set (X 4)} {a b c d : ℝ}

-- begin internal

private lemma wider (hx : x ∈ closure s) (h : ∀ᶠ y in 𝓝 x, y ∈ s → y ∈ t) :
    x ∈ closure t :=
  mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp hx).mp h)

-- end internal

/-- Package of forward window hypotheses for energy propagation. -/
structure Frame (g : X 4 → Mat 4) (a b : ℝ) (s : Set (X 4)) : Prop where
  le : a ≤ b
  win : Window (Icc a b) s
  ex : Escapes g 1 s

lemma slab_closed : IsClosed (slab (Icc a b)) := /-impl-/
  isClosed_Icc.preimage (continuous_apply _)

lemma Frame.time (h : Frame g a b s) (hx : x ∈ closure s) : x 0 ∈ Icc a b := /-impl-/
  closure_minimal h.win.sub slab_closed hx

lemma Frame.win' (h : Frame g a b s) : Window (uIcc a b) s := /-impl-/
  uIcc_of_le h.le ▸ h.win

lemma Frame.ex' (h : Frame g a b s) : Escapes g (Real.sign (b-a)) s := /-impl-/ by
  rcases h.le.eq_or_lt with rfl | l
  · rw [sub_self, Real.sign_zero]; exact escapes_zero
  rw [Real.sign_of_pos (sub_pos.mpr l)]
  exact h.ex

lemma Frame.inter (h : Frame g a b s) (k : Frame g c d t)
    (hle : max a c ≤ min b d) : Frame g (max a c) (min b d) (s ∩ t) := /-impl-/ by
  refine ⟨hle, ⟨?_, ?_, h.win.bounded.subset inter_subset_left⟩, h.ex.inter k.ex⟩
  · rintro x ⟨xs, xt⟩
    exact ⟨max_le (h.win.sub xs).1 (k.win.sub xt).1,
      le_min (h.win.sub xs).2 (k.win.sub xt).2⟩
  · rintro x ⟨xs, xt⟩
    refine inter_mem (nhdsWithin_mono x ?_ (h.win.nhds x xs))
      (nhdsWithin_mono x ?_ (k.win.nhds x xt))
    · exact fun _ hy => ⟨(max_le_iff.mp hy.1).1, (le_min_iff.mp hy.2).1⟩
    · exact fun _ hy => ⟨(max_le_iff.mp hy.1).2, (le_min_iff.mp hy.2).2⟩

lemma Frame.bottom (h : Frame g a b s) (ht : c ∈ Icc a b) :
    Frame g c b (s ∩ slab (Icc c b)) := /-impl-/
  ⟨ht.2, h.win.restrict (Icc_subset_Icc_left ht.1), h.ex.restrict slab_closed⟩

/-- Barrier condition: the differential is positive along timelike vectors. -/
structure Tilt (g : X 4 → Mat 4) (f : X 4 → ℝ) (x : X 4) : Prop where
  reg : CAt 1 f x
  strict : ∀ v, Timelike (g x) dtCov v → 0 < fderiv ℝ f x v

lemma Tilt.slopes (h : Tilt g f x) {v} (hv : Timelike (g x) dtCov v) :
    (∀ᶠ r in 𝓝[<] (0 : ℝ), f (x + r • v) < f x) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), f x < f (x + r • v)) := /-impl-/ by
  have hi := Outflow.rises (h.reg.diff1.along_line v).hasDerivWithinAt (h.strict _ hv)
  have lo := Outflow.rises (h.reg.diff1.along_line (-v)).neg.hasDerivWithinAt
    (by simpa using h.strict _ hv)
  have n : Tendsto Neg.neg (𝓝[<] (0 : ℝ)) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  exact ⟨by simpa using n.eventually lo, by simpa using hi⟩

variable {ι : Type}

/-- Cut out finitely many strict sublevel sets at once. -/
def walls (F : Finset ι) (w : ι → X 4 → ℝ) (k : ι → ℝ) : Set (X 4) :=
  {x | ∀ i ∈ F, w i x < k i}

section
variable {F : Finset ι} {w : ι → X 4 → ℝ} {k : ι → ℝ}

lemma walls_nhds (hg : ∀ i ∈ F, Tilt g (w i) x) (hx : x ∈ walls F w k) :
    walls F w k ∈ 𝓝 x := /-impl-/
  F.eventually_all.mpr fun i hi => (hg i hi).reg.continuousAt.eventually (gt_mem_nhds (hx i hi))

lemma walls_closed (hg : ∀ i ∈ F, Tilt g (w i) x) (hx : x ∈ closure (walls F w k)) :
    ∀ i ∈ F, w i x ≤ k i := /-impl-/
  fun i hi => le_of_tendsto_of_tendsto_of_frequently
    (hg i hi).reg.continuousAt tendsto_const_nhds
    ((mem_closure_iff_frequently.mp hx).mono fun _ hy => (hy i hi).le)

lemma walls_dense (hg : ∀ i ∈ F, Tilt g (w i) x) (hx : ∀ i ∈ F, w i x ≤ k i)
    {v} (hv : Timelike (g x) dtCov v) : x ∈ closure (walls F w k) := /-impl-/ by
  have lim : Tendsto (fun r : ℝ => x + r • v) (𝓝[<] 0) (𝓝 x) := by
    simpa using (hasDerivAt_affine x v 0).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 0))
  exact mem_closure_of_tendsto lim (F.eventually_all.mpr fun i hi =>
    ((hg i hi).slopes hv).1.mono fun _ h => h.trans_le (hx i hi))

/-- Refine the frame against any finite family of barriers. -/
lemma Frame.walls_cut (h : Frame g a b s)
    (hg : ∀ y ∈ closure s, ∀ i ∈ F, Tilt g (w i) y) :
    Frame g a b (s ∩ walls F w k) := /-impl-/ by
  refine ⟨h.le, h.win.inter (fun x hx => mem_nhdsWithin_of_mem_nhds
    (walls_nhds (hg x (subset_closure hx.1)) hx.2)), ?_⟩
  intro x hm hn v hv
  have hc : x ∈ closure s := closure_mono inter_subset_left hm
  by_cases hx : x ∈ s
  · simp only [one_mul]
    have ev := F.eventually_all.mpr fun i hi => ((hg x hc i hi).slopes hv).2
    exact ev.mono fun _ hr m => hn ⟨hx, fun i hi => (hr i hi).trans (m.2 i hi)⟩
  exact (h.ex x hc hx v hv).mono fun _ he he' => he he'.1

end

/-! ## Window construction -/

/-- Assumptions on the metric at the point; in particular available at any
point of a region carrying a quiet wave for its corresponding metric. -/
structure Spot (g : X 4 → Mat 4) (x : X 4) : Prop where
  temp : Temporal (g x)
  cont : ContinuousAt g x

lemma differential (f : X 4 → ℝ) (x v : X 4) :
    (fun i => pd i f x) ⬝ᵥ v = fderiv ℝ f x v := /-impl-/ by
  rw [dotProduct_comm, fderiv_eq_sum]
  rfl

/-- Any temporal test is a valid barrier on a neighborhood,
even after subtracting a small multiple of the coordinate time. -/
lemma Spot.tilt (h : Spot g x) (hf : ClockAt (g x) f x) :
    ∃ δ > 0, ∀ᶠ y in 𝓝 x, Tilt g f y ∧ Tilt g (fun z => f z - δ * z 0) y := /-impl-/ by
  obtain ⟨C, hc, ev⟩ := h.temp.norm_le_time hf.2
  obtain ⟨δ, hp, hl⟩ := exists_between (one_div_pos.mpr hc)
  refine ⟨δ, hp, ?_⟩
  have cont : ContinuousAt (fun y => (g y, (dtCov : X 4), fun i => pd i f y)) x :=
    h.cont.prodMk (continuousAt_const.prodMk (continuousAt_pi.mpr fun i =>
      (hf.1.pd (l := 0) i (by decide)).continuousAt))
  filter_upwards [cont.eventually ev, hf.1.ev (by decide)] with y he hy
  have l (v) (hv : Timelike (g y) dtCov v) : δ * v 0 < fderiv ℝ f y v := by
    have m := he v hv.future
    rw [differential] at m
    have vx : 0 < v 0 := by simpa using hv.2
    have vy := (le_abs_self (v 0)).trans (norm_le_pi_norm v 0)
    price only [(lt_div_iff₀ hc).mp hl, m, vx, vy, hc]
  let L : X 4 →L[ℝ] ℝ := δ • ContinuousLinearMap.proj 0
  refine ⟨⟨hy, fun v hv => (mul_pos hp (by simpa using hv.2)).trans (l v hv)⟩,
    hy.sub L.contDiff.contDiffAt, fun v hv => ?_⟩
  change 0 < fderiv ℝ (f - ⇑L) y v
  rw [(hy.diff1.hasFDerivAt.sub L.hasFDerivAt).fderiv]
  exact sub_pos.mpr (l v hv)

/-- Room for a tiny frame around x, at every close floor time. -/
lemma Spot.small (h : Spot g x) (hu : U ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝[<] (x 0), ∃ b s, Frame g a b s ∧ s ∈ 𝓝 x ∧ closure s ⊆ U := /-impl-/ by
  obtain ⟨C, _, ev⟩ := h.temp.norm_le
  let c := max C 1
  have hs : ∀ᶠ y in 𝓝 x, ∀ v, Timelike (g y) dtCov v → ‖v.tail‖ ≤ c * v 0 := by
    filter_upwards [(h.cont.prodMk continuousAt_const).eventually ev] with y hy v hv
    have t : 0 < v 0 := by simpa using hv.2
    have m : ‖v‖ ≤ C * v 0 := by simpa using hy v hv.future
    exact (X.norm_tail_le v).trans (m.trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) t.le))
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hu hs)
  let b := x 0 + 1
  have hb : x 0 < b := by simp [b]
  have ev' : ∀ᶠ a in 𝓝 (x 0), c * |x 0 - a| < r / 2 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ev'] with a ha hlt
  change a < x 0 at ha
  have ab := ha.trans hb
  let s := cone a b x.tail (r / 2) c
  have hx : x ∈ s := ⟨by rw [uIcc_of_le ab.le]; exact ⟨ha.le, hb.le⟩, by simpa⟩
  have ball : closure s ⊆ Metric.closedBall x r := by
    intro y hy
    have d {y} (hy : y ∈ closure s) := cone_ball (le_max_right ..) hy
    exact (dist_triangle_right y x _).trans ((add_le_add (d hy)
      (d (subset_closure hx))).trans_eq (add_halves r))
  have w : Window (uIcc a b) s := cone_window
  have e : Escapes g (Real.sign (b-a)) s := cone_escapes fun y hy => (near (ball hy)).2
  rw [uIcc_of_le ab.le] at w
  rw [Real.sign_of_pos (sub_pos.mpr ab)] at e
  have ht := Icc_mem_nhds ha hb
  have hslab : slab (Icc a b) ∈ 𝓝 x := (continuous_apply 0).continuousAt ht
  exact ⟨b, s, ⟨ab.le, w, e⟩, nhdsWithin_eq_nhds.mpr hslab ▸ w.nhds _ hx,
    fun _ hy => (near (ball hy)).1⟩

variable {F : Finset (X 4 → ℝ)}

/-- Chop off the corners to make the floor earlier in every test. -/
lemma Spot.trap (h : Spot g x) (hu : U ∈ 𝓝 x) (hf : ∀ f ∈ F, ClockAt (g x) f x) :
    ∀ᶠ a in 𝓝[<] (x 0), ∃ b s, Frame g a b s ∧ s ∈ 𝓝 x ∧ closure s ⊆ U ∧
      ∀ y ∈ closure s, y 0 = a → ∀ f ∈ F, f y < f x := /-impl-/ by
  choose! δ hd ht using fun f hf' => h.tilt (hf f hf')
  let w := fun f z => f z - δ f * z 0
  have ev : ∀ᶠ y in 𝓝 x, ∀ f ∈ F, Tilt g (w f) y :=
    F.eventually_all.mpr fun f m => (ht f m).mono fun _ h => h.2
  filter_upwards [self_mem_nhdsWithin, h.small (inter_mem hu ev)] with a ha h'
  change a < x 0 at ha
  obtain ⟨b, s, hs, hx, sub⟩ := h'
  let k := fun f => f x - δ f * ((a + x 0)/2)
  refine ⟨b, s ∩ walls F w k, hs.walls_cut (fun _ hy => (sub hy).2),
    inter_mem hx (walls_nhds ev.self_of_nhds ?_), fun _ hy =>
      (sub (closure_mono inter_subset_left hy)).1, ?_⟩
  · intro f m
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by linarith only [ha]) (hd f m)) _
  · intro y hy he f m
    have ge := walls_closed (sub (closure_mono inter_subset_left hy)).2
      (closure_mono inter_subset_right hy) f m
    unfold w k at ge
    rw [he] at ge
    price only [ge, hd f m, ha]

/-! ## Windows adapted to faces -/

/-- Pointwise facts about the domain up against an outflow face:
cut out by weak inequalities and sandwiched by open and closed wall cuts. -/
structure Side (g : X 4 → Mat 4) (F : Finset (X 4 → ℝ)) (D : Set (X 4)) (y : X 4) :
    Prop where
  tilt : ∀ f ∈ F, Tilt g f y
  closed : y ∈ D ↔ ∀ f ∈ F, f y ≤ 0
  dense : y ∈ D → y ∈ closure (walls F id 0)
  inner : y ∈ walls F id 0 → y ∈ interior D

variable {D B : Set (X 4)}

lemma Spot.side (h : Spot g x) (hf : PastFace (g x) D x) :
    ∃ F : Finset (X 4 → ℝ), (∀ f ∈ F, ClockAt (g x) f x) ∧
      ∀ᶠ y in 𝓝 x, Side g F D y := /-impl-/ by
  obtain ⟨F, hf, ev⟩ := hf
  have t : ∀ᶠ y in 𝓝 x, ∀ f ∈ F, Tilt g f y := by
    refine F.eventually_all.mpr fun f m => ?_
    obtain ⟨_, _, ht⟩ := h.tilt (hf f m)
    exact ht.mono fun _ h => h.1
  refine ⟨F, hf, ?_⟩
  filter_upwards [t, ev.eventually_nhds,
    (h.cont.prodMk continuousAt_const).eventually h.temp.normal_timelike.eventually]
    with y ty ey vy
  refine ⟨ty, ey.self_of_nhds,
    fun hy => walls_dense ty (ey.self_of_nhds.mp hy) vy,
    fun hy => mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [walls_nhds ty hy, ey] with z hz ez
  exact ez.mpr fun f m => (hz f m).le

lemma thick {G : Mat 4} (hf : PastFace G D x) (hg : Temporal G) :
    ∀ᶠ y in 𝓝[D] x, y ∈ closure (interior D) := /-impl-/ by
  obtain ⟨F, _, ev⟩ := (show Spot (fun _ => G) x from ⟨hg, continuousAt_const⟩).side hf
  exact eventually_nhdsWithin_iff.mpr (ev.eventually_nhds.mono fun _ ey hy =>
    wider (ey.self_of_nhds.dense hy) (ey.mono fun _ ez => ez.inner))

/-- Fit a tiny frame to a domain with spacelike outflow faces:
add the corresponding time tests and chop strict barriers. -/
lemma Spot.face (h : Spot g x) (hx : x ∈ D) (hf : PastFace (g x) D x)
    (hu : U ∈ 𝓝 x) (ht : ∀ f ∈ F, ClockAt (g x) f x) :
    ∀ᶠ a in 𝓝[<] (x 0), ∃ b s, Frame g a b s ∧ closure s ∈ 𝓝[D] x ∧
      closure s ⊆ U ∩ D ∧ ∀ y ∈ closure s, y 0 = a →
        y ∈ interior D ∧ ∀ f ∈ F, f y < f x := /-impl-/ by
  classical
  obtain ⟨G, hg, ev⟩ := h.side hf
  have hall : ∀ f ∈ F ∪ G, ClockAt (g x) f x :=
    fun f m => (Finset.mem_union.mp m).elim (ht f) (hg f)
  filter_upwards [h.trap (inter_mem hu ev) hall] with a ha
  obtain ⟨b, s, hs, near, sub, floor⟩ := ha
  refine ⟨b, s ∩ walls G id 0, hs.walls_cut (fun _ hy => (sub hy).2.tilt), ?_, ?_, ?_⟩
  · apply eventually_nhdsWithin_iff.mpr
    filter_upwards [eventually_eventually_nhds.mpr near, ev] with y ny ey hy
    exact wider (ey.dense hy) (ny.mono fun _ hz hw => ⟨hz, hw⟩)
  · intro y hy
    obtain ⟨yu, ey⟩ := sub (closure_mono inter_subset_left hy)
    exact ⟨yu, ey.closed.mpr (walls_closed ey.tilt (closure_mono inter_subset_right hy))⟩
  · intro y hy ht
    have ys := closure_mono inter_subset_left hy
    exact ⟨(sub ys).2.inner fun f m =>
      (floor y ys ht f (Finset.mem_union_right _ m)).trans_le
        (ev.self_of_nhds.closed.mp hx f m), fun f m =>
        floor y ys ht f (Finset.mem_union_left _ m)⟩

lemma stops (hb : ¬ Descends (g x) B x) :
    ∃ F : Finset (X 4 → ℝ), (∀ f ∈ F, ClockAt (g x) f x) ∧
      ∀ᶠ y in 𝓝 x, y 0 < x 0 → (∀ f ∈ F, f y < f x) → y ∉ B := /-impl-/ by
  unfold Descends at hb
  obtain ⟨F, hb⟩ := not_forall.mp hb
  obtain ⟨hf, ev⟩ := Classical.not_imp.mp hb
  exact ⟨F, hf, (eventually_nhdsWithin_iff.mp (not_frequently.mp ev)).mono
    fun _ e ht hall h => e h ⟨ht, hall⟩⟩

/-- Failure of descent furnishes arbitrarily small windows, adapted
to the domain as above, whose base avoids all bad points. -/
lemma Spot.localize (h : Spot g x) (hx : x ∈ D) (hf : PastFace (g x) D x)
    (hb : ¬ Descends (g x) B x) (hu : U ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝[<] (x 0), ∃ b s, Frame g a b s ∧ closure s ∈ 𝓝[D] x ∧
      closure s ⊆ U ∩ D ∧ ∀ y ∈ closure s, y 0 = a → y ∈ interior D \ B := /-impl-/ by
  obtain ⟨F, ht, ev⟩ := stops hb
  filter_upwards [h.face hx hf (inter_mem hu ev) ht, self_mem_nhdsWithin] with a ha lt
  obtain ⟨b, s, hs, near, sub, floor⟩ := ha
  refine ⟨b, s, hs, near, fun y hy => ⟨(sub hy).1.1, (sub hy).2⟩, fun y hy ht => ?_⟩
  exact ⟨(floor y hy ht).1, (sub hy).1.2 (ht.trans_lt lt) (floor y hy ht).2⟩

lemma spot_of {p : X 4 → WP} (hc : ContinuousAt p x) (hg : (p x).Good) :
    Spot (fun y => (p y).metric) x := /-impl-/
  ⟨hg.temporal, hg.cAt_metric.continuousAt.comp hc⟩

lemma spot {p : X 4 → WP} (hp : Regular p s) (hx : x ∈ s) :
    Spot (fun y => (p y).metric) x := /-impl-/
  spot_of (hp.smooth x hx).continuousAt (hp.good x hx)

end Chop

/-! ## Support -/

open Chop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : X 4 → WP} {u v : X 4 → E} {D B : Set (X 4)} {x : X 4}

/--
Local support principle in a domain with possibly spacelike outflow faces.
The bad set B is arbitrary, e.g. the closure of nonzero points.
-/
theorem descends_wave (hx : x ∈ D) (hD : PastFace (p x).metric D x)
    (hq : ∃ s ∈ 𝓝[D] x, Quiet p u v s)
    (hbad : ¬ jet u v =ᶠ[𝓝[D] x] 0)
    (hgood : ∀ᶠ y in 𝓝[D] x, y ∉ B → u y = 0 ∧ v y = 0) :
    Descends (p x).metric B x := /-impl-/ by
  by_contra hn
  obtain ⟨V, hv, q⟩ := hq
  have h := spot q.toRegular (mem_of_mem_nhdsWithin hx hv)
  obtain ⟨a, b, s, hs, near, sub, floor⟩ :=
    (h.localize hx hD hn (eventually_nhdsWithin_iff.mp
      ((show ∀ᶠ y in 𝓝[D] x, y ∈ V from hv).and hgood))).exists
  have zero : EqOn (jet u v) 0 (closure s) := by
    refine (q.mono (fun y hy => ((sub hy).1 (sub hy).2).1)).zero hs.win' hs.ex' ?_
    intro y hy ht
    obtain ⟨m, d⟩ := sub (subset_closure hy)
    exact (m d).2 (floor y (subset_closure hy) ht).2
  exact hbad (mem_of_superset near fun _ hy => zero hy)

variable {a b : ℝ} {s : Set (X 4)}

/--
Initial uniqueness germ up to a closed spacelike outlet. We ask that the full jet
vanish at bottom points, as these can be thin at a tangency.
-/
theorem bottom_wave (hx : x ∈ D)
    (hD : ∃ s : Set (X 4), PastFace (p x).metric s x ∧
      ∀ᶠ y in 𝓝 x, y ∈ D ↔ y ∈ s ∧ x 0 ≤ y 0)
    (hq : ∃ s ∈ 𝓝[D] x, Quiet p u v s)
    (hz : ∀ᶠ y in 𝓝[D] x, y 0 = x 0 → jet u v y = 0) :
    jet u v =ᶠ[𝓝[D] x] 0 := /-impl-/ by
  obtain ⟨P, hf, ev⟩ := hD
  obtain ⟨V, hv, q⟩ := hq
  have h := spot q.toRegular (mem_of_mem_nhdsWithin hx hv)
  have xp := (ev.self_of_nhds.mp hx).1
  obtain ⟨a, b, s, hs, near, sub, _⟩ :=
    (h.face xp hf (ev.and (eventually_nhdsWithin_iff.mp
      ((show ∀ᶠ y in 𝓝[D] x, y ∈ V from hv).and hz))) (F := ∅) (by simp)).exists
  let w := s ∩ slab (Icc (x 0) b)
  have hw := hs.bottom (hs.time (mem_of_mem_nhdsWithin xp near))
  have ok (y) (hy : y ∈ closure w) : y ∈ V ∧ (y 0 = x 0 → jet u v y = 0) := by
    obtain ⟨⟨e, m⟩, hp⟩ := sub (closure_mono inter_subset_left hy)
    exact m (e.mpr ⟨hp, (hw.time hy).1⟩)
  have zero : EqOn (jet u v) 0 (closure w) := by
    refine (q.mono (fun y hy => (ok y hy).1)).zero hw.win' hw.ex' ?_
    intro y hy ht
    have j := (ok y (subset_closure hy)).2 ht
    exact ⟨congrFun j none, congrFun j (some 0)⟩
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [ev, eventually_nhdsWithin_iff.mp near, eventually_nhdsWithin_iff.mp hz]
    with y e m z hy
  obtain ⟨yp, yt⟩ := e.mp hy
  rcases yt.eq_or_lt with he | lt
  · exact z hy he.symm
  refine zero (wider (m yp) ?_)
  filter_upwards [(continuous_apply 0).continuousAt.eventually (le_mem_nhds lt)]
    with z zt zs
  exact ⟨zs, zt, (hs.win.sub zs).2⟩

/-- Local support principle up to the boundary of a moving open window. -/
theorem descends_window (hw : Window (Icc a b) s)
    (he : Escapes (fun y => (p y).metric) 1 s)
    (hx : x ∈ closure s)
    (hq : ∃ V ∈ 𝓝[closure s] x, Quiet p u v V)
    (hz : ∀ᶠ y in 𝓝[s] x, (y ∉ B ∨ y 0 = a) → u y = 0 ∧ v y = 0)
    (hbad : ¬ jet u v =ᶠ[𝓝[s] x] 0) :
    Descends (p x).metric B x := /-impl-/ by
  by_contra hn
  obtain ⟨V, hv, q⟩ := hq
  have h := spot q.toRegular (mem_of_mem_nhdsWithin hx hv)
  obtain ⟨F, ht, ev⟩ := stops (g := fun y => (p y).metric) hn
  obtain ⟨c, ⟨d, w, k, near, sub, floor⟩, lt⟩ :=
    ((h.trap (ev.and ((eventually_nhdsWithin_iff.mp hv).and
      (eventually_nhdsWithin_iff.mp hz))) ht).and self_mem_nhdsWithin).exists
  have sx : x 0 ∈ Icc a b := closure_minimal hw.sub slab_closed hx
  have wx := k.win.sub (mem_of_mem_nhds near)
  have i := Frame.inter ⟨sx.1.trans sx.2, hw, he⟩ k
    ((max_le sx.1 wx.1).trans (le_min sx.2 wx.2))
  have m : closure (s ∩ w) ⊆ V := fun _ hy =>
    (sub (closure_mono inter_subset_right hy)).2.1 (closure_mono inter_subset_left hy)
  have zero : EqOn (jet u v) 0 (closure (s ∩ w)) := by
    refine (q.mono m).zero i.win' i.ex' ?_
    rintro y ⟨ys, yw⟩ yt
    obtain ⟨e, _, z⟩ := sub (subset_closure yw)
    apply z ys
    rcases max_choice a c with l | r
    · exact .inr (yt.trans l)
    · exact .inl (e ((yt.trans r).trans_lt lt) (floor y (subset_closure yw) (yt.trans r)))
  apply hbad
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds near] with y ys yw
  exact zero (subset_closure ⟨ys, yw⟩)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PastFace.local_thick {g : Mat 4} (h : PastFace g D x)
    (hg : Temporal g) : ∀ᶠ y in 𝓝[D] x, y ∈ closure (interior D) := /-impl-/
  thick h hg

end Energy

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
