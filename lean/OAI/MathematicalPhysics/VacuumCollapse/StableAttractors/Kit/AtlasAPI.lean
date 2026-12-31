module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Atlas
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Descends -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Buffers -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ZoomAPI

-- internal

/-!
# Certifying the nominal installation: ordinary margins

Using the pointwise facts and limits (`Descends`),
complete the atlas (`Kit.atlas`).

Use arbitrary constants tending to infinity, then recover one
standard constant by saturation (`Buffers.buffer`).

* For work exits we use that launches are uniformly under
  horizon by district geometry. Start has ordinary runway;
  prints have runway at least proportional to rim thickness.
  Up to a small ordinary buffer past exit we are still within
  the gap tolerance. `fir` uses the same gap stability: to test
  closeness to patch we only need consider small gaps.
* Nonprinting launches limit to admitted unit launches; sampled
  phases converge even in the infinite past by the station zoom.
  On compact times small-enough gap triggers strict limit axial
  momentum negativity. Also the position lower bound for a finite
  sample gives clearance from the orbit on compact time intervals:
  if approaching the orbit, reading in the same chart would give
  zero limiting sampled position.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit

set_option autoImplicit false

-- begin internal

noncomputable section

open scoped Accelerate
open Filter Topology Set

namespace Linework
open scoped Price
open Ep Ray Passage Shop
open Cyl hiding radial

open Buffers

lemma inv_zero {C : ℋ ℝ} (hc : Large C) : Cv C⁻¹ 0 :=
  (show StableAttractors.Follows C atTop from tendsto_atTop.mpr hc).inv_tendsto_atTop

/-- To show clearance at an inverse-buffer scale it suffices
to rule out infinitesimal proximity. -/
lemma sep_test {C : ℋ ℝ} (hc : Large C) {E : Type} [PseudoMetricSpace E] {x y : ℋ E}
    (test : ¬ Cv (dist x y) 0) : Ev (C⁻¹ ≤ dist x y) := by
  by_contra bad
  refine test (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (inv_zero hc))
  exact (Ev.not_iff.mpr bad).mono fun e => le_of_not_ge e

variable [Epoch] [Supply]

lemma gap_stability {x y : ℋ (X 4)} {a b : ℝ} (p : 0 ≤ a) (lt : a < b)
    (h : Ev (gap (station.H .inner) x ≤ a)) (close : Cv (dist x y) 0) :
    Ev (gap (station.H .inner) y < b) := by
  have : Ev (rad x ≤ a+1) := by
    evt [h, solid] with h r
    unfold gap at h
    price only [h, (r.range .inner x).2]
  obtain ⟨i, u, c⟩ := focus_in this
  exact (c.close close).gap_lt cv_const (p.trans lt.le) ((c.gap_le p h).trans_lt lt)

lemma B_pos : 0 < design.B := (by norm_num : (0:ℝ) < 2).trans_le box.large

lemma region_limit {x : ℋ (X 4)} {a} {i : ℋ ℤ}
    (g : Ev (x ∈ district.region)) (h : Focus .inner i x a) :
    a ∈ closure district.region := by
  refine Cv.mem_closed h isClosed_closure ?_
  evt [g]
  exact subset_closure (Eq.mpr ((district_period i).region.sub_eq _) g)

lemma region_focus {x : ℋ (X 4)} (g : Ev (x ∈ district.region)) :
    ∃ i : ℋ ℤ, ∃ a, Focus .inner i x a ∧ gap (flatStation.H .inner) a < 0 := by
  obtain ⟨i, a, c⟩ := focus_in (g.mono fun e => (box.region _ (subset_closure e)).1.le)
  exact ⟨i, a, c, (box.region _ (region_limit g c)).2.1⟩

/-! ## Endpoints with room -/

section

variable {s : Side} {p : ℋ (ℝ → Phase 3)}
  (tr : Ev (Track (station.wide s) p))
  {t w : ℋ ℝ}

include tr

lemma close_run (h : Cv (dist t w) 0) :
    Cv (dist (event t (p t)) (event w (p w))) 0 := by
  have : Cv (pins.speed s * dist t w) 0 := by
    simpa using h.const_mul (pins.speed s)
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ this
  evt [tr, field] with tr e
  exact (e.pace s).loc tr t w

lemma runway {C : ℋ ℝ} (b : Large C)
    (lo : Ev (len (p t).1 ≤ 0.999)) (hi : Ev (len (p w).1 = 1)) :
    Ev (C⁻¹ ≤ dist t w) := by
  apply sep_test b
  intro close
  have a : Ev (rad (event t (p t)) ≤ 0.999) := by simpa [Scene.radius_event] using lo
  have d : Ev (1 ≤ rad (event w (p w))) := by
    evt [hi]; rw [Scene.radius_event, hi]
  obtain ⟨i, x, c⟩ := focus_in a
  have q := c.close (close_run tr close)
  exact (by norm_num : ¬ (1:ℝ) ≤ 0.999) ((le_of_tendsto_of_tendsto cv_const q.radius d).trans
    (le_of_tendsto_of_tendsto c.radius cv_const a))

end

variable {C : ℋ ℝ} (b : Large C)

section
variable {l : ℋ Lens} (hl : Lit l)
include hl

lemma lines (s : Side) : Ev (Track (station.wide s) (l.line s)) := by
  evt [hl, field] with hl e
  exact e.track (e.route hl).exits s

include b

lemma outer_sep {t : ℋ ℝ}
    (g : Ev (-(design.δ/4) ≤ gapOut station.wide station.H l.t l.z t)) :
    Ev (C⁻¹ ≤ dist l.stop t) := by
  refine sep_test b fun close => ?_
  obtain ⟨i, o, z, T, d⟩ := desc.lens hl
  have le := le_of_tendsto_of_tendsto d.entry d.stop
    ((outer_hit hl).mono fun e => by simpa using e.1.le)
  have c : Cv (t + mark i) T := d.stop.congr_dist
    (close.congr_ev (by evt []; simp))
  obtain ⟨v, lt, a⟩ := d.aim
  have lim := outer_focus d.time d.z d.exits a c ⟨le, lt.le⟩
  have := le_of_tendsto_of_tendsto cv_const lim g
  rw [d.gap] at this
  price only [this, delta_pos]

lemma room (s : Side) {t : ℋ ℝ}
    (ht : Ev (t ∈ l.lineTimes s)) (lo : Ev (len (l.line s t).1 ≤ 0.999))
    (g : Ev (s = .outer → -(design.δ / 4) ≤ gap (station.H s) (event t (l.line s t)))) :
    Ev (Icc (t - C⁻¹) (t + C⁻¹) ⊆ l.lineTimes s) := by
  cases s with
  | inner =>
    have r := runway (lines hl .inner) b lo (w := l.finish) (by
      evt [hl, field] with hl e; exact (e.route hl).exits.rim)
    evt [ht, r]
    change t ≤ l.finish at ht
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht)] at r
    exact fun x hx => hx.2.trans (by price only [r] : t+C⁻¹ ≤ l.finish)
  | outer =>
    have r := runway (lines hl .outer) b lo (w := l.entry) (by
      evt [hl, field] with hl e; exact e.lip_entry hl)
    have p := outer_sep b hl (t := t) (g.mono fun h => h rfl)
    evt [ht, r, p]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at r
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at p
    exact Icc_subset_Icc (by price only [r]) (by price only [p])

lemma traces (s : Side) : Ev (l.Trace s C) := by
  have : Ev (∀ t, t ∈ l.lineTimes s → len (l.line s t).1 ≤ 0.999 →
      (s = .outer → -(design.δ / 4) ≤ gap (station.H s) (event t (l.line s t))) →
      Icc (t - C⁻¹) (t + C⁻¹) ⊆ l.lineTimes s) :=
    Ev.forall_imp.mpr fun _ ht =>
      Ev.imp_iff.mpr fun lo => Ev.imp_iff.mpr (room b hl s ht lo)
  evt [this, lines hl s, field, b (pins.speed s)] with r tr e le
  refine ⟨tr.ne, tr.eq, fun a t => ?_, r _⟩
  exact ((e.pace s).lip tr t a).trans (mul_le_mul_of_nonneg_right le dist_nonneg)

lemma ruling_sep :
    Ev (∀ θ ∈ Icc 0 1, C⁻¹ ≤ dist l.z.2 (Cast.fan l θ).z.2) := by
  refine Ev.forall_imp.mpr fun θ hθ => ?_
  obtain ⟨t, ht, c⟩ := exists_cv_mem isCompact_Icc hθ
  obtain ⟨i, o, z, T, d⟩ := desc.lens hl
  have ne : z.2 ≠ (dir (o.sweep flatI t)).2 := fun eq =>
    (box.aim _ _ d.unit d.rule).1 (eq.symm ▸ d.guide t ht)
  exact tend_le (inv_zero b) (d.z.snd_nhds.dist
    (dir_cv (d.sweep c) (sweep_base d.short box.ok ht).1).snd_nhds) (dist_pos.mpr ne)

lemma placed : Ev (l.Placed C) := by
  evt [hl, ruling_sep b hl, traces b hl .inner, traces b hl .outer, field] with hl sep it ot e
  obtain ⟨v, a⟩ := e.aim hl
  obtain ⟨lt, le, g⟩ := e.stop_hit hl a
  refine ⟨hl, e.short l hl, e.remain l hl, sep _, ?_, ⟨v, le, a⟩, lt, g, ?_⟩
  · rintro (_|_)
    · exact it
    · exact ot
  · exact fun {t} _ => e.annulus (c := .rule l) hl t

end

include b in
lemma honest : Ev (Scene.Honest C) := by
  refine Ev.forall_imp.mpr fun l hl => ?_
  obtain ⟨i, o, h⟩ := (Lit.placed hl).compact
  exact (tend_le (inv_zero b) h.left (sub_pos.mpr h.short.lt₁)).and
    (tend_le (inv_zero b) h.right (sub_pos.mpr h.short.lt₂))

/-! ## Knots and FIR clearance -/

lemma patch_gap {x : ℋ (X 4)} (g : Ev (x ∈ readPatch)) :
    Ev (gap (station.H .inner) x < 0) := by
  have : Ev (rad x ≤ 0.26) := by
    evt [g]
    exact le_trans (sub_nonpos.mp (Supply.patch.inside x g).2.1.le)
      (fixed.range .inner x).2.le
  obtain ⟨i, a, h⟩ := focus_in this
  have : a ∈ readPatch := by
    refine Cv.mem_closed h Supply.patch.closed ?_
    evt [g]
    have p : Periodic (fun y => y ∈ readPatch) Δ := fixed.period ▸ Supply.patch.periodic
    exact Eq.mpr (Function.Periodic.sub_eq (p.int_mul i) x) g
  exact h.gap_lt cv_const le_rfl (Supply.patch.inside a this).2.1

lemma region_guard {x y : ℋ (X 4)} (g : Ev (x ∈ district.region))
    (h : Cv (dist x y) 0) :
    Ev (gap (station.H .inner) y < 0) := by
  obtain ⟨_, _, c, lt⟩ := region_focus g
  exact (c.close h).gap_lt cv_const le_rfl lt

lemma knot_region {k : ℋ Knot} (g : Ev k.Ok) :
    Ev (k.pt ∈ district.region) := by
  evt [g, field] with g e
  exact e.region g

include b in
lemma knots {k : ℋ Knot} (g : Ev k.Ok) :
    Ev (k.Local C) := by
  have a : Ev (C⁻¹ ≤ dist k.pt (station.orbit.ray k.t)) := by
    refine sep_test b fun close => Ev.const_iff.mp ?_
    evt [solid, region_guard (knot_region g) close] with s lt
    exact (s.ok.gap_ray _).not_lt lt
  have d : Ev (gap (station.H .inner) k.pt < -C⁻¹) := by
    obtain ⟨_, _, c, lt⟩ := region_focus (knot_region g)
    exact c.gap_lt (by simpa using (inv_zero b).neg) le_rfl lt
  evt [g, a, d, field, b.below pins_sep] with g a d e le
  refine ⟨g, e.region g, d.le, a, fun x h => le.trans (e.anywhere (e.region g) x h), ?_⟩
  intro z u h
  have eq : event k.t z = k.pt := by rw [event, h]; exact X.cons_tail _
  exact e.room.wide.exits _ _ (eq.symm ▸ subset_closure (e.region g)) u

section
variable {c : ℋ Cast} (hc : Ev c.Ok)
include hc

include b in
lemma fir {t : ℋ ℝ} (ht : Ev (c.Has t)) {x : ℋ (X 4)} (g : Ev (x ∈ readPatch)) :
    Ev (C⁻¹ ≤ dist (c.pt t) x) := by
  refine sep_test b fun close => ?_
  have f := gap_stability le_rfl delta_pos ((patch_gap g).mono fun e => e.le)
    (close.congr_ev (y := dist x (c.pt t)) (by evt []; exact dist_comm ..))
  apply Ev.const_iff.mp
  evt [hc, ht, g, f, field, tend_lt close cv_const pins_sep] with hc ht g f e lt
  exact lt.not_ge (e.guard hc ht f.le x g)

/-! ## Work exits -/

lemma base_region : Ev (c.pt c.u ∈ district.region) := by
  evt [knot_region (hc.mono fun e => stump e)] with r
  rwa [basept]

lemma path : Ev (Track stationI c.pose) := by
  evt [hc, field] with hc e
  exact e.track (e.exits hc).1 .inner

lemma close_pt {t w : ℋ ℝ} (h : Cv (dist t w) 0) :
    Cv (dist (c.pt t) (c.pt w)) 0 :=
  close_run (path hc) h

variable {a : ℋ ℝ} (ha : Ev (a ∈ levels))
include ha b

lemma start : Ev (c.u + C⁻¹ ≤ c.stop a) := by
  have d : Cv (dist c.u (c.u + C⁻¹)) 0 := by
    simpa using (inv_zero b).norm
  evt [hc, ha, field, region_guard (base_region hc) (close_pt hc d)] with hc ha e lt
  exact (e.before hc ha (e.low ha lt.le)).le

lemma finish : Ev (c.stop a + C⁻¹ ≤ c.finish) := by
  have lo : Ev (len (c.pose (c.stop a)).1 ≤ 0.999) := by
    evt [hc, ha, field] with hc ha e
    have r := tube_mem.mp ((e.ground a ha).small (e.stop_work hc ha))
    rw [Cast.pt, Scene.radius_event] at r
    exact r.trans (by norm_num)
  have hi : Ev (len (c.pose c.finish).1 = 1) := by
    evt [hc, field] with hc e; exact (e.exits hc).1.rim
  evt [hc, ha, field, runway (path hc) b lo hi] with hc ha e le
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (e.stop_pre hc ha).le)] at le
  price only [le]

lemma past_work {t : ℋ ℝ} (ht : Ev (t ≤ c.stop a + C⁻¹)) :
    Ev (gap (station.H .inner) (c.pt t) < design.δ/2) := by
  have p : 0 < design.δ/4 := by price only [delta_pos]
  have d : Cv (dist (t-C⁻¹) t) 0 := by
    simpa [Real.dist_eq] using (inv_zero b).norm
  refine gap_stability p.le (by price only [delta_pos]) ?_ (close_pt hc d)
  have r : Cv (pins.rim * rimDelta) 0 := by simpa using Supply.rims.deltaCv.const_mul pins.rim
  evt [hc, ha, field, ht, tend_le r cv_const p] with hc ha e ht le
  apply le_trans _ le
  exact (e.ground a ha).gap_bound _ ((e.work_iff hc ha _).mpr (by price only [ht]))

lemma exit : Ev (c.Exit a C) := by
  have g : Ev (∀ t, t ≤ c.stop a + C⁻¹ →
      gap (station.H .inner) (c.pt t) < design.δ/2) :=
    Ev.forall_imp.mpr fun _ => past_work b hc ha
  evt [hc, ha, field, g, start b hc ha, finish b hc ha] with hc ha e g s f
  refine ⟨e.radial_eq hc ha, e.work_iff hc ha, s, f, ?_⟩
  exact fun t ht sm => ⟨ht.trans f, fun _ => (g t ht).le, sm⟩

end

lemma Scene.buffer [Cur] {m : Pins} (e : Scene m) {c : Cast} (hc : c.Ok)
    {a t D : ℝ} (ha : a ∈ levels) (g : gap (station.H .inner) (c.pt t) ≤ 0)
    (p : 0 < D) (le : m.speed .inner * m.rim ≤ D) :
    t + rimDelta / D ≤ c.stop a := by
  rw [← e.work_iff hc ha]
  apply interior_subset
  apply (e.ground a ha).inside _ g
  have tr : Track stationI c.pose := e.track (e.exits hc).1 .inner
  rw [Metric.mem_closedBall]
  apply ((e.pace .inner).loc tr _ _).trans
  rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (div_pos e.rim.delta p),
    ← mul_div_assoc, div_le_div_iff₀ p e.rp]
  price only [le, e.rim.delta]

include b in
lemma arrivals :
    Ev (∀ p late, board.Prints p late → ∀ i,
      (Cast.stem p i).Arrival (nominal (.print late) i) C) := by
  evt [field, b.pos, b pins.ink, b (pins.speed .inner * pins.rim)] with e pos ink big
  intro p late hp i
  have k : board.Printing p := ⟨late, hp⟩
  obtain ⟨ax, ⟨lo, hi⟩, hit⟩ := e.stamp hp i
  refine ⟨⟨p, i, rfl, k⟩, ax, hit, ⟨(Buffers.inv_le e.ink_pos ink).trans lo, hi⟩,
    ?_, (e.ink_s k i).2⟩
  intro a ha
  refine e.buffer (c := .stem p i) (Or.inr hp.1) ha ?_ pos big
  rw [hit]
  exact (congrArg _ ax).trans (e.ok.gap_ray _) |>.le

/-! ## Compact samples of nonprinting casts -/

structure Snap (c : ℋ Cast) (i : ℋ ℤ) (u : ℝ) (z : Phase 3) : Prop where
  time : Cv (c.u - mark i) u
  phase : Cv c.z z
  exits : Exits flatStation.wide u z
  run : Passage.Run flatStation.wide (flatStation.H .inner) flatStation.wideZoom design u z

section

variable {c : ℋ Cast} (hc : Ev c.Ok) (np : Ev (¬ c.Printing))
include hc

lemma cast_region : Ev (event c.u c.z ∈ district.region) := by
  evt [base_region hc] with g
  rwa [launch, ← basept]

lemma cast_unit : Ev (len c.z.2 = 1) := by
  evt [hc, field] with hc e; exact e.unit hc

lemma phase_lim : ∃ z, Cv c.z z := by
  obtain ⟨x, f⟩ := len_box (show Ev (len c.z.1 ≤ 0.4) from
    (cast_region hc).mono fun e => by
      rw [← Scene.radius_event c.u]
      exact (box.region _ (subset_closure e)).1.le)
  obtain ⟨p, g⟩ := len_box ((cast_unit hc).mono fun e => e.le)
  exact ⟨(x, p), f.prodMk_nhds g⟩

include np

lemma admits (i : ℋ ℤ) :
    Ev (design.Admits (event (c.u - mark i) c.z) c.z.2) := by
  evt [hc, np, field] with hc np e
  have f := e.admits (Scene.shift_ok hc (-i)) (by rwa [Scene.shift_prt])
  rwa [e.shift_z hc, e.shift_u hc, mark_neg, ← sub_eq_add_neg] at f

lemma snap : ∃ i : ℋ ℤ, ∃ u z, Snap c i u z := by
  obtain ⟨i, u, t⟩ := rec_time c.u
  obtain ⟨z, g⟩ := phase_lim hc
  have unit : freq z = 1 := (len_cv g.snd_nhds).mem_closed
    (s := {1}) isClosed_singleton (cast_unit hc)
  have reg := region_limit (cast_region hc) (i := i) (Focus.cons t g.fst_nhds)
  have adm : design.Admits (event u z) z.2 :=
    Cv.mem_closed ((cons_cv t g.fst_nhds).prodMk_nhds g.snd_nhds)
      (isClosed_closure.union isClosed_closure) (admits hc np i)
  exact ⟨i, u, z, t, g, (box.exits _ _ reg unit).1, box.run _ _ unit adm⟩

end

omit [Supply] in
lemma read_zero [Cur] (s : Solid station) (u t : ℝ) (p : X 3) :
    (station.wideZoom.read u t (X.tail (station.orbit.ray t), p)).1 = 0 := by
  change Wedge.dil _ _ (X.tail (station.orbit.psi
    (X.cons t (X.tail (station.orbit.ray t)))) - focus) = _
  rw [show X.cons t (X.tail (station.orbit.ray t)) = station.orbit.ray t from
    X.cons_tail (station.orbit.ray t)]
  rw [Aug.Play.ray, s.ok.solves.charts.psi_phi, X.tail_cons, sub_self]
  ext; simp [Wedge.dil]

namespace Snap

variable {c : ℋ Cast} {i : ℋ ℤ} {u} {z : Phase 3} (h : Snap c i u z)
  {t : ℋ ℝ}
include h

lemma finish : Cv (c.finish - mark i) (endTime flatStation.wide u z) :=
  (throughLimit.times h.time h.phase h.exits).1

lemma tail (d : StableAttractors.Follows (t - mark i) atBot) :
    Cv (c.sample t) (flatStation.wideZoom.label u u z) :=
  ((Supply.zoom i).tail (a := (c.u, c.u, c.z))
    (h.time.prodMk_nhds (h.time.prodMk_nhds h.phase)) d
    (h.exits.start.trans (by norm_num)) h.run.basin).val

variable {v} (d : Cv (t - mark i) v)
include d

lemma pose : Cv (c.pose t) (flow flatI 0 u v z) :=
  (throughLimit.jet h.time h.phase h.exits .inner d).val

lemma loc : Focus .inner i (c.pt t) (event v (flow flatI 0 u v z)) :=
  Focus.cons d (h.pose d).fst_nhds

lemma read {w : ℋ (Phase 3)} (f : Cv w (flow flatI 0 u v z)) :
    Cv (station.wideZoom.read c.u t w) (flatStation.wideZoom.sample u u z v) :=
  ((Supply.zoom i).read (a := (c.u, t, w)) (h.time.prodMk_nhds (d.prodMk_nhds f))).val

variable (le : Ev (t ≤ c.finish))
include le

lemma before : v ≤ endTime flatStation.wide u z :=
  le_of_tendsto_of_tendsto d h.finish (le.mono fun g => by simpa)

lemma neg (g : Ev (gap (station.H .inner) (c.pt t) ≤ design.δ/2)) :
    (flatStation.wideZoom.sample u u z v).2 0 < 0 := by
  have p := (h.loc d).gap_le (half_pos delta_pos).le g
  exact ((h.run.bounds v (h.before d le)).2.2.2 (p.trans (half_le_self delta_pos.le))).2.2

lemma away : ¬ Cv (dist (c.pt t) (station.orbit.ray t)) 0 := by
  intro close
  have pos : Cv (X.tail (station.orbit.ray t)) (flow flatI 0 u v z).1 := by
    simpa [event] using ((h.loc d).close close).tail
  have zero : (flatStation.wideZoom.sample u u z v).1 = 0 :=
    Cv.mem_closed (h.read d (pos.prodMk_nhds (h.pose d).snd_nhds)).fst_nhds
      (s := {0}) isClosed_singleton (solid.mono fun e => read_zero e _ _ _)
  have low := (h.run.bounds v (h.before d le)).1
  rw [zero, norm_zero] at low
  exact (inv_pos.mpr B_pos).not_ge low

omit d

lemma bounded_time {a : ℝ} (lo : Ev (a ≤ t - mark i)) :
    ∃ w, Cv (t - mark i) w := by
  let r := endTime flatStation.wide u z + 1
  have : Ev (t - mark i ∈ Icc a r) := by
    evt [lo, le, tend_le h.finish cv_const (lt_add_one _)] with lo le f
    exact ⟨lo, le_trans (by simpa) f⟩
  obtain ⟨w, -, c⟩ := exists_cv_mem isCompact_Icc this
  exact ⟨w, c⟩

include b in
lemma axis (lo : Ev (c.u - design.τ ≤ t)) :
    Ev (C⁻¹ ≤ dist (c.pt t) (station.orbit.ray t)) := by
  have : Ev (u-1-design.τ ≤ t - mark i) := by
    evt [lo, tend_le cv_const h.time (sub_one_lt _)] with lo f
    price only [lo, f]
  obtain ⟨w, d⟩ := h.bounded_time le this
  exact sep_test b (h.away d le)

lemma sample_limit :
    ∃ q, Cv (c.sample t) q ∧
      (Ev (gap (station.H .inner) (c.pt t) ≤ design.δ/2) → q.2 0 < 0) := by
  by_cases g : ∃ a : ℝ, Ev (a ≤ t - mark i)
  · obtain ⟨_, g⟩ := g
    obtain ⟨w, d⟩ := h.bounded_time le g
    exact ⟨_, h.read d (h.pose d), h.neg d le⟩
  · have : StableAttractors.Follows (t - mark i) atBot := tendsto_atBot.mpr fun a =>
      (Ev.not_iff.mpr (not_exists.mp g a)).mono fun e => le_of_not_ge e
    exact ⟨_, h.tail this, fun _ => h.run.basin.label_neg u⟩

include b in
lemma compact :
    Ev (‖c.sample t‖ ≤ C ∧
      (gap (station.H .inner) (c.pt t) ≤ design.δ / 2 →
        (c.sample t).2 0 ≤ -C⁻¹)) := by
  obtain ⟨q, cv, neg⟩ := h.sample_limit le
  refine (b.above cv.norm).and (Ev.imp_iff.mpr fun g => ?_)
  exact tend_le (coord_cv cv.snd_nhds 0) (by simpa using (inv_zero b).neg) (neg g)

end Snap

/-! ## Collect all margins -/

section

variable {c : ℋ Cast} (hc : Ev c.Ok)
include hc b

lemma axis :
    Ev (∀ t, ¬ c.Printing → t ≤ c.finish → c.u - design.τ ≤ t →
      C⁻¹ ≤ dist (c.pt t) (station.orbit.ray t)) := by
  refine Ev.forall_imp.mpr fun t np => Ev.imp_iff.mpr fun le => ?_
  obtain ⟨_, _, _, h⟩ := snap hc np
  exact Ev.imp_iff.mpr (h.axis b le)

lemma compact :
    Ev (∀ t, ¬ c.Printing → t ≤ c.finish →
      ‖c.sample t‖ ≤ C ∧
      (gap (station.H .inner) (c.pt t) ≤ design.δ / 2 →
        (c.sample t).2 0 ≤ -C⁻¹)) := by
  refine Ev.forall_imp.mpr fun t np => Ev.imp_iff.mpr fun le => ?_
  obtain ⟨_, _, _, h⟩ := snap hc np
  exact h.compact b le

lemma flight : Ev (c.Flight C) := by
  have x : Ev (∀ a ∈ levels, c.Exit a C) :=
    Ev.forall_imp.mpr fun _ => exit b hc
  have f : Ev (∀ t, c.Has t → ∀ y ∈ readPatch, C⁻¹ ≤ dist (c.pt t) y) :=
    Ev.forall_imp.mpr fun _ ht =>
      Ev.forall_imp.mpr fun _ => fir b hc ht
  have k := knots b (hc.mono fun g => stump g)
  evt [hc, field, x, f, k, axis b hc, compact b hc, b (pins.speed .inner)]
    with hc e x f k a cp speed
  refine ⟨hc, k, launch c, basept c, e.unit hc, e.has hc,
    e.guide hc, e.rule_cast hc, e.brief hc, e.run hc, x _,
    e.past hc, f _, a _, cp _, fun t s => ?_⟩
  have tr : Track stationI c.pose := e.track (e.exits hc).1 .inner
  have z := mul_le_mul_of_nonneg_right speed (dist_nonneg (x := t) (y := s))
  have d := ((e.pace .inner).lip tr t s).trans z
  rw [Prod.dist_eq, max_le_iff] at d
  exact ⟨((e.pace .inner).loc tr t s).trans z, d.2⟩

end

include b in
lemma all : Ev (Atlas C) := by
  have f : Ev (∀ c : Cast, c.Ok → c.Flight C) :=
    Ev.forall_imp.mpr fun _ => flight b
  have k : Ev (∀ x : Knot, x.Ok → x.Local C) :=
    Ev.forall_imp.mpr fun _ => knots b
  have l : Ev (∀ y : Lens, y.Ok → y.Placed C) :=
    Ev.forall_imp.mpr fun _ => placed b
  evt [field, f, k, l, arrivals b, honest b, b.pos] with e f k l a h p
  exact ⟨p, Seated.span, e.wf, k _, e.shift_knot, l _, e.echoLens, f _, e.echo,
    a _ _, fun g => e.link g h, e.track_ok⟩

lemma margins : ∃ C : ℝ, Ev (Atlas C) := by
  obtain ⟨c, -, a⟩ := Buffers.buffer (P := Atlas) (fun _ => all)
  exact ⟨c, a⟩

end Linework

end

-- end internal

open scoped Tactic.Generic

/-- Installation certificates with ordinary margins. -/
public theorem atlas : Usually (∃ C : ℝ, Ev (Atlas C)) := /-impl-/ by
  generic ep =>
    let := demand% Linework.stock
    exact Linework.margins

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit
