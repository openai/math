module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.PinnedWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank.Pilot -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMarkGap

-- internal

/-!
# The sink pole in the arena

[V] M4–5, horizon geometry used to eliminate activity on H:

* `World.attract`: if the (closed) ink set touches the horizon away from the source axis,
  and one can always keep advancing along causal curves from there, then the ink
  accumulates to the sink.
* Conversely we will exclude ink at the sink. For this, two geometric tools:
  the sink stays away from the rough beams;
  small caps on H around it have a strict return margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false

noncomputable section

open Aug Focus Cyl Ray Set Filter Topology

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} [c.Ready] {S : Orbit}
  (h : World v K p)
  (hs : NorthSouth (j.root.G .inner) j.root.L (j.root.H .inner) j.root.mark.orbit S)

/-- The sink event at time `t`, in aligned coordinates. -/
@[expose] public def south (j : Job c) (S : Orbit) (t : ℝ) := j.base.psi (event t (S.p t))

omit [c.Ready] in
public theorem south_time (t) : south j S t 0 = t := /-impl-/ by simp [south, event]

-- begin internal

open Flank

def Rim (j : Job c) := {x | j.root.airGap x = 0}

/-- Azimuth: angular position in the lab frame, transported to time t. -/
def azi (j : Job c) (t : ℝ) (x : X 4) :=
  horFlow .inner (j.root.G .inner) (j.root.H .inner)
    (x 0) t (j.root.orbit.phi x).tail

/-! ## Following horizon generators -/

namespace World
include h

variable {x y : X 4} {a t : ℝ}

lemma radius (hx : x ∈ Rim j) : (j.root.orbit.phi x).tail ≠ 0 :=
  len_pos.mp (lt_trans (by norm_num)
    ((Geo.good h).horTwo.rad_mem (x := j.root.orbit.phi x) trivial hx).1)

lemma az_mem (hx : x ∈ Rim j) (t) : azi j t x ∈ shell 3 :=
  (Geo.good h).horTwo.flow_mem (Geo.good h).sideTwo _ _ (h.radius hx)

lemma az_flow (hx : x ∈ Rim j) (a t) :
    horFlow .inner (j.root.G .inner) (j.root.H .inner) a t (azi j a x) = azi j t x :=
  (Geo.good h).horTwo.flow_trans (Geo.good h).sideTwo _ _ _ (h.radius hx)

lemma now (hx : x ∈ Rim j) : azi j (x 0) x = ang (j.root.orbit.phi x).tail :=
  (Geo.good h).horTwo.flow_self trivial (h.radius hx)

lemma az_cont (hx : x ∈ Rim j) (t) : ContinuousAt (azi j t) x := by
  have ha : ContinuousAt (fun z => (z 0, t, (j.root.orbit.phi z).tail)) x :=
    (continuous_apply 0).continuousAt.prodMk (continuousAt_const.prodMk
      (X.continuous_tail.continuousAt.comp ((Geo.charts h).phi_reg x).continuousAt))
  have cv := Tendsto.comp
    ((Geo.good h).horTwo.reg_flow (Geo.good h).sideTwo (x 0) t (h.radius hx)).continuousAt ha
  exact cv

lemma az_point (hx : x ∈ Rim j) :
    j.root.orbit.psi (X.cons (x 0) (horPos (j.root.H .inner) (x 0) (azi j (x 0) x))) = x := by
  rw [h.now hx, ← j.root.orbit.phi_time x, (Geo.good h).horTwo.pos_ang,
    (Geo.good h).horTwo.pos_eq trivial hx, X.cons_tail, (Geo.charts h).psi_phi]

/-- Same azimuth implies same event at a given time. -/
lemma az_inj (hx : x ∈ Rim j) (hy : y ∈ Rim j) (te : x 0 = y 0)
    (he : azi j t x = azi j t y) : x = y := by
  refine (h.az_point hx).symm.trans (Eq.trans ?_ (h.az_point hy))
  rw [← h.az_flow hx t, ← h.az_flow hy t, he, te]

/-- Causal motion on the horizon preserves azimuth. -/
lemma az_le (hx : x ∈ Rim j) (hy : y ∈ Rim j) (hl : (spacetime j.G).Le x y) (t) :
    azi j t x = azi j t y := by
  have lab : (spacetime (j.root.G .inner)).Le (j.root.orbit.phi x) (j.root.orbit.phi y) :=
    h.toLab hl
  have e := (Geo.good h).horTwo.barrier_angle (Geo.good h).sideTwo lab hx hy
  rw [← h.now hx, ← h.now hy, Play.phi_time, Play.phi_time, h.az_flow hx] at e
  rw [← h.az_flow hx (y 0), ← e, h.az_flow hy]

-- Current azimuth shared at corresponding echo time.

lemma shifted (hx : x ∈ Rim j) (n : ℤ) (te : j.echo n x 0 = t) :
    j.echo n x ∈ Rim j ∧ azi j t (j.echo n x) = azi j (x 0) x := by
  have hy : j.echo n x ∈ Rim j := (Geo.echo_gap h n).trans hx
  have e : j.root.orbit.phi (j.echo n x) = j.echo n (j.root.orbit.phi x) :=
    (Geo.charts h).phi_shift n x
  exact ⟨hy, by rw [← te, h.now hx, h.now hy, e, Job.echo_tail]⟩

lemma sheet {I : Set ℝ} (hI : IsCompact I) :
    IsCompact (Rim j ∩ {x | x 0 ∈ I}) := by
  have hc : IsClosed (Rim j) := by
    have he : (Rim j)ᶜ = {x | j.root.airGap x < 0} ∪ {x | 0 < j.root.airGap x} :=
      Set.ext fun _ => ne_iff_lt_or_gt
    rw [← isOpen_compl_iff, he]
    exact (Geo.good h).airGap_open.union (Geo.good h).airGap_outer_open
  refine (slab_compact hI).of_isClosed_subset
    (hc.inter (hI.isClosed.preimage (continuous_apply 0))) ?_
  exact fun x hx => ⟨interior_subset ((Geo.good h).airGap_tube (le_of_eq hx.1)), hx.2⟩

-- If advancing from the horizon but still inside, we are on the horizon.

lemma barrier (hx : x ∈ Rim j) (hl : (spacetime j.G).Le x y) (hy : j.root.airGap y ≤ 0) :
    y ∈ Rim j := by
  have l : (1 : ℕ∞) ≤ 2 := by decide
  have hx' : gap (j.root.H .inner) (j.base.phi x) = 0 := hx
  have hy' := ((Geo.good h).horTwo.of_le l).barrier_le
    ((Geo.good h).sideTwo.of_le l) (h.toLab hl) (by rw [hx', mul_zero])
  apply hy.antisymm
  change 0 ≤ gap (j.root.H .inner) (j.base.phi y)
  simpa [Side.sign] using hy'

/-! ## The North and South generators -/

include hs

lemma north_pos (s t) :
    X.cons s focus ∈ Rim j ∧ azi j t (X.cons s focus) = j.root.mark.orbit.ang t := by
  have hx : X.cons s focus ∈ Rim j := (Geo.good h).airGap_focus s
  refine ⟨hx, ?_⟩
  rw [← h.az_flow hx _ t, h.now hx, ← Geo.mark h, event, X.tail_cons, X.cons_zero]
  exact hs.north.hor hs.liftN s t

lemma north (hx : x ∈ Rim j) (t) :
    x ∈ j.D.punct ↔ azi j t x ≠ j.root.mark.orbit.ang t := by
  obtain ⟨hy, e⟩ := h.north_pos hs (x 0) t
  change x.tail ≠ j.D.o ↔ _
  rw [Geo.center h]
  refine not_congr ⟨fun he => ?_, fun he => ?_⟩
  · rwa [← he, X.cons_tail] at e
  · simpa using congrArg X.tail (h.az_inj hx hy rfl (he.trans e.symm))

lemma south_pos (s t) :
    south j S s ∈ Rim j ∧ azi j t (south j S s) = S.ang t := by
  have e : j.root.orbit.phi (south j S s) = event s (S.p s) := (Geo.charts h).phi_psi _
  have hy : south j S s ∈ Rim j := by
    change gap (j.root.H .inner) (j.root.orbit.phi _) = 0
    rw [e]
    exact hs.liftS.gap_eq_zero (Geo.good h).horTwo s
  refine ⟨hy, ?_⟩
  rw [← h.az_flow hy _ t, h.now hy, e, event, X.tail_cons, south_time]
  exact hs.south.hor hs.liftS s t

lemma identify (hx : x ∈ Rim j) (he : azi j t x = S.ang t) (te : x 0 = a) :
    x = south j S a :=
  have hy := h.south_pos hs a t
  h.az_inj hx hy.1 (te.trans (south_time _).symm) (he.trans hy.2.symm)

end World

-- end internal

include h hs

/-- Attraction to the sink. For ink set U the extend hypothesis
comes from short reach iterated by compactness. -/
public theorem World.attract {U : Set (X 4)}
    (hc : IsClosed U) (hp : ∀ n, MapsTo (j.echo n) U U)
    (hi : ∀ {x}, x ∈ U → j.root.airGap x ≤ 0)
    {x} (off : x ∈ j.D.punct) (he : j.root.airGap x = 0)
    (extend : (∀ y ∈ U, (spacetime j.G).Le x y → y ∈ j.D.punct) →
      ∀ t, x 0 ≤ t → ∃ y ∈ U, y 0 = t ∧ (spacetime j.G).Le x y)
    (t : ℝ) : south j S t ∈ U := /-impl-/ by
  change x ∈ Rim j at he
  have away := (h.north hs he t).mp off
  -- Can keep advancing: we stay on this generator, away from the axis.
  replace extend := extend fun y hy hl => by
    have hy := h.barrier he hl (hi hy)
    rwa [h.north hs hy t, ← h.az_le he hy hl]
  let R := Rim j ∩ {y | y 0 ∈ ({t} : Set ℝ)} ∩ U
  -- It suffices to realize the sink azimuth in U on this slice.
  suffices S.ang t ∈ azi j t '' R by
    obtain ⟨y, hy, eq⟩ := this
    exact h.identify hs hy.1.1 eq hy.1.2 ▸ hy.2
  have cp : IsCompact R := (h.sheet isCompact_singleton).inter_right hc
  have image := cp.image_of_continuousOn (fun y hy => (h.az_cont hy.1.1 t).continuousWithinAt)
  -- For this, use attraction (`late`). For all large n, the angle
  -- forwarded to t + nL is realized: take y from extend and bring
  -- it back to time t by periodicity.
  apply image.isClosed.mem_of_tendsto (hs.late h.positive (h.az_mem he t) away)
  have top := tendsto_atTop_add_const_left _ t
    (tendsto_natCast_atTop_atTop.atTop_mul_const h.positive)
  filter_upwards [top.eventually (eventually_ge_atTop (x 0))] with n hn
  obtain ⟨y, hy, te, hl⟩ := extend _ hn
  have ey := h.barrier he hl (hi hy)
  have te' : j.echo (-n) y 0 = t := by simp [Job.echo_time, te]
  obtain ⟨ey', eq⟩ := h.shifted ey (-n) te'
  exact ⟨_, ⟨⟨ey', te'⟩, hp _ hy⟩, by rw [eq, h.az_flow he, h.az_le he ey hl, te]⟩

/-! ## Clean sink -/

namespace World

-- begin internal

lemma echo_south (t : ℝ) (n : ℤ) : j.echo n (south j S t) = south j S (t + n * j.root.L) := by
  have te : j.echo n (south j S t) 0 = t + n * j.root.L := by rw [Job.echo_time, south_time]
  have hst := h.south_pos hs t t
  obtain ⟨hx, eq⟩ := h.shifted hst.1 n te
  exact h.identify hs hx (eq.trans (by
    rw [south_time, hst.2, ← zsmul_eq_mul, hs.south.ang_periodic.zsmul n t])) te

/-- No beam line crosses the sink: its angular crossing label would
be the sink label, violating defensibility. -/
lemma no_cross (i : j.Id) (t : ℝ) : south j S t ∉ Geo.line j i := by
  intro hx
  have ht : t ≤ (j.beam i).hi := (south_time t) ▸ hx.1
  have he : j.root.land (j.tv i) (Geo.aim j i) t = south j S t := by
    simpa only [south_time] using Geo.arc_eq h hx
  have seg := h.guard.segment h.deck ((h.guard.beam i).center.center (Geo.width h)) ht
  have pilot := Geo.pilot h i
  have hm := h.south_pos hs t 0
  have time := (pilot.land_eq (u := t) (Geo.good h)
    ⟨seg.flows, fun u hu => (interior_subset (seg.stays u hu)).1⟩).mp (he.symm ▸ hm.1)
  have eq := pilot.land_label (Geo.good h) time
  rw [he] at eq
  apply h.guard.defensible.pole i
  change j.root.airCross (j.tv i) (Geo.aim j i) ∈ _
  rw [eq, (Geo.good h).poles_eq hs]
  exact Or.inr (by simpa only [azi, south_time, mem_singleton_iff] using hm.2)

-- end internal

/-- The sink generator stays in the clean region. -/
public theorem clean_south (t : ℝ) : south j S t ∈ clean j := /-impl-/ by
  obtain ⟨hx, eq⟩ := h.south_pos hs t t
  have off := (h.north hs hx t).mpr (eq.trans_ne (hs.distinct t).symm)
  refine ⟨Geo.nest h (le_of_eq hx) off, ?_⟩
  rintro ⟨i, n, hi⟩
  rw [h.echo_south hs] at hi
  exact h.no_cross hs _ _ hi

public theorem south_periodic :
    Function.Periodic (fun t => (south j S t).tail) j.root.L := /-impl-/ by
  intro t
  have e := h.echo_south hs t 1
  simp only [Int.cast_one, one_mul] at e
  exact (congrArg X.tail e.symm).trans (j.echo_tail ..)

public theorem south_cont : Continuous (south j S) := /-impl-/ by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hc : ContinuousAt (fun t => event t (S.p t)) t := by
    simpa only [hs.south.flow] using (hs.south.flows 0 t).event_deriv.continuousAt
  exact ((Geo.charts h).psi_reg _).continuousAt.comp hc

end World

/-! ## Returning caps -/

/-- Buffers for tracing the pole from 0 to T. Compact caps on the horizon
indexed by time and angular size. At a step, all horizon reachable from
the current cap fits with margin in a bigger cap. At return, even the
big cap fits inside the small initial cap (relative to the horizon). -/
public structure Caps (j : Job c) (S : Orbit) (T : ℝ) (U : Set (X 4)) where
  cap : ℝ → ℝ → Set (X 3)
  lo : ℝ
  hi : ℝ
  lt : lo < hi
  compact (t r : ℝ) : IsCompact (cap t r)
  stays {t r : ℝ} : t ∈ Icc 0 T → r ≤ hi → ∀ x ∈ cap t r, X.cons t x ∈ U
  reach {r R : ℝ} : r < R → ∀ a t, ∀ᶠ x in 𝓝ˢ (cap a r),
    ∀ y, j.root.airGap (X.cons t y) = 0 →
      (spacetime j.G).Le (X.cons a x) (X.cons t y) → y ∈ cap t R
  seed : (south j S 0).tail ∈ cap T hi
  seam : ∀ᶠ x in 𝓝ˢ (cap T hi),
    X.cons 0 x ∈ U ∧ (j.root.airGap (X.cons 0 x) = 0 → x ∈ cap 0 lo)

-- begin internal

def offset (j : Job c) (S : Orbit) (x : X 4) : ℝ := dist (azi j 0 x) (S.ang 0)

-- Azimuth sector as measured at time zero.

def cap (j : Job c) (S : Orbit) (t r : ℝ) :=
  {x | X.cons t x ∈ Rim j ∧ offset j S (X.cons t x) ≤ r}

namespace World

omit hs

lemma offset_cont {x : X 4} (hx : x ∈ Rim j) : ContinuousAt (offset j S) x :=
  (h.az_cont hx 0).dist continuousAt_const

lemma compact_cap (t r : ℝ) : IsCompact (cap j S t r) := by
  let B := Rim j ∩ {x | x 0 ∈ ({t} : Set ℝ)}
  have cp : IsCompact B := h.sheet isCompact_singleton
  have e : cap j S t r = X.tail '' (B ∩ offset j S ⁻¹' Iic r) := by
    ext x
    constructor
    · exact fun hx => ⟨_, ⟨⟨hx.1, rfl⟩, hx.2⟩, X.tail_cons ..⟩
    · rintro ⟨y, ⟨⟨hy, te⟩, hd⟩, rfl⟩
      change y 0 = t at te
      simp only [cap, mem_ofPred_eq, ← te, X.cons_tail]
      exact ⟨hy, hd⟩
  rw [e]
  have cont : ContinuousOn (offset j S) B :=
    fun x hx => (h.offset_cont hx.1).continuousWithinAt
  exact (cp.of_isClosed_subset (cont.preimage_isClosed_of_isClosed cp.isClosed isClosed_Iic)
    inter_subset_left).image X.continuous_tail

-- At a limit point of the cap, horizon reach preserves azimuth.
-- Use closed causality; test at nearstandard events.

lemma reach {r R : ℝ} (hr : r < R) (a t : ℝ) :
    ∀ᶠ x in 𝓝ˢ (cap j S a r),
      ∀ y, X.cons t y ∈ Rim j →
        (spacetime j.G).Le (X.cons a x) (X.cons t y) → y ∈ cap j S t R := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => eventually_of_follows fun z hz =>
    Ev.forall_iff.mpr fun y => Ev.imp_iff.mpr fun hy => Ev.imp_iff.mpr fun le => ?_
  obtain ⟨y₀, ⟨hm, -⟩, cv⟩ := exists_cv_mem (h.sheet (isCompact_singleton (x := t)))
    (hy.mono fun hy => ⟨hy, rfl⟩)
  have cx : Cv (X.cons a z) (X.cons a x) :=
    Cv.post (tendsto_const_nhds.prodMk_nhds hz) X.continuous_cons.continuousAt
  have hl := Cv.mem_closed (cx.prodMk_nhds cv) (Geo.closed_le h) le
  have hd : offset j S y₀ < R := by
    rw [offset, ← h.az_le hx.1 hm hl]
    exact hx.2.trans_lt hr
  exact hy.and ((cv.post (h.offset_cont hm)).eventually (ge_mem_nhds hd))

include hs

variable {T : ℝ} {U : Set (X 4)}

/-- Small caps stay near the pole throughout the time interval. -/
lemma stays (hu : IsOpen U) (hm : ∀ t ∈ Icc 0 T, south j S t ∈ U) :
    ∀ᶠ θ in 𝓝 (S.ang 0), ∀ x ∈ Rim j, x 0 ∈ Icc 0 T → azi j 0 x = θ → x ∈ U := by
  let F := (Rim j ∩ {x | x 0 ∈ Icc 0 T}) ∩ Uᶜ
  have cp : IsCompact F := (h.sheet isCompact_Icc).inter_right hu.isClosed_compl
  have im : IsCompact (azi j 0 '' F) := cp.image_of_continuousOn
    (fun x hx => (h.az_cont hx.1.1 _).continuousWithinAt)
  have no : S.ang 0 ∉ azi j 0 '' F := by
    rintro ⟨x, ⟨⟨hx, ht⟩, hn⟩, eq⟩
    apply hn
    rw [h.identify hs hx eq rfl]
    exact hm _ ht
  filter_upwards [im.isClosed.isOpen_compl.mem_nhds no] with θ hn x hx ht eq
  by_contra hnu
  exact hn ⟨x, ⟨⟨hx, ht⟩, hnu⟩, eq⟩

/-- Whole-lap return on angles has tiny derivative at the sink.
Thus on some (lap-count dependent) neighborhood get a contraction. -/
lemma margin :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ θ in 𝓝 (S.ang 0),
      dist (horFlow .inner (j.root.G .inner) (j.root.H .inner) 0 (n * j.root.L) θ) (S.ang 0) ≤
        1/2 * dist θ (S.ang 0) := by
  obtain ⟨b, hb, B, e⟩ := hs.hyperS
  have top := tendsto_natCast_atTop_atTop.atTop_mul_const h.positive
  have decay := (Real.tendsto_exp_atBot.comp (top.const_mul_atTop_of_neg hb)).const_mul B
  rw [mul_zero] at decay
  filter_upwards [decay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with n hn
  let T := n * j.root.L
  let A := horFlow .inner (j.root.G .inner) (j.root.H .inner)
  have hb : ‖fderiv ℝ (A 0 T) (S.ang 0)‖ < 1/2 :=
    (e 0 T (mul_nonneg (Nat.cast_nonneg _) h.positive.le)).trans_lt (by rw [sub_zero]; exact hn)
  have reg := (Geo.good h).horTwo.reg_flow (Geo.good h).sideTwo 0 T
    (ne_zero_of_mem_shell (hs.liftS 0).1)
  have hd : CAt 1 (A 0 T) (S.ang 0) :=
    reg.comp (f := fun θ => ((0 : ℝ), T, θ)) _ (by fun_prop)
  obtain ⟨s, hn, lip⟩ := (hd.hasStrictFDerivAt (by simp)).exists_lipschitzOnWith_of_nnnorm_lt
    ⟨1/2, by norm_num⟩ hb
  have e : A 0 T (S.ang 0) = S.ang 0 := by
    unfold A
    rw [hs.south.hor hs.liftS]
    simpa [T, nsmul_eq_mul] using hs.south.ang_periodic.nsmul n 0
  filter_upwards [hn] with θ hθ
  simpa only [e] using! lip.dist_le_mul _ hθ _ (mem_of_mem_nhds hn)

end World

-- end internal

/-- Over sufficiently many (whole) laps, we can fit returning caps within
any prescribed neighborhood of the sink trajectory. -/
public theorem World.caps :
    ∀ᶠ n : ℕ in atTop, ∀ U : Set (X 4), IsOpen U →
      (∀ t ∈ Icc 0 (n * j.root.L), south j S t ∈ U) →
      Nonempty (Caps j S (n * j.root.L) U) := /-impl-/ by
  filter_upwards [h.margin hs] with n margin U hu hm
  let T := n * j.root.L
  have z : 0 ∈ Icc 0 T := ⟨le_rfl, mul_nonneg (Nat.cast_nonneg _) h.positive.le⟩
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (margin.and (h.stays hs hu hm))
  have stay {t s} (ht : t ∈ Icc 0 T) (hs : s ≤ r) (x) (hx : x ∈ cap j S t s) :
      X.cons t x ∈ U :=
    (hr' (hx.2.trans hs)).2 _ hx.1 ht rfl
  -- Over these laps, angles within r come back within r/2.
  -- Leave slack for strict containment.
  obtain ⟨l, hl, lt⟩ := exists_between (show r/2 < r by linarith only [hr])
  refine ⟨cap j S, l, r, lt, h.compact_cap, stay, h.reach, ?_, ?_⟩
  · have e : X.cons T (south j S 0).tail = south j S T := by
      have e : (south j S T).tail = (south j S 0).tail := by
        simpa [nsmul_eq_mul] using (h.south_periodic hs).nsmul n 0
      rw [← e]
      simpa only [south_time] using X.cons_tail (south j S T)
    obtain ⟨hx, he⟩ := h.south_pos hs T 0
    rw [cap, mem_ofPred_eq, e]
    exact ⟨hx, by simpa [offset, he] using hr.le⟩
  · refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
    -- At x itself (in the final cap), rebase to zero and use contraction.
    -- Then it's a neighborhood property by continuity of azimuth there.
    have e : j.echo (-n) (X.cons T x) = X.cons 0 x := by
      simp [Job.echo, ← X.cons_add, T]
    have eq := h.shifted hx.1 (-n) (t := 0) (by rw [e, X.cons_zero])
    rw [e, X.cons_zero] at eq
    have hd : offset j S (X.cons 0 x) < l := by
      rw [offset, eq.2, ← h.az_flow hx.1 0]
      apply (hr' hx.2).1.trans_lt
      rw [one_div_mul_eq_div]
      exact (div_le_div_of_nonneg_right hx.2 (by norm_num)).trans_lt hl
    have tend : Tendsto (X.cons 0) (𝓝 x) (𝓝 (X.cons 0 x)) :=
      (X.continuous_cons.comp (continuous_const.prodMk continuous_id)).continuousAt
    filter_upwards [tend.eventually (hu.mem_nhds (stay z lt.le _ ⟨eq.1, hd.le⟩)),
      tend.eventually ((h.offset_cont eq.1).eventually (ge_mem_nhds hd))]
      with y hy hd
    exact ⟨hy, fun he => ⟨he, hd⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
