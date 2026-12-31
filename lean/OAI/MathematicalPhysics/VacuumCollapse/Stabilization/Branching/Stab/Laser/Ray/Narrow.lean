module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.Crew
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray

open scoped Names

open_stabilization_methods

/-!
# Narrowing and reading lanes

Cf. Hk5, V.K1.3 and Xn2.2. We select lane widths for finite
collections of nodes. Start with a `Roster`: echo-separated
central rays including vertices and crossings, through the
whole stage. Different nodes must be separated even in their
asymptotic comoving positions. Narrowing yields a `Route`.

* Compact alternative for tracing endpoints (`prospect`):
  finite limit (still tracing the corresponding ray), or
  a deep reading in the wake of that same ray.
* Narrowing: possible meetings must synchronize echoes,
  in the finite as well as the deep regime. Then we have
  uniqueness except at the vertex—in the deep case we invoke
  the comoving jet result specifically for this uniqueness.
* The narrowing controls echoes through the cap and a little
  beyond it (while individual regularity and rank are used
  through the cap). We also keep track of diamond separation
  and collision clearance.
* We give the result in a form (`Roster.initiate`) useful for
  further width requirements such as avoidance of protected webs.

After narrowing we read the lanes:

* `Route.full`: fleet geometry, finite-regularity theory.
* `Route.core`: full regularity through wedges.
* `Route.trip`: comoving chart comparison at arbitrary depth; cf. V.H5.
* `Route.fees`: choose tail cost and clearance margin.
* `Route.rendezvous`: upper semicontinuity for echo incidence.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Ray

open Set Filter Branching.Stab.Port SmoothBranching.Stab.Port Cal SmoothBranching.Cyl _root_.Frame SmoothBranching.Frame SmoothBranching.Bichar SmoothBranching.Geometry Branching.Wedge SmoothBranching.Wedge SmoothBranching.Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

variable {θ : Turf} {φ : Farm} {R : ℝ} {s : Show φ.θ}

local notation "S" => s.site.shell

/-! ## Echo synchronization -/

lemma tick_add {g : Shell} (j k : ℤ) : tick g (j + k) = tick g j + tick g k := by
  simp [tick, ← tx_add, add_mul]

@[simp] lemma sp_tick {g : Shell} (j : ℤ) : sp (tick g j) = 0 := sp_tx ..

@[simp] lemma radius_tick {g : Shell} (j : ℤ) (x) : radius (x + tick g j) = radius x := by
  simp [radius, sp_add]

lemma ofI_tick {g : Shell} (x) (k : ℤ) :
    ofI (x + tick g k) = Real.exp (-(k * g.P)) • ofI x := by
  rw [← tx_sp x, tick, ← tx_add, add_zero, ← ofI_shift, sub_neg_eq_add]

section
variable {k : Hy ℤ}

lemma stable {a P : ℝ} (hk : Near (𝓝 a) (k * P)) (hp : P ≠ 0) :
    ∃ j : ℤ, Ev (k = j) := by
  have h : Near (𝓝 (a / P)) (Int.cast k) := by
    simpa only [mul_div_cancel_right₀ _ hp] using hk.div (.const _) hp
  have e := Int.isClosedEmbedding_coe_real
  obtain ⟨j, eq⟩ := h.closed e.isClosed_range (.of_forall (mem_range_self _))
  rw [← eq] at h
  have q : Near (𝓝 j) k := e.isEmbedding.tendsto_nhds_iff.mpr h.tendsto
  exact ⟨_, q.open (isOpen_discrete {j}) rfl⟩

lemma Atlas.synchronize {g : Shell} (h : Atlas φ R g)
    {x y : V 4} {u v : Hy (V 4)} (hx : Near (𝓝 x) u) (hy : Near (𝓝 y) v)
    (e : Ev (u + tick g k = v)) :
    ∃ j : ℤ, Ev (k = j) ∧ x + tick g j = y := by
  have t : Near (𝓝 (y 0 - x 0)) (k * g.P) :=
    ((hy.apply 0).sub (hx.apply 0)).congr (e.mono fun h => by
      rw [← h, Pi.add_apply, add_sub_cancel_left]; rfl)
  obtain ⟨j, hj⟩ := stable t h.period.ne'
  refine ⟨_, hj, (hx.add (.const _)).eq_of_eq hy ?_⟩
  filter_upwards [hj, e] with i h h'
  rwa [← h]

/-- Echo action on pages (matching the sign of the spacetime tick). -/
def blow (s : Show θ) (j : ℤ) (a : V 3) : V 3 :=
  s.rates.dil (-(j * s.site.shell.P)) * a

def notch (s : Show θ) (a : V 3) : ℝ :=
  -Real.log (s.rates.rho (sp a)) / s.rates.κ

namespace Crew

variable (c : Crew φ R s) {a b : V 3}
include c

lemma notch_cont (ha : sp a ≠ 0) : ContinuousAt (notch s) a :=
  (((c.weights.continuous_rho.comp continuous_sp).continuousAt.log
    (c.weights.rho_pos ha).ne').neg).div_const _

lemma notch_blow (ha : sp a ≠ 0) (j : ℤ) :
    notch s (blow s j a) = notch s a + j * (S).P := by
  have r := c.rates.κ_pos.ne'
  unfold notch blow
  rw [← c.weights.scale_exp]
  rw [show s.rates.rho (sp (_ * a)) = _ from c.weights.rho_scale (Real.exp_pos _) (sp a),
    Real.log_mul (Real.exp_pos _).ne' (c.weights.rho_pos ha).ne', Real.log_exp]
  field_simp
  ring

lemma blow_fix (ha : sp a ≠ 0) {j : ℤ} (e : blow s j a = a) : j = 0 := by
  have he := c.notch_blow ha j
  rw [e] at he
  simpa [c.period.ne'] using he.symm

lemma synchronize_blow {u v : Hy (V 3)} (ha : Near (𝓝 a) u) (hb : Near (𝓝 b) v)
    (pa : sp a ≠ 0) (pb : sp b ≠ 0) (e : Ev (blow s k u = v)) :
    ∃ j : ℤ, Ev (k = j) ∧ blow s j a = b := by
  have h : Near (𝓝 (notch s b - notch s a)) (k * (S).P) := by
    refine ((hb.map_nhds (c.notch_cont pb)).sub (ha.map_nhds (c.notch_cont pa))).congr ?_
    filter_upwards [e, (ha.map_nhds continuous_sp.continuousAt).ev_ne (.const _) pa]
      with i h hu
    rw [← h, c.notch_blow hu, add_sub_cancel_left]
  obtain ⟨j, hj⟩ := stable h c.period.ne'
  refine ⟨_, hj, ((Near.const _).mul ha).eq_of_eq hb ?_⟩
  filter_upwards [hj, e] with i h h'
  rw [← h]
  exact h'

lemma unwind_tick (x) (j : ℤ) :
    sp (unwind s.toTake (x + tick S j)) = blow s j (sp (unwind s.toTake x)) := by
  rw [sp_unwind, c.coord_per, sp_unwind, blow, ← mul_assoc, ← s.rates.dil_add,
    tick, Pi.add_apply, tx_zero, neg_add_rev]

end Crew

lemma Wake.synchronize (c : Crew φ R s) {a b} {x y : Hy (V 4)}
    (hx : Wake s a x) (hy : Wake s b y) (e : Ev (x + tick S k = y)) :
    ∃ j : ℤ, Ev (k = j) ∧ blow s j a = b :=
  c.synchronize_blow hx.space hy.space hx.angle hy.angle
    (e.mono fun h => by rw [← h, c.unwind_tick])

lemma Wake.only_source (c : Crew φ R s) {a v} {x y : Hy (V 4)}
    (hx : Wake s a x) (hy : Near (𝓝 v) y) (e : Ev (x + tick S k = y)) :
    v ∈ source S := by
  apply (c.coord_zero _).mp
  exact (hy.map_nhds c.coord_cd.continuous.continuousAt).eq_of_eq (hx.coord c)
    (e.mono fun h => by rw [← h, c.coord_per])

end

/-! ## Prospects -/

/-- Strictly on incoming ray. -/
def Inbound (g : Shell) (z : Sky) (x : V 4) : Prop :=
  Via g.i chamber z x ∧ x 0 < z.t

section
open SmoothBranching.Extensions

variable {l : Ray.Label} {u : Hy Ray.Label}

lemma Label.deep (hu : Near (𝓝 l) u) {t : Hy ℝ} (ht : Near atBot t) :
    Deep l.flat (Label.pack u t) :=
  ⟨ht, (hu.map_nhds (continuous_fst.tx continuous_snd).continuousAt).congr
    (.of_forall (sp_tx ..).symm)⟩

lemma arrival₀_initial (s : Show θ) (A : Ray.Label → Sky) (l : Ray.Label) :
    sp (arrival₀ s A (tx 0 l.flat)) = pageSpot s A l := by
  change sp (arrival₀ s A (l.pack _)) = _
  rw [arrival₀, sp_tx, Label.unpack_pack]

lemma arrival_via (s : Show θ) (A : Ray.Label → Sky) {x} (h : Via s.site.i chamber (A l) x) :
    arrival s A (l.pack (x 0)) = unwind s.toTake x := by
  rw [arrival, Label.unpack_pack, Label.pack_time, at_via h]

lemma Deep.congr {a} {u v : Hy (V 4)} (h : Deep a u) (e : Ev (u = v)) : Deep a v :=
  ⟨h.time.congr (e.mono fun w => congrFun w _), h.space.congr (e.mono fun w => congrArg sp w)⟩

namespace Crew

variable (c : Crew φ R s) {A : Ray.Label → Sky} (p : Spray φ R s.site.shell A l)
  (hu : Near (𝓝 l) u) {x : Hy (V 4)}

include c p

lemma angle : sp (pageSpot s A l) ≠ 0 :=
  (c.compass.mark p.toNav).angle_ne

include hu

lemma wake (hx : Ev (Via s.site.i chamber (A u) x)) (ht : Near atBot (x 0)) :
    Wake s (pageSpot s A l) x := by
  have d := (c.drift p).deep (Label.deep hu ht)
  rw [arrival₀_initial] at d
  exact ⟨d.congr (hx.mono fun h => arrival_via s A h), c.angle p⟩

lemma deep_meet {v : Hy Ray.Label} (hv : Near (𝓝 l) v)
    (h : Ev (Via s.site.i chamber (A u) x)) (h' : Ev (Via s.site.i chamber (A v) x))
    (ht : Near atBot (x 0)) :
    Ev (u = v) := by
  refine ((c.drift p).inj (Label.deep hu ht) (Label.deep hv ht) ?_).mono fun he => by
    simpa only [Label.unpack_pack] using congrArg Label.unpack he
  filter_upwards [h, h'] with i h h'
  rw [arrival_via s A h, arrival_via s A h']

variable (hx : Ev (Trace s.site.shell (A u) x)) {w : Hy ℝ}
  (hw : Near (𝓝 R) w) (hr : Ev (radius x ≤ w))
include hx hw hr

lemma prospect :
    (∃ y, Near (𝓝 y) x ∧ Trace S (A l) y ∧ radius y ≤ R) ∨
    (Wake s (pageSpot s A l) x ∧ Ev (Inbound S (A u) x)) := by
  have ha := hu.map_nhds p.nozzle.cd.continuousAt
  have v := (hu.ev p.near).mono fun h => h.toNav
  rcases p.classify ha v hx hw hr with h | ⟨ht, hm⟩
  · exact .inl h
  obtain ⟨r, lt⟩ := exists_lt (A l).t
  have b : Ev (Inbound S (A u) x) := by
    filter_upwards [hm, v, ht.ev (eventually_le_atBot r),
      (Near.const _).ev_lt (ha.fst.apply 0) lt] with i hm n t₁ t₂
    exact ⟨n.chamber_iff.mpr ⟨hm.1, (n.gap_small (n.gap_past hm.1 hm.2).le).trans
      (by norm_num)⟩, t₁.trans_lt t₂⟩
  exact .inr ⟨c.wake p hu (b.mono fun h => h.1) ht, b⟩

lemma recognize {y : Hy (V 4)} {k : Hy ℤ} {b}
    (hy : Near (𝓝 b) y) (hb : b ∉ source S) (e : Ev (x + tick S k = y)) :
    ∃ a j, Near (𝓝 a) x ∧ Trace S (A l) a ∧ radius a ≤ R ∧
      Ev (k = j) ∧ a + tick S j = b := by
  rcases c.prospect p hu hx hw hr with ⟨a, ha, tr, r⟩ | ⟨w, -⟩
  · obtain ⟨j, hj⟩ := c.synchronize ha hy e
    exact ⟨_, _, ha, tr, r, hj⟩
  · exact (hb (w.only_source c hy e)).elim

end Crew
end

/-! ## Central ray separation -/

variable {n : ℕ} {J : Fin n → Node}

section
variable (φ R s J)

/-- Input list for narrowing. -/
structure Roster : Prop extends Crew φ R s where
  pod (i) : Pod φ R S (J i)
  distinct (i j) (k : ℤ) : (J i).time = (J j).time + k * s.P → i = j
  clear (i) : ClearX R S (J i).event (J i).p
  apart : Pairwise fun i j => Apart R S s.rates s.ref.s (J i) (J j)

end

abbrev seat (s : Show θ) (J : Fin n → Node) (i : Fin n) :=
  pageSpot s (jets s.site.shell (J i))

namespace Roster

variable [Node.Theory] (r : Roster φ R s J) {i j : Fin n}
include r

lemma now {x y} {k : ℤ}
    (hx : Trace S (jets S (J i) 0) x) (hr : radius x ≤ R)
    (hy : Trace S (jets S (J j) 0) y) (e : x + tick S k = y) :
    i = j ∧ k = 0 := by
  subst y
  rw [(r.pod i).trace_zero] at hx
  rw [(r.pod j).trace_zero] at hy
  have ay : x + tick S k ∈ arc S R (J j) := ⟨hy, by simpa⟩
  obtain rfl : i = j := by
    by_contra h
    exact (r.apart h).now k ⟨hx, hr⟩ ay
  refine ⟨rfl, r.clear i ((r.pod i).stage_iff.mpr ⟨hx, hr⟩) ?_⟩
  rw [← ofI_tick]
  exact (r.pod i).stage_iff.mpr ay

lemma seat_zero (i) : seat s J i 0 = imprint S s.rates s.ref.s (J i) :=
  (r.pod i).index_zero r.compass

lemma later {k : ℤ} (e : blow s k (seat s J i 0) = seat s J j 0) :
    i = j ∧ k = 0 := by
  obtain rfl : i = j := by
    by_contra h
    rw [r.seat_zero, r.seat_zero] at e
    exact (r.apart h).then_ (-k) (by rw [Int.cast_neg, neg_mul]; exact e)
  exact ⟨rfl, r.blow_fix (r.angle (r.pod i).spray) e⟩

lemma spot (i) : Switch ∞ (seat s J i) 0 :=
  r.toCrew.spot (r.pod i).spray

variable {u v : Hy Ray.Label} (hu : Near (𝓝 0) u) (hv : Near (𝓝 0) v) {k : Hy ℤ}
include hu hv

lemma page_meet (e : Ev (blow s k (seat s J i u) = seat s J j v)) :
    Ev (i = j ∧ k = 0 ∧ u = v) := by
  obtain ⟨_, hk, eq⟩ := r.synchronize_blow
    (hu.map_nhds (r.spot i).cd.continuousAt)
    (hv.map_nhds (r.spot j).cd.continuousAt)
    (r.angle (r.pod i).spray) (r.angle (r.pod j).spray) e
  obtain ⟨rfl, rfl⟩ := r.later eq
  filter_upwards [e, hk, (r.spot i).eq_of_meet hu.tendsto hv.tendsto] with _ h hk m
  exact ⟨rfl, hk, m (by simpa [hk, blow, Rates.dil_zero] using h)⟩

variable {x y : Hy (V 4)} (hx : Ev (Trace s.site.shell (jets s.site.shell (J i) u) x))
  {w : Hy ℝ} (hw : Near (𝓝 R) w) (hr : Ev (radius x ≤ w))
  (e : Ev (x + tick s.site.shell k = y))

include hx hw hr e

omit hv in
lemma return_to (hy : Near (𝓝 (J j).event) y) : Ev (i = j ∧ k = 0) := by
  have ty : Trace S (jets S (J j) 0) (J j).event := (r.pod j).trace_zero.mpr (r.pod j).start
  obtain ⟨_, _, -, ha, ra, hk, eq⟩ := r.recognize (r.pod i).spray hu hx hw hr hy
    ((r.pod j).spray.misses ty) e
  obtain ⟨rfl, rfl⟩ := r.now ha ra ty eq
  exact hk.mono fun h => ⟨rfl, h⟩

lemma meet [LocalTheory] [LensAPI] [ChangeAPI]
    (hy : Ev (Trace S (jets S (J j) v) y)) :
    Ev (i = j ∧ k = 0 ∧ (u = v ∨ x = (jets S (J i) u).1)) := by
  have sy : Ev (radius y ≤ w) := (hr.and e).mono fun h => by rw [← h.2, radius_tick]; exact h.1
  have pi := (r.pod i).spray
  have pj := (r.pod j).spray
  have same (hk : Ev (k = 0)) : Ev (x = y) :=
    (e.and hk).mono fun h => by simpa [h.2] using h.1
  rcases r.prospect pj hv hy hw sy with ⟨_, my, ty, -⟩ | ⟨wy, by'⟩
  · obtain ⟨_, _, mx, tx, rx, hk, eq⟩ := r.recognize pi hu hx hw hr my (pj.misses ty) e
    obtain ⟨rfl, rfl⟩ := r.now tx rx ty eq
    have m := (r.pod i).meet tx rx hu hv mx hx
      (((same hk).and hy).mono fun h => by rw [h.1]; exact h.2)
    exact (hk.and m).mono fun h => ⟨rfl, h⟩
  rcases r.prospect pi hu hx hw hr with ⟨_, mx, tx, -⟩ | ⟨wx, bx⟩
  · exact (pi.misses tx (wy.only_source r.toCrew mx (k := -k) (e.mono fun h => by
      rw [← h, tick_neg, add_neg_cancel_right]))).elim
  obtain ⟨_, hk, eq⟩ := wx.synchronize r.toCrew wy e
  obtain ⟨rfl, rfl⟩ := r.later eq
  have m := r.deep_meet pi hu hv (bx.mono fun h => h.1)
    (((same hk).and by').mono fun h => by rw [h.1]; exact h.2.1) wx.time
  exact (hk.and m).mono fun h => ⟨rfl, h.1, .inl h.2⟩

end Roster

/-! ## Narrowing -/

structure Shape (n : ℕ) where
  L : ℝ
  width : ℝ
  cone : Fin n → Fan

def packet (s : Show θ) (J : Fin n → Node) (q : Shape n) : Fleet n where
  g := s.site.i
  P := s.P
  radI := 0.134
  node := J
  L := q.L
  width := q.width
  cone := q.cone

section

variable (φ R s J) (q : Shape n)
local notation "F" => packet s J q

/-- Width criteria. -/
structure Route : Prop extends Crew φ R s where
  ok : (F).LocalOK
  spray (i) {l} : (F).size l ≤ 18 → Spray φ R S ((F).sky i) l
  clash {i j k l l' x} :
    (F).size l ≤ 18 → (F).size l' ≤ 18 → radius x ≤ R + q.width →
    Trace S ((F).sky i l) x → Trace S ((F).sky j l') (x + tick S k) →
    i = j ∧ k = 0 ∧ (l = l' ∨ x = ((F).sky i l).1)
  page {i j k l l'} :
    (F).size l ≤ 18 → (F).size l' ≤ 18 →
    blow s k ((F).σ s.toTake i l) = (F).σ s.toTake j l' →
    i = j ∧ k = 0 ∧ l = l'
  collision {x} : x ∈ closure (F).collision → radius x < φ.rho ∧ x ∉ (S).dirty
  own {i j k h l x} : (F).Echo i k h l x → x ∈ (F).diamond j (F).maxT → i = j ∧ k = 0

end

lemma Fleet.le_wide {f : Fleet n} {l} (hl : l ∈ f.labels) : f.size l ≤ 18 :=
  le_trans (le_of_lt hl) (by norm_num)

lemma Fleet.On.via {f : Fleet n} {i h l x} (hx : f.On i h l x) :
    Via f.g f.field (f.sky i l) x := by
  rw [← hx.eq]
  exact via_at hx.through

lemma Crew.step (c : Crew φ R s) {q} (k) : (packet s J q).step k = tick S k := by
  rw [tick, c.period_eq]
  rfl

lemma Atlas.small_radius {g : Shell} (h : Atlas φ R g) {x} (hx : x ∈ chamber) :
    radius x < R := lt_of_lt_of_le (lt_trans hx (by norm_num)) h.lo

structure Draft (φ : Farm) (R : ℝ) (s : Show φ.θ) (J : Fin n → Node)
    (q : Hy (Shape n)) : Prop extends Roster φ R s J where
  depth : Near (𝓝 0) q.L
  width : Near (𝓝 0) q.width
  ok : Ev (packet s J q).LocalOK

lemma near_zero_le {x y : Hy ℝ} (hy : Near (𝓝 0) y) (h : Ev (0 ≤ x ∧ x ≤ y)) :
    Near (𝓝 0) x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy.tendsto h.left h.right

lemma near_zero_bound {E : Type} [SeminormedAddCommGroup E]
    {x : Hy E} {y : Hy ℝ} (hy : Near (𝓝 0) y) (h : Ev (‖x‖ ≤ y)) : Near (𝓝 0) x :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (near_zero_le hy (h.mono fun hx => ⟨norm_nonneg _, hx⟩))

lemma Roster.initiate [LocalTheory] (r : Roster φ R s J) :
    ∃ q, Draft φ R s J q := by
  have aux (d : ℝ) (hd : 0 < d) :
      ∃ q, (packet s J q).LocalOK ∧ q.L ≤ d ∧ q.width ≤ d := by
    have a := LocalTheory.exists_local (r.period_eq ▸ r.period) (fun i => (r.pod i).good)
      (fun i => (r.pod i).launch_radius.trans (by norm_num : (0.001 : ℝ) < 0.134)) r.distinct
    have b : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ d := (eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds
    obtain ⟨L, hL, c⟩ := (b.and a).exists
    obtain ⟨w, hw, u, ok⟩ := (b.and c).exists
    exact ⟨⟨L, w, u⟩, ok, hL, hw⟩
  obtain ⟨d, hd⟩ := exists_near (𝓝[>] (0 : ℝ))
  obtain ⟨q, hq⟩ := ev_exists.mp (hd.mem_of_within.mono fun hd => aux _ hd)
  exact ⟨q, r, near_zero_le hd.of_within (hq.mono fun h => ⟨h.1.L_pos.le, h.2.1⟩),
    near_zero_le hd.of_within (hq.mono fun h => ⟨h.1.width_pos.le, h.2.2⟩), hq.left⟩

lemma fin_some {α : Type*} [Finite α] {P : Hy (α → Prop)} (h : Ev (∃ i, P i)) :
    ∃ i, Ev (P i) := by
  by_contra! a
  have : Ev (∀ i, ¬ P i) := eventually_all.mpr fun i => ev_not.mpr (a i)
  obtain ⟨_, u, i, hi⟩ := (this.and h).exists_point
  exact u i hi

lemma Fleet.label_bound {f : Fleet n} {l} (hw : 0 < f.width) (hl : f.size l ≤ 18) :
    ‖l‖ ≤ 5 * f.width := by
  have h : l.1 ^ 2 + rad l.2 ^ 2 ≤ (5 * f.width) ^ 2 := by
    rw [mul_pow]
    exact ((div_le_iff₀ (pow_pos hw _)).mp hl).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  exact max_le (le_of_sq_le_sq (by
    rw [Real.norm_eq_abs, sq_abs]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h) (by positivity))
    ((norm_le_rad _).trans (le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _)).trans h) (by positivity)))

namespace Draft

variable {q : Hy (Shape n)}
local notation "F" => packet s J q

variable (d : Draft φ R s J q)
include d

lemma label {u : Hy Ray.Label} (hu : Ev ((F).size u ≤ 18)) : Near (𝓝 0) u :=
  near_zero_bound (y := 5 * q.width) (by simpa only [mul_zero] using (Near.const 5).mul d.width)
    ((d.ok.and hu).mono fun h => Fleet.label_bound h.1.width_pos h.2)

lemma cap : Near (𝓝 R) (R + q.width) := by
  simpa only [add_zero] using (Near.const R).add d.width

lemma dia_near {u : Hy (V 4)} (hu : Ev (u ∈ dia (F).maxT)) : Near (𝓝 0) u := by
  have h : Near (𝓝 0) (16 * q.L) := by simpa only [mul_zero] using (Near.const 16).mul d.depth
  apply near_zero_bound h
  filter_upwards [hu] with i hx
  change |u 0| + 2 * rad (sp u) < 16 * q.L at hx
  conv_lhs => rw [← tx_sp u, norm_tx, Real.norm_eq_abs]
  exact max_le (by linarith only [hx, rad_nonneg (sp u)])
    ((norm_le_rad _).trans (by linarith only [hx, rad_nonneg (sp u), abs_nonneg (u 0)]))

lemma diamond {i} {x : Hy (V 4)} (hx : Ev (x ∈ (F).diamond i (F).maxT)) :
    Near (𝓝 (J i).event) x := by
  obtain ⟨u, hu⟩ := ev_exists.mp hx
  obtain ⟨k, ok⟩ := d.ok.exists_point
  let f := packet s J (@q k)
  have dc : ContinuousAt (f.chart i) 0 :=
    (ok.chart_cd i (by simpa [dia] using ok.maxT_pos)).continuousAt
  have e : f.chart i 0 = (J i).event := by
    rw [← tx_zero_zero, f.chart_center, f.center_zero]
    rfl
  rw [← e]
  exact ((d.dia_near hu.left).map_nhds dc).congr hu.right

lemma framing (t : ∀ i, (J i).time ∈ Ioo 0 s.P) :
    Ev (F).Framed := by
  suffices Ev (∀ i x, x ∈ (F).diamond i (F).maxT → x 0 ∈ Ioo 0 s.P) by
    filter_upwards [this] with _ h
    refine ⟨fun i t ht => ?_⟩
    have := h i _ ⟨tx t 0, by simpa [dia], rfl⟩
    rw [Fleet.chart_time, tx_zero] at this
    exact this
  refine eventually_all.mpr fun i => ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ((d.diamond hx).apply 0).open isOpen_Ioo (t i)

lemma shelter {U : Set (V 4)} (h : ∀ i, U ∈ 𝓝 (J i).event)
    (p : ∀ x ∈ U, ∀ k, x + tick S k ∈ U) :
    Ev (closure (F).collision ⊆ U) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨y, hy⟩ := ev_exists.mp ((hx.and d.ok).mono fun h =>
    Metric.mem_closure_iff.mp h.1 _ h.2.width_pos)
  obtain ⟨i, hi⟩ := fin_some hy.left
  obtain ⟨k, hk⟩ := ev_exists.mp hi
  have dx : Near (𝓝 (J i).event) (x - (F).step k) :=
    (d.diamond hk).trans_dist (near_zero_le d.width (hy.right.mono fun h => by
      rw [dist_sub_right, dist_comm]
      exact ⟨dist_nonneg, h.le⟩))
  filter_upwards [dx.mem (h i)] with _ u
  have := p _ u k
  rw [tick, d.period_eq] at this
  simpa only [Fleet.step, packet, sub_add_cancel] using this

lemma collision :
    Ev (∀ x ∈ closure (F).collision, radius x < φ.rho ∧ x ∉ (S).dirty) := by
  refine d.shelter (U := {x | radius x < φ.rho} ∩ (S).dirtyᶜ) (fun i =>
    inter_mem ((isOpen_lt cont_radius continuous_const).mem_nhds (d.pod i).strict)
      ((S).isClosed_dirty.isOpen_compl.mem_nhds ?_)) ?_
  · exact (d.pod i).vi.clean (d.pod i).vi.start
  · rintro x ⟨hx, hn⟩ k
    exact ⟨by simpa using hx, fun hh => hn ((per_tick d.periodic_dirty k x) ▸ hh)⟩

variable [Node.Theory]

lemma page :
    Ev (∀ i j k l l',
      (F).size l ≤ 18 → (F).size l' ≤ 18 →
      blow s k ((F).σ s.toTake i l) = (F).σ s.toTake j l' →
      i = j ∧ k = 0 ∧ l = l') :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr fun hl => ev_imp.mpr fun hl' => ev_imp.mpr fun e =>
    d.page_meet (d.label hl) (d.label hl') e

lemma page_in {i U} (h : U ∈ 𝓝 (seat s J i 0)) :
    Ev (closure ((F).page s.toTake i) ⊆ U) := by
  obtain ⟨W, hw, sub⟩ := exists_mem_nhds_isClosed_subset h
  have : Ev (∀ l ∈ (F).tags, seat s J i l ∈ W) := by
    refine ev_forall.mpr fun l => ev_imp.mpr fun hl =>
      ((d.label ?_).map_nhds (d.toRoster.spot i).cd.continuousAt).mem hw
    exact hl.mono fun h => le_trans (le_of_lt h) (by norm_num)
  filter_upwards [this] with _ hh
  exact (closure_minimal (image_subset_iff.mpr hh) sub.1).trans sub.2

lemma spray :
    Ev (∀ i l, (F).size l ≤ 18 → Spray φ R S ((F).sky i) l) :=
  eventually_all.mpr fun i => ev_forall.mpr fun _ => ev_imp.mpr fun hl =>
    (d.label hl).ev (d.pod i).spray.near

lemma own :
    Ev (∀ i j k h l x,
      (F).Echo i k h l x → x ∈ (F).diamond j (F).maxT → i = j ∧ k = 0) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ev_forall.mpr fun k => ev_forall.mpr fun _ => ev_forall.mpr fun l => ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hd => ?_
  simp only [Fleet.Echo, d.step] at hx
  apply d.return_to (d.label (hx.mono fun h => Fleet.le_wide h.small)) _
    (Near.const R) _ (.of_forall (sub_add_cancel ..)) (d.diamond hd)
  · filter_upwards [hx, d.spray] with _ h p
    exact ((p i l (Fleet.le_wide h.small)).via_iff.mp h.via).1
  · exact hx.mono fun h => (d.small_radius h.field).le

variable [LocalTheory] [LensAPI] [ChangeAPI]

lemma clash :
    Ev (∀ i j k l l' x,
      (F).size l ≤ 18 → (F).size l' ≤ 18 → radius x ≤ R + q.width →
      Trace S ((F).sky i l) x → Trace S ((F).sky j l') (x + tick S k) →
      i = j ∧ k = 0 ∧ (l = l' ∨ x = ((F).sky i l).1)) :=
  eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
    ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ => ev_forall.mpr fun _ =>
    ev_imp.mpr fun hl => ev_imp.mpr fun hl' => ev_imp.mpr fun hr => ev_imp.mpr fun hx =>
    ev_imp.mpr fun hy =>
    d.meet (d.label hl) (d.label hl') hx d.cap hr (.of_forall rfl) hy

lemma route : Ev (Route φ R s J q) := by
  filter_upwards [d.ok, d.spray, d.clash, d.page, d.collision, d.own] with _ a b c e f g
  exact ⟨d.toCrew, a, @b, @c, @e, @f, @g⟩

end Draft

/-! ## The resulting lane geometry -/

namespace Route
open SmoothBranching.Ultra.Extensions

variable {q : Shape n} (r : Route φ R s J q)
local notation "F" => packet s J q
variable {i j : Fin n} {k m : ℤ} {h h' : Half} {l l' : Ray.Label} {x : V 4}
include r

lemma radius_le (hx : x ∈ (F).field) : radius x ≤ R := (r.small_radius hx).le
lemma plus : R ≤ R + q.width := le_add_of_nonneg_right r.ok.width_pos.le

lemma at_label (i) (hl : l ∈ (F).labels) : Spray φ R S ((F).sky i) l :=
  r.spray i (Fleet.le_wide hl)

lemma trace (hx : (F).On i h l x) : Trace S ((F).sky i l) x :=
  ((r.at_label i hx.small).via_iff.mp hx.via).1

lemma via (hl : l ∈ (F).labels) (hx : Trace S ((F).sky i l) x) (hf : x ∈ chamber) :
    Via (F).g (F).field ((F).sky i l) x :=
  (r.at_label i hl).via_iff.mpr ⟨hx, hf⟩

lemma radius_sub (x : V 4) (k) : radius (x - (F).step k) = radius x := by
  rw [r.step, sub_eq_add_neg, ← tick_neg, radius_tick]

lemma label_limit {u : Hy Ray.Label} {b} (hu : Ev ((F).size u ≤ b)) :
    ∃ l, (F).size l ≤ b ∧ Near (𝓝 l) u :=
  ((F).compact_labels r.ok.width_pos b).exists_near hu

lemma join (hx : Trace S ((F).sky i l) (x - (F).step k))
    (hy : Trace S ((F).sky j l') (x - (F).step m))
    (hl : (F).size l ≤ 18) (hl' : (F).size l' ≤ 18)
    (hr : radius x ≤ R + q.width) :
    i = j ∧ k = m ∧ (l = l' ∨ x - (F).step k = ((F).sky i l).1) := by
  have e := r.clash (j := j) (k := k - m) hl hl' (by rw [r.radius_sub]; exact hr) hx
  rw [← r.step (J := J) (q := q), Fleet.step_sub, ← add_sub_assoc, sub_add_cancel] at e
  obtain ⟨rfl, he, e⟩ := e hy
  exact ⟨rfl, sub_eq_zero.mp he, e⟩

/-- Conversely, even at vertices and the rim, no new visits in the limit. -/
lemma rendezvous (hx : x ∉ source S) (hr : radius x ≤ R) {b : ℝ} (hb : b ≤ 18) :
    ∀ᶠ y in 𝓝 x, ∀ i k l, (F).size l ≤ b → Trace S ((F).sky i l) (y - (F).step k) →
      ∃ l, (F).size l ≤ b ∧ Trace S ((F).sky i l) (x - (F).step k) := by
  refine eventually_iff_near.mpr fun y hy => eventually_all.mpr fun i => ev_forall.mpr fun k =>
    ev_forall.mpr fun u => ev_imp.mpr fun hu => ev_imp.mpr fun tr => ?_
  obtain ⟨l, hl, lu⟩ := r.label_limit hu
  have hm : Near (𝓝 R) (max R (radius y)) := by
    simpa only [max_eq_left hr] using (Near.const R).max (hy.map_nhds cont_radius.continuousAt)
  simp only [r.step] at tr ⊢
  obtain ⟨a, j, -, ta, -, ek, eq⟩ := r.recognize (r.spray i (hl.trans hb)) lu tr hm
    (.of_forall (by intro; rw [sub_eq_add_neg, ← tick_neg, radius_tick]; exact le_max_right ..))
    hy hx (.of_forall (sub_add_cancel ..))
  filter_upwards [ek] with _ hk
  exact ⟨l, hl, by rw [hk, ← eq, add_sub_cancel_right]; exact ta⟩

lemma audit_radius (hx : x ∈ closure (F).lanes) : radius x ≤ R :=
  closure_minimal (t := {x | radius x ≤ R}) (fun _ h => r.radius_le ((F).lanes_subset_field h))
    (isClosed_le cont_radius continuous_const) hx

lemma audit (hx : x ∈ closure (F).lanes) (hne : x ∉ source S) :
    ∃ i k l, (F).size l ≤ 16 ∧ Trace S ((F).sky i l) (x - (F).step k) := by
  obtain ⟨y, hy, i, k, h, l, on⟩ := mem_closure_iff_nhds.mp hx _
    (r.rendezvous hne (r.audit_radius hx) (by norm_num : (16 : ℝ) ≤ 18))
  exact ⟨i, k, hy i k l (le_of_lt on.small) (r.trace on)⟩

lemma finite (hx : x ∉ source S) (hr : radius x ≤ R) : (F).LocFinite x := by
  let K := {k | ∃ i l, (F).size l ≤ 18 ∧ Trace S ((F).sky i l) (x - (F).step k)}
  have sub : K.Subsingleton := by
    rintro _ ⟨_, _, h, t⟩ _ ⟨_, _, h', t'⟩
    exact (r.join t t' h h' (hr.trans r.plus)).2.1
  refine ⟨K, sub.finite, ?_⟩
  filter_upwards [r.rendezvous hx hr le_rfl] with _ hy i k h l on
  exact ⟨i, hy i k l (Fleet.le_wide on.small) (r.trace on)⟩

lemma away (hx : x ∈ (F).lanes) : x ∉ source S := by
  obtain ⟨i, k, h, l, on⟩ := hx
  have := (r.at_label i on.small).misses (r.trace on)
  change _ ∉ source S at this
  rwa [sub_eq_add_neg, r.step, ← tick_neg, r.source_per] at this

lemma clean_lanes : Disjoint (closure (F).lanes) (S).dirty := by
  refine disjoint_left.mpr fun x hx hd => ?_
  have ht : radius x < 0.001 := lt_trans (r.clean hd) r.small
  obtain ⟨i, k, l, hl, tr⟩ := r.audit hx (r.tube_props ht).2.2
  have p := r.spray i (hl.trans (by norm_num))
  have hr : radius (x - (F).step k) ≤ Geometry.Sector.R := by
    rw [r.radius_sub]
    exact ht.le.trans (by norm_num [Geometry.Sector.R])
  apply p.vi.clean (p.check_iff.mpr ⟨tr, hr⟩)
  rw [sub_eq_add_neg, r.step, ← tick_neg]
  exact (per_tick r.periodic_dirty (-k) x).mpr hd

omit r in
lemma side_eq {h h' : Half} {t : ℝ} (hh : 0 < h.sign * t) (hh' : 0 < h'.sign * t) : h = h' := by
  cases h <;> cases h' <;> first | rfl | simp [Half.sign] at *; linarith only [hh, hh']

lemma unique (hx : (F).Echo i k h l x) (hy : (F).Echo j m h' l' x) :
    i = j ∧ k = m ∧ h = h' ∧ l = l' := by
  have hr := r.radius_le ((F).lanes_subset_field hx.lanes)
  have hn : x - (F).step k ≠ ((F).sky i l).1 :=
    fun e => hx.toPass.ne (congrFun e 0)
  obtain ⟨rfl, rfl, he⟩ := r.join (r.trace hx) (r.trace hy)
    (Fleet.le_wide hx.small) (Fleet.le_wide hy.small) (hr.trans r.plus)
  obtain rfl := he.resolve_right hn
  exact ⟨rfl, rfl, side_eq hx.side hy.side, rfl⟩

lemma upper :
    ∃ T, ∀ ⦃i h l t⦄, (F).Pass i h l t → t ≤ T := by
  have : ∀ᶠ T : ℝ in atTop, ∀ i l, l ∈ (F).labels → ∀ x,
      Trace S ((F).sky i l) x → x ∈ chamber → x 0 ≤ T := by
    refine eventually_iff_near.mpr fun t ht => eventually_all.mpr fun i => ev_forall.mpr fun u =>
      ev_imp.mpr fun hu => ev_forall.mpr fun y => ev_imp.mpr fun tr => ev_imp.mpr fun hy => ?_
    obtain ⟨l, hl, lu⟩ := r.label_limit (hu.mono Fleet.le_wide)
    rcases r.prospect (r.spray i hl) lu tr (.const R) (hy.mono r.radius_le) with
      ⟨x, my, -⟩ | ⟨w, -⟩
    · obtain ⟨a, ha⟩ := exists_gt (x 0)
      filter_upwards [(my.apply 0).ev_lt (.const _) ha, ht.ev (eventually_ge_atTop a)] with
        _ h h'
      exact h.le.trans h'
    · filter_upwards [w.time.ev (eventually_le_atBot 0), ht.ev (eventually_ge_atTop 0)] with
        _ h h'
      exact le_trans h h'
  obtain ⟨T, ht⟩ := this.exists
  exact ⟨T, fun _ _ _ _ p => ht _ _ p.small _ (r.trace p.on) p.on.field⟩

omit r in
lemma approach {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {U : Set α} {a : α} (h : a ∈ closure U) :
    ∃ u : Hy α, Near (𝓝 a) u ∧ Ev (u ∈ U) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp h
  obtain ⟨u, hu⟩ := exists_near (𝓝[U] a)
  exact ⟨_, hu.of_within, hu.mem_of_within⟩

lemma on_limit (hx : x ∈ (F).field) (hl : l ∈ (F).labels)
    (ht : (l, x) ∈ closure {z | (F).On i h z.1 z.2}) :
    (F).On i h l x ∨ x = (F).center i l.1 := by
  obtain ⟨u, hu, on⟩ := approach ht
  have p := r.at_label i hl
  have tr := on.mono fun h => r.trace h
  have hr := on.mono fun h => r.radius_le (Fleet.On.field h)
  rcases p.classify (hu.fst.map_nhds p.nozzle.cd.continuousAt)
      ((hu.fst.ev p.near).mono fun h => h.toNav) tr (.const R) hr with
    ⟨y, my, ty, -⟩ | ⟨tm, -⟩
  · obtain rfl := hu.snd.unique my
    have tx := r.via hl ty hx
    have le := (Near.const 0).le ((Near.const h.sign).mul ((hu.snd.apply 0).sub
      ((hu.fst.map_nhds p.nozzle.cd.continuousAt).fst.apply 0)))
      (on.mono fun h => (Fleet.On.toPass h).side.le)
    rcases le.eq_or_lt with eq|lt
    · have e := sub_eq_zero.mp ((mul_eq_zero.mp eq.symm).resolve_left h.sign_ne)
      exact .inr ((at_via tx).symm.trans (by rw [e]; exact at_start ..))
    · exact .inl ⟨⟨hl, tx.through, lt⟩, at_via tx⟩
  · obtain ⟨a, ha⟩ := exists_lt (x 0)
    obtain ⟨_, h, h'⟩ := (((Near.const _).ev_lt (hu.snd.apply 0) ha).and
      (tm.ev (eventually_le_atBot a))).exists_point
    exact (h.not_ge h').elim

lemma wide : (F).Wide where
  toLocalOK := r.ok
  reg := r.regular
  per := fun _ k => by rw [r.step]; exact per_tick r.periodic k _
  lens h := (r.at_label _ h.small).vi.lens (h.through.mono chamber_sub) h.ne
  upper := r.upper
  past i _ hl _ ht := ⟨hl, ((r.at_label i hl).past_via ht.le).through,
    by simpa [Half.sign, Fleet.sky_t]⟩
  unique := r.unique
  on_limit := r.on_limit
  own := r.own

variable [LensAPI]

lemma full : (F).Full (order φ) (source S) where
  toGeometry := r.wide.geometry
  away := r.away
  finite hx := r.finite hx.2 (r.radius_le hx.1)
  smooth := r.wide.smooth_field (by exact_mod_cast r.three)
    (WithTop.coe_le_coe.mpr le_top)
    (fun x _ => (r.high_i x).of_le (add_le_add le_rfl (by decide)))

variable [MoldAPI] [Lor.PathCalc]

lemma core [LocalTheory] {M : Mold} (b : M.Built s.ref)
    (d : ∀ x ∈ M.D s.view 2 2, ContDiffAt ℝ ∞ (F).g x)
    {u w} (hu : |u| < 2) (hw : |w| < 2) :
    (F).Core (M.D s.view u w) := by
  have a : |(2 : ℝ)| ≤ 2 := by norm_num
  have period {x u w} (hx : x ∈ M.D s.view u w) (k : ℤ) : x + (F).step k ∈ M.D s.view u w := by
    rw [r.step]
    exact r.D_per b hx k
  have smooth : (F).Smooth ∞ (M.D s.view 2 2) := by
    refine r.wide.smooth (by decide) le_rfl (fun _ => period) d
      (fun i _ _ _ on hx _ ht => d _ ?_)
    exact (r.at_label i on.small).segment_D r.toCrew b a a on.via hx ht
  obtain ⟨_, _, fit⟩ := MoldAPI.fit b
  have sub : closure (M.D s.view u w) ⊆ (F).field := by
    intro x hx
    exact lt_trans (b.inside x (((fit.closed_D hu.le hw.le _).mp hx).1.trans
      (abs_lt.mp hu).2.le)) (by change (0.133 : ℝ) < 0.134; norm_num)
  refine LocalTheory.core {
    toGeometry := r.full.toGeometry
    openD := (fit.roomy_D hu.le hw.le).isOpen
    perD := period
    subset := sub
    diamond := ?_
    smooth := smooth.mono ?_
    finite := fun hx => r.full.finite ⟨sub (subset_closure hx), r.D_away b hx⟩
    back := ?_
    pre := ?_ }
  · intro _ _ hx
    exact r.tube_D b hu.le hw.le
      ((r.collision (subset_closure (Fleet.mem_collision hx))).1.trans r.small)
  · rintro x (hx|⟨hl,hx⟩)
    · exact fit.nested hu.le hw.le (abs_lt.mp hu).2 (abs_lt.mp hw).2 (subset_closure hx)
        ((r.coord_zero x).not.mpr (r.D_away b hx))
    · exact fit.nested hu.le hw.le (abs_lt.mp hu).2 (abs_lt.mp hw).2 hx
        ((r.coord_zero x).not.mpr (r.away hl))
  · intro i l x on
    exact (r.at_label i on.small).past_D r.toCrew b hu.le hw.le on.via
      (le_of_lt (by simpa [Half.sign] using on.side))
  · intro i l x on hx t ht
    exact (r.at_label i on.small).segment_D r.toCrew b hu.le hw.le on.via hx
      (Icc_subset_uIcc ht)

end Route

/-! ## Pages -/

open Branching.Stab.Laser.Ray.Fleet SmoothBranching.Stab.Laser.Ray.Fleet

lemma tags_wide {f : Fleet n} {l} (hl : l ∈ f.tags) : f.size l ≤ 18 :=
  le_trans (le_of_lt hl) (by norm_num)

lemma tags_open (f : Fleet n) : IsOpen f.tags :=
  isOpen_lt (f.cd_size (m := ∞)).continuous continuous_const

private def price (s : Show θ) (a : V 3) : ℝ :=
  max (max ‖sp a‖⁻¹ ‖sp a‖) (max |a 0| (10 + |a 0| / s.rates.rho (sp a)))

variable {q : Shape n}
local notation "F" => packet s J q
local notation "T" => s.toTake

namespace Route

variable (r : Route φ R s J q)
include r

variable {l : Ray.Label} {i : Fin n} {a : V 3}

lemma switch (i) (hl : (F).size l ≤ 18) : Switch ∞ ((F).σ T i) l :=
  r.spot (r.spray i hl)

lemma angle (i) (hl : (F).size l ≤ 18) : sp ((F).σ T i l) ≠ 0 :=
  r.toCrew.angle (r.spray i hl)

lemma page_open (i) : IsOpen ((F).page T i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨l, hl, rfl⟩
  exact (r.switch i (tags_wide hl)).near
    (((tags_open _).eventually_mem hl).mono fun _ => σ_page)

lemma left (i) (hl : l ∈ (F).tags) : (F).ofPage T i ((F).σ T i l) = l := by
  obtain ⟨hh, he⟩ := ofPage_spec (σ_page (τ := T) (i := i) hl)
  exact (r.page (i := i) (j := i) (k := 0) (tags_wide hh) (tags_wide hl)
    (by simpa [blow, Rates.dil_zero])).2.2

lemma left_near (i) (hl : l ∈ (F).tags) :
    (F).ofPage T i ∘ (F).σ T i =ᶠ[𝓝 l] id :=
  ((tags_open _).eventually_mem hl).mono fun _ => r.left i

lemma ofPage_cd (ha : a ∈ (F).page T i) : ContDiffAt ℝ ∞ ((F).ofPage T i) a := by
  obtain ⟨l, hl, rfl⟩ := ha
  exact (r.switch i (tags_wide hl)).descend
    (contDiffAt_id.congr_of_eventuallyEq (r.left_near i hl))

lemma page_wav (i) (hl : l ∈ (F).tags) :
    Frame.Label (F).g s.rates s.ref.s ((F).sky i l).t ((F).sky i l).phase
      ((F).σ T i l, grad (fun a => ((F).ofPage T i a).1) ((F).σ T i l)) := by
  have p := r.spray i (tags_wide hl)
  have m := r.compass.mark p.toNav
  have e := m.gradient p.nozzle (φ := fun a => ((F).ofPage T i a).1)
    ((r.left_near i hl).mono fun _ => congrArg Prod.fst)
  change grad _ ((F).σ T i l) = _ at e
  rw [e]
  exact m.label

lemma vertical (ha : a ∈ (F).page T i) : 0 < (pd 0 ((F).ofPage T i) a).1 := by
  have e := (HasTan.of_diff (v := Pi.single 0 1) ((r.ofPage_cd ha).differentiableAt
    (by decide))).fst
  obtain ⟨l, hl, rfl⟩ := ha
  exact lt_of_lt_of_eq (r.page_wav i hl).pos e.eq

lemma bounded (i) :
    ∀ᶠ C in atTop, ∀ a ∈ closure ((F).page T i),
      a ∈ Page.box C ∧ |a 0| ≤ (C - 10) * s.rates.rho (sp a) := by
  let K := (F).σ T i '' {l | (F).size l ≤ 18}
  have ck : IsCompact K :=
    ((F).compact_labels r.ok.width_pos _).image_of_continuousOn fun _ hl =>
      (r.switch i hl).cd.continuousAt.continuousWithinAt
  have an (a) (ha : a ∈ K) : 0 < ‖sp a‖ ∧ 0 < s.rates.rho (sp a) := by
    obtain ⟨l, hl, rfl⟩ := ha
    exact ⟨norm_pos_iff.mpr (r.angle i hl), r.weights.rho_pos (r.angle i hl)⟩
  have sub : closure ((F).page T i) ⊆ K :=
    closure_minimal (image_mono fun _ => tags_wide) ck.isClosed
  have cont : ContinuousOn (price s) K := by
    intro a ha
    have hn := continuous_sp.norm.continuousAt (x := a)
    have hc := (continuous_apply 0).abs.continuousAt (x := a)
    apply ContinuousAt.continuousWithinAt
    exact (((hn.inv₀ (an a ha).1.ne').max hn).max (hc.max (continuousAt_const.add
      (hc.div (r.weights.continuous_rho.comp continuous_sp).continuousAt
        (an a ha).2.ne'))))
  obtain ⟨D, hD⟩ := (ck.image_of_continuousOn cont).bddAbove
  filter_upwards [eventually_ge_atTop D] with C hC a ha
  have h := (hD (mem_image_of_mem _ (sub ha))).trans hC
  simp only [price, max_le_iff] at h
  obtain ⟨⟨inv, up⟩, av, ratio⟩ := h
  obtain ⟨hn, hp⟩ := an a (sub ha)
  have lo : C⁻¹ ≤ ‖sp a‖ := by
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hn) inv
  exact ⟨⟨⟨lo, up⟩, av⟩, (div_le_iff₀ hp).mp (le_sub_iff_add_le'.mpr ratio)⟩

lemma paged (i) : ∀ᶠ C in atTop, (F).Paged T i C := by
  filter_upwards [r.bounded i] with C h
  refine {
    isOpen := r.page_open i
    box := fun _ ha => (h _ ha).1
    ratio := fun ha => (h _ (subset_closure ha)).2
    angle := ?_
    σ_cd := fun hl => (r.switch i (tags_wide hl)).cd
    ofPage_cd := r.ofPage_cd
    bij := ⟨fun _ => σ_page, (show LeftInvOn _ _ _ from fun _ => r.left i).injOn, subset_rfl⟩
    wav := r.page_wav i
    vertical := r.vertical }
  rintro _ ⟨l, hl, rfl⟩
  exact r.angle i (tags_wide hl)

end Route

/-! ## Far past inverse

The forward comoving chart is already controlled by `drift`. To
control its inverse, use a slightly larger lane system about each
node: this provides left inversion even when going to the edge of
the actual lane.
-/

/-- A spare inverse label chart using only fundamental incoming rays. -/
def spare (s : Show θ) (f : Fleet n) (i : Fin n) (x : V 4) : Ray.Label :=
  Classical.epsilon fun l => l ∈ f.tags ∧ Inbound s.site.shell (f.sky i l) x

def returnMap (s : Show θ) (f : Fleet n) (i : Fin n) (z : V 4) :=
  (spare s f i (rewind s.toTake z)).pack (z 0)

namespace Route

variable (r : Route φ R s J q)
include r

variable {i : Fin n} {l : Ray.Label} {x : V 4}

lemma spare_eq (hl : l ∈ (F).tags) (hx : Inbound S ((F).sky i l) x) :
    spare s F i x = l := by
  let m := spare s F i x
  obtain ⟨hm, hy⟩ : m ∈ (F).tags ∧ Inbound S ((F).sky i m) x :=
    Classical.epsilon_spec (show ∃ m, m ∈ (F).tags ∧ Inbound S ((F).sky i m) x from ⟨_, hl, hx⟩)
  have e := r.clash (k := 0) (j := i) (tags_wide hl) (tags_wide hm)
    ((r.radius_le hx.1.mem).trans r.plus) ((r.spray i (tags_wide hl)).via_iff.mp hx.1).1
  rw [tick_zero, add_zero] at e
  exact ((e ((r.spray i (tags_wide hm)).via_iff.mp hy.1).1).2.2.resolve_right
    (fun h => hx.2.ne (congrFun h 0))).symm

lemma spare_on [LensAPI] (hx : (F).On i .back l x) : spare s F i x = (F).label x :=
  (r.spare_eq (tags_of hx.small) ⟨hx.via, by simpa [Half.sign] using hx.side⟩).trans
    (r.full.on_label hx).symm

lemma return_germ [LensAPI] {z} (hx : (F).On i .back l (rewind T z)) :
    (F).B T =ᶠ[𝓝 z] returnMap s F i := by
  filter_upwards [r.cd_rewind.continuous.continuousAt.eventually (r.full.near_on hx)] with y hy
  rw [returnMap, r.spare_on hy]
  rfl

variable {y : Hy (V 4)}

omit r in
lemma deep_label (hy : Deep l.flat y) : Near (𝓝 l) (Label.unpack y) := by
  have h := hy.near.map_nhds (Label.cd_unpack (m := ∞)).continuous.continuousAt
  change Near (𝓝 (Label.unpack (l.pack 0))) _ at h
  rw [Label.unpack_pack] at h
  simpa only [Label.unpack, sp_sub, sp_tx, sub_zero] using h

lemma deep_earlier (i) (hl : l ∈ (F).tags) (hy : Deep l.flat y) :
    Ev (y 0 < ((F).sky i (Label.unpack y)).t) := by
  have a := (deep_label hy).map_nhds (r.spray i (tags_wide hl)).nozzle.cd.continuousAt
  obtain ⟨t, ht⟩ := exists_lt ((F).sky i l).t
  filter_upwards [hy.time.ev (eventually_le_atBot t), (Near.const _).ev_lt (a.fst.apply 0) ht]
    with _ h h'
  exact lt_of_le_of_lt h h'

lemma return_left (i) (hl : l ∈ (F).tags) (hy : Deep l.flat y) :
    Ev (returnMap s F i ((F).A T i y) = y) := by
  filter_upwards [(deep_label hy).open (tags_open _) hl, r.deep_earlier i hl hy] with _ hu ht
  rw [returnMap, A_time, A, Function.comp_apply, r.rewind_unwind, r.spare_eq hu]
  · exact Label.pack_unpack _
  · exact ⟨(r.spray i (tags_wide hu)).past_via ht.le, ht⟩

lemma forward_drift (i) (hl : l ∈ (F).tags) :
    Drift (pace s) ((F).A T i) ((F).A₀ T i) l.flat :=
  r.drift (r.spray i (tags_wide hl))

omit r in
lemma initial (i) (l : Ray.Label) : sp ((F).A₀ T i (tx 0 l.flat)) = (F).σ T i l :=
  arrival₀_initial _ _ _

lemma return_drift (i) (hl : l ∈ (F).tags) :
    Drift (pace s) (returnMap s F i) ((F).B₀ T i) ((F).σ T i l) := by
  rw [← initial]
  refine (r.forward_drift i hl).inverse (fun _ => r.return_left i hl)
    ?_ (fun _ => rfl) ?_ (fun _ => rfl)
  · have : ∀ᶠ x in 𝓝 (l.pack 0), Label.unpack x ∈ (F).tags :=
      (Label.cd_unpack (m := ∞)).continuous.continuousAt.eventually
        ((tags_open _).eventually_mem (by simpa))
    filter_upwards [this] with x hx
    rw [B₀, A₀_time, A₀, sp_tx, r.left i hx, Label.pack_unpack]
  · intro t
    funext z
    simp [offset, B₀, sp_add, Label.pack, ← tx_sub]

lemma vertical₀ {a} (ha : a ∈ (F).page T i) :
    0 < pd 1 ((F).B₀ T i) (tx 0 a) 1 := by
  have t := HasTan.id (tx 0 a) (Pi.single 1 1)
  have ht : sp (tx 0 a) ∈ (F).page T i := by simpa
  have l := t.sp.comp (HasTan.of_diff ((r.ofPage_cd ht).differentiableAt (by decide)))
  have e : fderiv ℝ ((F).B₀ T i) _ _ = _ := ((t.eval 0).tx (l.fst.tx l.snd)).eq
  have h : sp (Pi.single 1 1 : V 4) = Pi.single 0 1 := by
    ext i; fin_cases i <;> rfl
  rw [pd, e, h]
  exact r.vertical ht

lemma vertical_near (i) (hl : l ∈ (F).tags) {z : Hy (V 4)}
    (hz : Deep ((F).σ T i l) z)
    (he : Ev ((F).B T =ᶠ[𝓝 z] returnMap s F i)) :
    ∃ p > 0, Near (𝓝 p) (pd 1 ((F).B T) z 1) := by
  have h := (r.return_drift i hl).fderiv_near hz
  refine ⟨_, r.vertical₀ (i := i) (σ_page hl), ?_⟩
  have f : Continuous (fun A : V 4 →L[ℝ] V 4 => A (Pi.single 1 1)) :=
    continuous_id.clm_apply continuous_const
  exact ((h.map_nhds f.continuousAt).apply 1).congr (he.mono fun h => by rw [pd, h.fderiv_eq])

end Route

namespace Route

variable (r : Route φ R s J q)
include r

variable {x y z : Hy (V 4)} {u : Hy Ray.Label} {j : Hy (Fin n)} {i : Fin n}
  {h : Hy Half}

omit r in
lemma finite_value {α : Type*} [Finite α] (u : Hy α) : ∃ i, Ev (u = i) :=
  fin_some (.of_forall (by intro; exact ⟨_, rfl⟩))

lemma label_limit' (hy : Ev (u ∈ (F).labels)) :
    ∃ l ∈ (F).tags, Near (𝓝 l) u := by
  obtain ⟨l, hl, hu⟩ := r.label_limit (hy.mono fun h => le_of_lt h)
  exact ⟨l, hl.trans_lt (by norm_num), hu⟩

lemma deep_limit (hy : Ev (Label.unpack y ∈ (F).labels)) (ht : Near atBot (y 0)) :
    ∃ l ∈ (F).tags, Deep l.flat y := by
  obtain ⟨l, hl, hu⟩ := r.label_limit' hy
  exact ⟨_, hl, (Label.deep hu ht).congr (.of_forall (Label.pack_unpack _))⟩

variable [LensAPI]

/-- A reading in the deep past; the estimates are from drift in both directions. -/
lemma trip (on : Ev ((F).On j .back (Label.unpack y) x))
    (time : Ev (x 0 = y 0)) (eq : Ev (unwind T x = z)) (t : Near atBot (x 0)) :
    (F).Trip T j y x z := by
  obtain ⟨i, ji⟩ := finite_value j
  obtain ⟨l, hl, dy⟩ := r.deep_limit (on.mono fun h => h.small) (t.congr time)
  have dr := r.forward_drift i hl
  have br := r.return_drift i hl
  have ey : Ev ((F).map j y = x) := (time.and on).mono fun h => by
    rw [Fleet.map, ← h.1, h.2.eq]
  have uy : Ev ((F).A T i y = unwind T x) := (ji.and ey).mono fun h => by
    rw [A, Function.comp_apply, ← h.1, h.2]
  have u := dr.deep dy
  rw [initial] at u
  have w : Wake s ((F).σ T i l) x := ⟨u.congr uy, r.angle i (tags_wide hl)⟩
  have dz := w.toDeep.congr eq
  have scale := w.scale r.toCrew
  have ez : Ev (rewind T z = x) := eq.mono fun h => by rw [← h, r.rewind_unwind]
  have germ : Ev ((F).B T =ᶠ[𝓝 z] returnMap s F i) := by
    filter_upwards [on, ez, ji] with _ h e e'
    exact r.return_germ (l := Label.unpack y) (by rwa [e, ← e'])
  obtain ⟨p, pp, pn⟩ := r.vertical_near i hl dz germ
  refine {
    tiny := r.d_small.mpr dy.time
    on_ := on
    time := time.and ((ez.and time).mono fun h => (congrFun h.1 0).trans h.2)
    unwind := eq
    rewind := ez
    map := ey
    inv := (on.and time).mono fun h => by rw [r.full.inv_eq h.1, h.2, Label.pack_unpack]
    through := ?_
    jet_A := (dr.sp_jets dy).congr ?_
    jet_B := (br.sp_jets dz).congr ?_
    err_A := (dr.err dy).congr ?_
    err_B := (br.err dz).congr ?_
    pos := pn.ev_pos pp
    lower := (bounded_unit pn pp.ne').2
    rho := scale.1
    scale := scale.2 }
  · exact (ji.and (dz.space.open (r.page_open i) (σ_page hl))).mono fun h => by
      rw [h.1]; exact h.2
  · exact ji.mono fun h => by rw [h]
  · exact germ.mono fun h => h.fun_comp sp
  · exact ji.mono fun h => by rw [h]
  · filter_upwards [ji, germ] with _ h g
    rw [h]
    exact g.sub (EventuallyEq.refl ..)

lemma deep_on (j : Hy (Fin n)) (hy : Ev (Label.unpack y ∈ (F).labels)) (ht : Near atBot (y 0)) :
    Ev ((F).On j .back (Label.unpack y) ((F).map j y)) := by
  obtain ⟨i, ji⟩ := finite_value j
  obtain ⟨l, hl, dy⟩ := r.deep_limit hy ht
  filter_upwards [ji, hy, r.deep_earlier i hl dy] with _ e h ht
  rw [e]
  exact (r.full.past i h ht).on

lemma forward (j : Hy (Fin n)) (hy : Ev (Label.unpack y ∈ (F).labels))
    (hd : s.rates.d 0 (y 0) ≺ 1) : (F).Trip T j y ((F).map j y) ((F).A T j y) :=
  r.trip (r.deep_on j hy (r.d_small.mp hd)) (.of_forall rfl) (.of_forall rfl)
    (r.d_small.mp hd)

lemma back (on : Ev ((F).On j h u x)) (hd : s.rates.d 0 (x 0) ≺ 1) :
    Ev (h = .back) ∧ (F).Trip T j ((F).inv x) x (unwind T x) := by
  have t := r.d_small.mp hd
  have hm : Ev ((F).On j h (Label.unpack ((F).inv x)) x) := on.mono fun h => by
    rw [r.full.inv_eq h, Label.unpack_pack]; exact h
  have f := r.deep_on j (hm.mono fun h => h.small) t
  have he := (hm.and f).mono fun h => side_eq h.1.side h.2.side
  refine ⟨he, r.trip ?_ (.of_forall rfl) (.of_forall rfl) t⟩
  filter_upwards [he, hm] with _ e h
  rwa [← e]

lemma read (hz : Ev (sp z ∈ (F).page T j)) (small : Ev ((F).size ((F).ofPage T j (sp z)) ≤ 15))
    (hd : s.rates.d 0 (z 0) ≺ 1) : (F).Trip T j ((F).B T z) (rewind T z) z := by
  obtain ⟨i, ji⟩ := finite_value j
  obtain ⟨l, hl, hu⟩ := r.label_limit small
  have h : l ∈ (F).labels := hl.trans_lt (by norm_num)
  have t := r.d_small.mp hd
  have dz : Deep ((F).σ T i l) z := by
    refine ⟨t, (hu.map_nhds (r.switch i (le_wide h)).cd.continuousAt).congr ?_⟩
    filter_upwards [ji, hz] with _ e h
    rw [← e]
    exact (ofPage_spec h).2
  refine r.trip ?_ (.of_forall rfl) (.of_forall (r.unwind_rewind _)) t
  rw [← initial] at dz
  refine (r.forward_drift i (tags_of h)).onto
    (P := fun z => (F).On j .back (Label.unpack ((F).B T z)) (rewind T z)) ?_ dz
  intro y dy
  filter_upwards [r.deep_on i ((deep_label dy).open (labels_open _) h) dy.time, ji]
    with _ on e
  rw [e, B, Function.comp_apply, A, Function.comp_apply, r.rewind_unwind,
    r.full.inv_eq on, Label.unpack_pack]
  exact on

end Route

/-! ## Halo and clearance at the source -/

namespace Route

variable (r : Route φ R s J q)
include r

section

variable {x : Hy (V 4)} {j : Hy (Fin n)} {u : Hy Ray.Label}
  (tr : Ev (Trace s.site.shell ((packet s J q).sky j u) x))
  (hu : Ev ((packet s J q).size u ≤ 16))
  (hr : Ev (radius x ≤ R))

include tr hu hr

lemma wake (b : Near (𝓝 0) (s.view.coord x) ∨ Near atBot (x 0)) :
    (∃ i a, a ∈ (F).page T i ∧ Wake s a x) ∧ Ev (Inbound S ((F).sky j u) x) := by
  obtain ⟨i, ji⟩ := finite_value j
  obtain ⟨l, hl, nu⟩ := r.label_limit hu
  have ti := r.spray i (hl.trans (by norm_num))
  rcases r.prospect ti nu ((ji.and tr).mono fun h => by rw [← h.1]; exact h.2) (.const R) hr with
    ⟨y, my, ty, -⟩ | ⟨w, ib⟩
  · rcases b with b|t
    · exact (ti.misses ty ((r.coord_zero y).mp
        ((my.map_nhds r.coord_cd.continuous.continuousAt).unique b))).elim
    obtain ⟨a, ha⟩ := exists_lt (y 0)
    obtain ⟨_, h, h'⟩ := (((Near.const _).ev_lt (my.apply 0) ha).and
      (t.ev (eventually_le_atBot a))).exists_point
    exact (h.not_ge h').elim
  exact ⟨⟨i, _, σ_page (hl.trans_lt (by norm_num)), w⟩,
    (ji.and ib).mono fun h => by rw [h.1]; exact h.2⟩

lemma tiny_iff :
    Near (𝓝 0) (s.view.coord x) ↔ Near atBot (x 0) := by
  constructor
  · intro b
    obtain ⟨_, _, _, w⟩ := (r.wake tr hu hr (.inl b)).1
    exact w.time
  · intro t
    obtain ⟨_, _, _, w⟩ := (r.wake tr hu hr (.inr t)).1
    exact w.coord r.toCrew

end

lemma tail [LensAPI] : ∀ᶠ C in atTop, (F).Tail T C := by
  filter_upwards [eventually_all.mpr r.paged, eventually_gt_atTop 10] with C p c
  refine {
    cost := c
    paged := p
    unique := ?_
    tiny_iff := ?_
    back := r.back
    forward := fun i => r.forward i
    read := r.read }
  · rintro i j _ k ⟨l, hl, rfl⟩ ⟨m, hm, e⟩
    have f := r.page (i := i) (j := j) (k := -k) (tags_wide hl) (tags_wide hm)
    rw [blow, r.period_eq, Int.cast_neg, neg_mul, neg_neg] at f
    exact ⟨neg_eq_zero.mp (f e.symm).2.1, (f e.symm).1⟩
  · intro i h l x hx
    show ‖s.view.coord x‖ ≺ 1 ↔ s.rates.d 0 (x 0) ≺ 1
    rw [← near_zero_iff, r.d_small, ← r.tiny_iff (hx.mono r.trace)
      (hx.mono fun h => le_of_lt h.small) (hx.mono fun h => r.radius_le h.field)]
    exact tendsto_zero_iff_norm_tendsto_zero.symm

lemma wake_lanes {x : Hy (V 4)} (hx : Ev (x ∈ closure (F).lanes)) (hne : Ev (x ∉ source S))
    (b : Near (𝓝 0) (s.view.coord x)) :
    (∃ k : Hy ℤ, ∃ i a, a ∈ (F).page T i ∧ Wake s a (x + tick S k)) ∧
    Ev (∀ M : Mold, M.Built s.ref → ∀ u w, |u| ≤ 2 → |w| ≤ 2 → x ∈ M.D s.view u w) := by
  obtain ⟨i, hi⟩ := ev_exists.mp ((hx.and hne).mono fun h => r.audit h.1 h.2)
  obtain ⟨k, hk⟩ := ev_exists.mp hi
  obtain ⟨l, hl⟩ := ev_exists.mp hk
  simp only [r.step, sub_eq_add_neg, ← tick_neg] at hl
  have hr := hx.mono fun h =>
    (radius_tick (g := S) (-k) x).le.trans (r.audit_radius h)
  obtain ⟨w, ib⟩ := r.wake hl.right hl.left hr
    (.inl (by simpa only [r.coord_per]))
  refine ⟨⟨-k, w⟩, ?_⟩
  filter_upwards [hl.left, ib] with _ h ib M m _ _ hu hw
  have := (r.spray i (h.trans (by norm_num))).past_D r.toCrew m hu hw ib.1 ib.2.le
  simpa using r.D_per m this k

omit r in
lemma private_radius {f : V 4 → V 3} {P : V 4 → Prop}
    (h : ∀ x : Hy (V 4), Near (𝓝 0) (f x) → Ev (P x)) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, ‖f x‖ ≤ e → P x :=
  eventually_iff_near.mpr fun _ he => ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    h _ (near_zero_bound he hx)

lemma halo {C} (t : (F).Tail T C) : ∀ᶠ e in 𝓝 (0 : ℝ), (F).Halo T e C := by
  have c : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, ‖s.view.coord x‖ ≤ e → x ∉ closure (F).collision := by
    refine private_radius fun x b => ev_not.mpr fun hx => ?_
    obtain ⟨k, y, hy, yn⟩ := r.near_source x (r.coord_near.mp b)
    have rad := (yn.map_nhds cont_radius.continuousAt).le (.const φ.rho)
      (hx.mono fun h => (radius_tick _ _).le.trans (r.collision h).1.le)
    exact (r.tube_props (rad.trans_lt r.small)).2.2 hy
  have l : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, ‖s.view.coord x‖ ≤ e → x ∈ closure (F).lanes →
      |s.view.v x| ≤ (C - 9) * s.view.ρ x := by
    refine private_radius fun x b => ev_imp.mpr fun hx => ?_
    by_cases h : Ev (x ∈ source S)
    · exact h.mono fun h => by rw [r.v_zero h, r.rho_zero h, mul_zero, abs_zero]
    obtain ⟨_, i, a, ha, w⟩ := (r.wake_lanes hx (ev_not.mpr h) b).1
    have q := w.ratio r.toCrew (((t.paged i).ratio ha).trans_lt
      (mul_lt_mul_of_pos_right (show C - 10 < C - 9 by linarith) (r.weights.rho_pos w.angle)))
    simp only [View.v, View.ρ, r.coord_per] at q
    exact q.mono fun h => h.le
  filter_upwards [c, l] with e hc hl
  exact ⟨fun hx => lt_of_not_ge fun h => hc _ h hx, fun hx h => hl _ h hx⟩

lemma tangent (c : ℝ) (hc : 0 < c) : ∃ δ > 0, ∀ t x,
    tx t x ∈ closure (F).lanes → ‖x - ((S).red t).1‖ < δ →
      |((S).red t).2 ⬝ᵥ (x - ((S).red t).1)| ≤ c * ‖x - ((S).red t).1‖ := by
  have : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, ‖delta S x‖ ≤ e → x ∈ closure (F).lanes →
      |tilt S x| ≤ c * ‖delta S x‖ := by
    refine private_radius fun x b => ev_imp.mpr fun hx => ?_
    by_cases h : Ev (x ∈ source S)
    · exact h.mono fun h => by rw [tilt, delta, h, sub_self]; simp
    obtain ⟨_, _, _, _, w⟩ := (r.wake_lanes hx (ev_not.mpr h) (r.coord_near.mpr b)).1
    simpa only [r.tilt_per, r.delta_per] using w.tangent r.toCrew hc
  obtain ⟨δ, hd, h⟩ := (frequently_gt_nhds (0 : ℝ)).and_eventually this |>.exists
  refine ⟨_, hd, fun t x hx hb => ?_⟩
  specialize h (tx t x)
  rw [tilt, delta, sp_tx, tx_zero] at h
  exact h hb.le hx

variable [LensAPI] [LocalTheory] [MoldAPI] [Lor.PathCalc]

lemma license : ∀ᶠ e in 𝓝 (0 : ℝ), (F).License s e := by
  have : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ x, ‖s.view.coord x‖ ≤ e → x ∈ closure (F).lanes →
      x ∉ source S →
      ∀ M : Mold, M.Built s.ref → ∀ u w, |u| ≤ 2 → |w| ≤ 2 → x ∈ M.D s.view u w :=
    private_radius fun _ b => ev_imp.mpr fun hx => ev_imp.mpr fun hne =>
      (r.wake_lanes hx hne b).2
  filter_upwards [this] with e h
  refine ⟨fun b sm hu hw => r.core b sm hu hw, ?_⟩
  rintro M u w b lt hu hw x ⟨hx, hc⟩
  by_cases s₀ : x ∈ source S
  · exact .inr s₀
  refine .inl ((M.mem_D ..).mpr ⟨hc, fun hv => ?_⟩)
  exact ((M.mem_D ..).mp (h x (hv.trans lt.le) hx s₀ M b u w hu hw)).2 hv

lemma fees : ∃ C e, 0 < e ∧ (F).Tail T C ∧ (F).Halo T e C ∧ (F).License s e := by
  obtain ⟨C, t⟩ := r.tail.exists
  obtain ⟨e, he, h⟩ := ((frequently_gt_nhds _).and_eventually ((r.halo t).and r.license)).exists
  exact ⟨_, _, he, t, h⟩

end Route

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray
