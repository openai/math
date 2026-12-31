module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APISite
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.DiagPhasePages

/-!
# Density for hard pairs; schedules of events

Tools to work with the low events and their hard pairs (ADS Xray,
summation). In particular each frame is in scale range.

* `spine`: low events. With factor nonzero: station.
* `book`: aggregation of entries into a net per event.

We also give a calculus for pricing the surfaces against which
these nets are tested. `Glow` controls both Lipschitz regularity
and tests against nets. `gauss_abs` gives the crude ray bound
without relying on cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Micro RM Years Action Front WGeo Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open scoped FastInstances FastInstances.Normed Years.TimePrice RM.BudgetPrice

section Book
variable [Request] [Design] [Scene]

/-! ## Small sums -/

section
variable {J : Type}

def Few (s : Hy (Finset J)) : Prop := s.card ≲[faint] 1

namespace Few
variable {s : Hy (Finset J)} {a : Hy ℝ} {E : Type} [SeminormedAddCommGroup E]

theorem subset (hs : Few s) {t : Hy (Finset J)} (ht : Ev (t ⊆ s)) : Few t :=
  (Budget.Bound.of_le (.of_forall (Nat.cast_nonneg _))
    (ht.mono fun h => Nat.cast_le.mpr (Finset.card_le_card h))).trans hs

theorem sum (hs : Few s) {f : Hy (J → ℝ)}
    (hf : ∀ j : Hy J, Ev (j ∈ s) → f j ≲[faint] a) :
    ∑ j ∈ s, f j ≲[faint] a :=
  GRel.post (GRel.hsum_const hf) (Budget.Bound.mul_left hs .rfl)

theorem norm_sum (hs : Few s) {f : Hy (J → E)}
    (hf : ∀ j : Hy J, Ev (j ∈ s) → ‖f j‖ ≲[faint] a) :
    ‖∑ j ∈ s, f j‖ ≲[faint] a :=
  GRel.post (GRel.norm_hsum_const hf) (Budget.Bound.mul_left hs .rfl)

theorem coarse_card (hs : Few s) : s.card ≲[coarse] 1 := by
  unfold Few at hs
  price [hs]

theorem norm_sum_tiny (hs : Few s) {f : Hy (J → E)}
    (hf : ∀ j : Hy J, Ev (j ∈ s) → coarse.Little ‖f j‖ a) :
    coarse.Little ‖∑ j ∈ s, f j‖ a :=
  GRel.post (GRel.norm_hsum_const hf) (hs.coarse_card.mul_left .rfl)

end Few
end

abbrev pairs [UIdx] (e : Event) := hardPairs e.tile.G

private theorem few_product [DyadAPI] : Few (dyads ×ˢ dyads) := by
  simp only [Few, Finset.card_product, Nat.cast_mul]
  exact dyads_card.mul_left dyads_card

theorem few_pairs [DyadAPI] (e : Hy Event) : Few (pairs e) := by
  refine few_product.subset (t := pairs e) ?_
  filter_upwards with _
  rintro a ha
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp ha).1
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp hb).1⟩

variable {e f : Hy Event} {z : Hy (ℝ × ℝ)} {i : HPane}
local notation "R" => e.tile.R
local notation "G" => e.tile.G

def Ticket (u : Hy Event) (pq : Hy (ℝ × ℝ)) : Prop := Ev (pq ∈ pairs u)

theorem Ticket.ends (h : Ticket e z) :
    Ev (G * N ^ (-0.04 : ℝ) ≤ z.1 ∧ z.1 ≤ G ∧ G * N ^ (-0.04 : ℝ) ≤ z.2 ∧ z.2 ≤ G) := by
  filter_upwards [h] with _ h
  obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  exact ⟨(Finset.mem_filter.mp a).2.1, (Finset.mem_filter.mp a).2.2, (Finset.mem_filter.mp b).2⟩

section
variable [PaneAPI]

theorem lord_cost (u : Hy Event) : arc (mark (lord u)) u.center.1 ≲ 1 :=
  .of_le (.of_forall (arc_nonneg ..)) (.of_forall (lord_close _))

theorem lord_cost' (u : Hy Event) : arc u.center.1 (mark (lord u)) ≲ 1 :=
  (Bound.of_ev_eq (.of_forall (arc_comm ..))).trans (lord_cost u)

theorem neighbors_galaxy (h : Ev (Neighbors e f)) : Galaxy (lord e) (lord f) := by
  have h₁ : arc e.center.1 f.center.1 ≲ d ^ (-0.2 : ℝ) :=
    .of_le (.of_forall (arc_nonneg ..)) (h.mono fun h => h.2)
  have hs : 1 ≲ d ^ (-0.2 : ℝ) := by price []
  have h₂ := (arc_tri_bound ..).trans (Bound.add h₁ ((lord_cost' f).trans hs))
  exact (arc_tri_bound ..).trans ((Bound.add ((lord_cost e).trans hs) h₂).trans
    (win_pow (by norm_num)).bound)

theorem halo_cost (hi : Halo i (lord e)) :
    arc (mark i) e.center.1 ≲ d ^ (-2 : ℝ) :=
  (arc_tri_bound ..).trans (Bound.add hi ((lord_cost e).trans (by price [])))

end

/-! ## Scheduled events -/

section
variable [Mosaic]

open Classical in
def spine [UIdx] : Finset Event := events.filter Low

open Classical in
theorem mem_spine [UIdx] (u) : u ∈ spine ↔ u ∈ events ∧ Low u := Finset.mem_filter

theorem few_spine [Pace] [SiteAPI] : Few spine :=
  Few.subset SiteAPI.card (.of_forall fun h => ((mem_spine _).mp h).1)

structure Scheduled (e' : Hy Event) : Prop where
  mem : Ev (e' ∈ spine)

structure Station [Span] (e' : Hy Event) : Prop extends Scheduled e' where
  factor : Ev (e'.tile.factor tT ≠ 0)

namespace Scheduled
variable (h : Scheduled e)
include h

theorem event : Ev (e ∈ events) := h.mem.mono fun h => ((mem_spine _).mp h).1

theorem low : Ev (e.k * R ≤ N ^ (2 * thicken)) :=
  h.mem.mono fun h => ((mem_spine _).mp h).2

variable [Pace] [SiteAPI]

theorem site : ∃ C : ℝ, 1 ≤ C ∧ Ev (Site C e) := exists_site h.event

theorem radius : Ev (0 < R ∧ R ≤ 1) :=
  let ⟨_,_,hg⟩ := h.site; hg.mono fun s => ⟨s.pos, s.hi⟩

theorem gear : Ev (0 < G ∧ G ≤ m ^ (-1.5 : ℝ) ∧ N ≤ G * R) :=
  let ⟨_,_,hg⟩ := h.site; hg.mono fun s => ⟨zero_lt_one.trans_le s.gear, s.G_hi, s.short⟩

theorem one : Ev (1 ≤ e.k) := let ⟨_,_,hg⟩ := h.site; hg.mono fun s => s.one

theorem many (hz : Ticket e z) : Ev (N ^ (0.95 : ℝ) ≤ z.1 * R) := by
  price [hz.ends,h.gear,h.radius]

theorem size (hz : Ticket e z) : Ev (0 < z.1 ∧ z.1 ≤ G ∧ 0 < z.2) := by
  price [h.gear,hz.ends]

theorem shape (hz : Ticket e z) : EntryShape e z.1 z.2 where
  scale := {
    p_pos := (h.size hz).mono And.left
    R_pos := h.radius.mono And.left
    R_le := h.radius.mono And.right
    high := by price [h.many hz]
    p_poly := by price [h.size hz,h.gear]
  }
  pos := (h.size hz).mono fun g => g.2.2

theorem gap : Ev (e.k ≤ G * N ^ (-0.99 : ℝ)) := by
  have := h.low
  unfold thicken at this
  price [this,h.gear,h.radius,h.one]

theorem spacious (hk : Ev (lowRadius < e.k)) : Spacious e := by
  obtain ⟨_,_,hg⟩ := h.site
  have hm : Ev (min 1 (N^thicken / e.k) ≤ R) :=
    hg.mono fun s => le_trans (le_max_right ..) s.lo
  simp only [min_le_iff, ev_or] at hm
  unfold Spacious
  rcases hm with hm|hm
  · unfold lowRadius at hk
    price [hm,hk]
  · unfold thicken at hm
    price [hm,h.one]

end Scheduled

theorem scheduled_low [Pace] [SiteAPI] (he : Ev (e ∈ events)) (hk : Ev (e.k ≤ lowRadius)) :
    Scheduled e ∧ Ev (R = 1) := by
  obtain ⟨_,_,hg⟩ := exists_site he
  have h1 : Ev (1 ≤ e.k) := hg.mono fun s => s.one
  have hd : Ev (1 ≤ N^thicken / e.k ∧ e.k ≤ N ^ (2 * thicken)) := by
    unfold thicken
    unfold lowRadius at hk
    price [hk,h1]
  have hr : Ev (R = 1) := by
    filter_upwards [hg,hd] with _ s p
    exact s.hi.antisymm ((le_min le_rfl p.1).trans ((le_max_right ..).trans s.lo))
  refine ⟨⟨?_⟩, hr⟩
  filter_upwards [hd,hr,he] with _ p hr he
  refine (mem_spine _).mpr ⟨he,?_⟩
  unfold Low; rw [hr,mul_one]; exact p.2

namespace Station
variable [Span] (h : Station e)
include h

variable [PaneAPI]

theorem play (hi : Halo i (lord e)) : Playing i e where
  band := h.event.mono fun h => Finset.mem_insert_of_mem ((mem_events _).mp h).1
  tile := h.event.mono fun h => ((mem_events _).mp h).2
  factor := h.factor
  halo := halo_cost hi

variable [Pace] [SiteAPI] [GoodSpan]

theorem same (hi : Halo i (lord e)) : G ≐ P (mark i) := by
  price [(h.play hi).gear]

theorem head (hi : Halo i (lord e)) : e.k ≺[faint] P (mark i) * N ^ (-0.98 : ℝ) := by
  price [h.same hi,h.gap,h.one]

theorem ready (hi : Halo i (lord e)) : Ready i e where
  toPlaying := h.play hi
  gap := by price [h.head hi]

theorem session (hi : Halo i (lord e)) (hz : Ticket e z)
    (hb : BaseRadius i e) : Session i (patch e) z.1 where
  toVisit := (h.play hi).visit
  base := hb
  p_low := by
    change Ev (_ ≤ z.1 * R)
    price [h.many hz]
  p_high := by price [h.size hz,h.same hi]

end Station

omit [Request] [Design] [Scene] [Mosaic] in
private theorem width_core (p : ESU) (h : |ESU.z p| ≤ 0.1) : 0.1 ≤ Leak.width p := by
  unfold Leak.width
  apply le_add_of_nonneg_of_le (abs_nonneg _)
  by_contra! hh
  let y := S3.xyz p.2
  have sq {r : ℝ} (hr : |r| ≤ 0.1) : r * r ≤ 0.1 * 0.1 :=
    (abs_mul_abs_self r ▸ mul_self_le_mul_self (abs_nonneg _) hr)
  have im : y ⬝ᵥ y ≤ 3 * (0.1 * 0.1) :=
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => sq ((norm_le_pi_norm y i).trans hh.le))).trans
      (by norm_num)
  have s : p.2.val ⬝ᵥ p.2.val = 1 := p.2.property
  have bad : (1 : ℝ) ≤ 3 * (0.1 * 0.1) + 0.1 * 0.1 :=
    (s.symm.trans (dot_Q ..)).trans_le (add_le_add im (sq h))
  norm_num at bad

theorem Scheduled.base [Pace] [Span] [SiteAPI] (h : Scheduled e)
    (hz : Ev (|ESU.z e.center| ≤ 0.1)) : BaseRadius i e := by
  right
  filter_upwards [hz,h.radius] with _ hz hr
  exact ((mul_le_of_le_one_right (by norm_num) hr.2).trans (by norm_num)).trans
    (width_core _ hz)

end

/-! ## Density over all hard pairs -/

variable [Stage] [RakeData]

section
variable [UIdx] (u : Event)

def book (x y : Wave) : Net :=
  (pairs u).toList.flatMap fun pq => entry u pq.1 pq.2 x y

attribute [irreducible] book

def beat (x y : Wave) (K : Surface) : ℝ → ℂ :=
  ∑ pq ∈ pairs u, pulse u pq.1 pq.2 x y K

theorem beat_density (x y K t) :
    beat u x y K t = (patch u).cutoff t ^ 2 •
      density (patch u) u.tile.G x y t (fun ya => K (t,ya.1) ya.2) := by
  simp only [beat, Finset.sum_apply, pulse, ← Finset.smul_sum]
  rw [density]

theorem book_map_sum {A : Type} [AddCommMonoid A] (f : Strand → A) (x y) :
    ((book u x y).map f).sum = ∑ pq ∈ pairs u, ((entry u pq.1 pq.2 x y).map f).sum := by
  rw [book, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    Finset.sum_map_toList]; rfl

theorem book_credit (x y) :
    (book u x y).credit u = ∑ pq ∈ pairs u, (entry u pq.1 pq.2 x y).credit u :=
  book_map_sum ..

theorem book_integral (x y K) :
    (book u x y).integral K = ∑ pq ∈ pairs u, (entry u pq.1 pq.2 x y).integral K := by
  simp only [Net.integral, book_map_sum]

theorem beat_integral (x y K) :
    (book u x y).integral K = hintegral volume (beat u x y K) := by
  rw [book_integral, beat, map_sum]; exact Finset.sum_congr rfl fun _ _ => entry_pulse ..

theorem book_add (x x' y K) :
    (book u (x + x') y).integral K =
      (book u x y).integral K + (book u x' y).integral K := by
  simp only [book_integral, entry_add, Finset.sum_add_distrib]

theorem book_smul (r : ℂ) (x y K) :
    (book u (r • x) y).integral K = r • (book u x y).integral K := by
  simp only [book_integral, entry_smul, Finset.smul_sum]

variable [Yard]

/-- Internal geometry used also for continuity in parameters,
across different horizons. -/
structure Volume : Prop where
  site : ∃ C, Site C u
  pages (pq) (hp : pq ∈ pairs u) : ∃ M, Page u pq.1 pq.2 Yard.dome M

namespace Volume
variable {u} (h : Volume u)
include h

theorem book_symm (x y K) :
    (book u x y).integral K = (book u y x).integral K := by
  rw [book_integral, book_integral]
  exact Finset.sum_congr rfl fun pq hp =>
    let ⟨_,g⟩ := h.pages pq hp
    g.entry_symm ..

variable [TimeAPI] [BaseAPI]

theorem book_real {x} (hx : Fits 1 x) (hb : cbar x = x)
    {K : Surface} (hk : ∀ y a, conj (K y a) = K y a) :
    conj ((book u x x).integral K) = (book u x x).integral K := by
  rw [book_integral, map_sum]
  exact Finset.sum_congr rfl fun pq hp =>
    let ⟨_,g⟩ := h.pages pq hp
    g.entry_real hx hb hk

variable [Ray.FlowTheory]

theorem beat_integrable {x y} (hx : Fits (temp 1) x) (hy : Fits (temp 1) y)
    {K : Surface} (hk : Continuous (Function.uncurry K)) :
    Integrable (beat u x y K) volume :=
  integrable_finsetSum' _ fun pq hp =>
    let ⟨_,g⟩ := h.pages pq hp
    (g.pulse_regular hx hy hk).2

theorem book_wet {E : Type} [TopologicalSpace E]
    {x y : E → Wave} (hx : WContinuousOn (temp 1) x univ)
    (hy : WContinuousOn (temp 1) y univ)
    {K : E → Surface} (hk : Continuous (fun z : E × ESU × S2 => K z.1 z.2.1 z.2.2)) :
    Continuous (fun z => (book u (x z) (y z)).integral (K z)) := by
  simp only [book_integral]
  exact continuous_finsetSum _ fun pq hp =>
    let ⟨_,g⟩ := h.pages pq hp
    g.entry_wet hx hy hk

end Volume
end

variable [Yard]

/-! ## Credit -/

theorem book_good {x y : Hy Wave}
    (h : ∀ z' : Hy (ℝ × ℝ), Ticket e z' →
      Ev ((entry e z'.1 z'.2 x y).Good e (Ray.flow Yard.dome))) :
    Ev ((book e x y).Good e (Ray.flow Yard.dome)) := by
  have hh : Ev (∀ pq ∈ pairs e, (entry e pq.1 pq.2 x y).Good e (Ray.flow Yard.dome)) :=
    ev_forall.mpr fun z => ev_imp.mpr (h z)
  filter_upwards [hh] with _ h
  rw [book]; intro w hw
  obtain ⟨pq,hp,hw⟩ := List.mem_flatMap.mp hw
  exact h pq (Finset.mem_toList.mp hp) w hw

variable [Pace] [Mosaic] [SiteAPI] [Pages]

theorem Scheduled.volumeLaw (h : Scheduled e) : Ev (Volume e) := by
  have hh : Ev (∀ pq ∈ pairs e, ∃ M, Page e pq.1 pq.2 Yard.dome M) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    obtain ⟨M,hM⟩ := Pages.law (h.shape hz)
    exact hM.mono fun g => ⟨M,g⟩
  obtain ⟨C,_,g⟩ := h.site
  filter_upwards [g,hh] with _ g hh using ⟨⟨_,g⟩,hh⟩

theorem volumes : Ev (∀ u ∈ spine, Volume u) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun h => Scheduled.volumeLaw ⟨h⟩

namespace Scheduled
variable [Kit] [Dues] [Ray.FlowTheory] [DyadAPI]
variable (h : Scheduled e) {x y : Hy Wave} (hx : paper x) (hy : paper y)
include h hx hy

theorem book_pay :
    Paid e (book e x y) (G * (X opPath x * X opPath y)) where
  good := book_good fun _ hz => ((h.shape hz).pay hx hy).1
  credit := by
    simp only [book_credit]
    refine (few_pairs e).sum fun z hz =>
      ((h.shape hz).pay hx hy).2.trans (.mul ?_ .rfl)
    price [h.size hz]

theorem book_coarse : (book e x y).credit e ≲[coarse] 1 := by
  price [(h.book_pay hx hy).credit.mono (Budget.subpow_le_poly ..),
    h.gear,Dues.crude hx,Dues.crude hy]

theorem book_tiny
    (hs : ∀ z' : Hy (ℝ × ℝ), Ticket e z' → Quiet e z'.1 x ∨ Quiet e z'.1 y) :
    (book e x y).credit e ≺[coarse] 1 := by
  simp only [book_credit]
  refine strict_of_little_one (GRel.post (GRel.hsum_const fun z hz =>
    ((h.shape hz).tiny hx hy (hs z hz)).little) ?_)
  exact (few_pairs e).coarse_card.mul_left .rfl

end Scheduled

end Book

section
/-! ## Surfaces: prices for queries against the density

* `Fine` pays for Lipschitz norms in event units.
* `Gauss` pays for tests against nets of rays.
* `Glow` combines them.
-/

section
variable [Period]

def Pin (e : Event) (K : Surface) : Prop :=
  ∀ y a, K y a ≠ 0 → cdist y e.center ≤ 0.000001 * e.tile.R

structure Zone (e : Event) (K : Surface) : Prop where
  continuous : Continuous (Function.uncurry K)
  per : Per K
  pin : Pin e K

theorem cdist_nn (y z) : 0 ≤ cdist y z := le_max_of_le_right dist_nonneg

theorem cdist_le (y z) : cdist y z ≤ dist y z :=
  max_le_max (arc_le ..) le_rfl

end

variable [Request] [Design]

section
variable [Moment] {e : Event} {K : Surface} {a : ℝ}

theorem query_nn (hr : 0 < e.tile.R) (y b z c) : 0 ≤ queryDist e y b z c :=
  add_nonneg (div_nonneg (cdist_nn ..) hr.le) dist_nonneg

theorem query_continuous (hr : 0 < e.tile.R) (h : QueryLip e K a) :
    Continuous (Function.uncurry K) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have ha := (norm_nonneg _).trans (h.size p.1 p.2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let f (q : ESU × S2) := a * (dist q.1 p.1 / e.tile.R + dist q.2 p.2)
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : Tendsto f (𝓝 p) (𝓝 0) := (show f p = 0 by simp [f]) ▸ hf.continuousAt
  exact squeeze_zero (fun q => norm_nonneg _) (fun q =>
    (h.diff ..).trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_right (cdist_le ..) hr.le) _) ha)) h1

theorem query_per (h : QueryLip e K a) : Per K := by
  intro y
  funext b
  have hd : cdist (ESU.shift Period.len y) y = 0 := by
    unfold cdist
    change max (arc (y.1 + Period.len) y.1) (dist y.2 y.2) = 0
    have hw : arc (y.1 + Period.len) y.1 = arc y.1 y.1 := arc_periodic_left _ _
    rw [hw, arc_self, dist_self,max_self]
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  exact (h.diff ..).trans (by simp [queryDist, hd])

end

variable [Scene]

/-- Extract a uniform constant in a family of estimates. -/
theorem collect {J : Type*} [Nonempty J] {f g : Hy (J → ℝ)} {a : Hy ℝ}
    (h : ∀ j : Hy J, f j ≲[faint] a * g j) :
    ∃ b : Hy ℝ, Ev (0 ≤ b) ∧ (b ≲[faint] a) ∧ Ev (∀ j, f j ≤ b * |g j|) := by
  obtain ⟨c,hc,hp,h⟩ := faint.uniform (fun _ => True) f (fun j => a * g j) (fun j _ => h j)
  refine ⟨c * |a|, hp.mono fun h => mul_nonneg h.le (abs_nonneg _),
    (faint.bound_one.mpr hc).mul_left (.abs .rfl), ?_⟩
  filter_upwards [h] with _ h
  intro j
  rw [mul_assoc, ← abs_mul]
  exact (le_abs_self _).trans (h j trivial)

theorem collect_unit {J : Type*} [Nonempty J] {f : Hy (J → ℝ)} {a : Hy ℝ}
    (h : ∀ j : Hy J, f j ≲[faint] a) :
    ∃ b : Hy ℝ, Ev (0 ≤ b) ∧ (b ≲[faint] a) ∧ Ev (∀ j, f j ≤ b) := by
  simpa only [abs_one,mul_one] using
    collect (g := fun _ => 1) (a := a) (f := f) (by simpa only [mul_one])

theorem nadd {E : Type*} [SeminormedAddCommGroup E] {f g : Hy E} {a : Hy ℝ}
    (hf : ‖f‖ ≲[faint] a) (hg : ‖g‖ ≲[faint] a) :
    ‖f + g‖ ≲[faint] a :=
  (Budget.Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_add_le ..))).trans (hf.add hg)

structure Fine (e : Hy Event) (K : Hy Surface) (a : Hy ℝ) : Prop where
  pin : Ev (Pin e K)
  size (y : Hy ESU) (u : Hy S2) : ‖K y u‖ ≲[faint] a * softTax / e.tile.R
  diff (y : Hy ESU) (u : Hy S2) (z : Hy ESU) (v : Hy S2) :
    ‖K y u - K z v‖ ≲[faint] a * softTax / e.tile.R * queryDist e y u z v

variable {e : Hy Event} {K L : Hy Surface} {a b : Hy ℝ}
variable {J : Type} {s : Hy (Finset J)} {F : Hy (J → Surface)}
local notation "R" => e.tile.R

namespace Fine

theorem query (h : Fine e K a) (hr : Ev (0 < R)) :
    ∃ c : Hy ℝ, (c ≲[faint] a * softTax / R) ∧ Ev (QueryLip e K c) := by
  obtain ⟨c,hc,hc',h₁⟩ := collect_unit (f := fun p : ESU × S2 => ‖K p.1 p.2‖)
    (fun _ => h.size ..)
  obtain ⟨d,hd,hd',h₂⟩ := collect
    (f := fun p : ESU × S2 × ESU × S2 => ‖K p.1 p.2.1 - K p.2.2.1 p.2.2.2‖)
    (g := fun p => queryDist e p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun _ => h.diff ..)
  refine ⟨c + d,hc'.add hd',?_⟩
  filter_upwards [h₁,h₂,hc,hd,hr] with _ H G hc hd hr
  refine ⟨fun y u => (H (y,u)).trans (le_add_of_nonneg_right hd), fun y u z v => ?_⟩
  have hg := G (y,u,z,v)
  simp only [abs_of_nonneg (query_nn hr ..)] at hg
  exact hg.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (query_nn hr ..))

theorem zone (h : Fine e K a) (hr : Ev (0 < R)) : Ev (Zone e K) := by
  obtain ⟨_,_,g⟩ := h.query hr
  filter_upwards [g,h.pin,hr] with _ h hp hr using ⟨query_continuous hr h,query_per h,hp⟩

theorem of_query (hp : Ev (Pin e K)) (hq : Ev (QueryLip e K b))
    (hb : b ≲[faint] a * softTax / R) : Fine e K a where
  pin := hp
  size _ _ :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (hq.mono fun h => h.size ..)).trans hb
  diff _ _ _ _ :=
    (Budget.Bound.of_le (.of_forall (norm_nonneg _))
      (hq.mono fun h => h.diff ..)).trans (hb.mul .rfl)

theorem trans (h : Fine e K a) (g : a ≲[faint] b) : Fine e K b where
  pin := h.pin
  size y u := (h.size y u).trans ((g.mul .rfl).mul .rfl)
  diff y u z v := (h.diff y u z v).trans (((g.mul .rfl).mul .rfl).mul .rfl)

theorem congr (h : Fine e K a) (g : Ev (K = L)) : Fine e L a where
  pin := (h.pin.and g).mono fun ⟨h,g⟩ => g ▸ h
  size y u :=
    (Budget.Bound.of_ev_eq (g.mono fun h => by rw [h])).trans (h.size y u)
  diff y u z v :=
    (Budget.Bound.of_ev_eq (g.mono fun h => by rw [h])).trans (h.diff y u z v)

theorem add (h : Fine e K a) (g : Fine e L a) : Fine e (K + L) a where
  pin := by
    filter_upwards [h.pin,g.pin] with _ h g
    intro y u hu
    rcases ne_or_eq (K y u) 0 with hn | hz
    · exact h y u hn
    · exact g y u (by simpa only [Pi.add_apply,hz,zero_add] using hu)
  size y u := nadd (h.size y u) (g.size y u)
  diff y u z v := by
    simp only [Pi.add_apply,add_sub_add_comm]
    exact nadd (h.diff ..) (g.diff ..)

theorem smul (h : Fine e K a) (c : Hy ℝ) : Fine e (c • K) (c * a) where
  pin := h.pin.mono fun h y u hu => h y u fun he =>
    hu (by simp only [Pi.smul_apply,he,smul_zero])
  size y u := by
    simp only [Pi.smul_apply,norm_smul,mul_assoc,mul_div_assoc]
    simpa only [mul_div_assoc,Real.norm_eq_abs] using
      (Budget.Bound.refl c (b := faint)).abs.mul (h.size y u)
  diff y u z v := by
    simp only [Pi.smul_apply,← smul_sub,norm_smul,mul_assoc,mul_div_assoc]
    simpa only [mul_assoc,mul_div_assoc,Real.norm_eq_abs] using
      (Budget.Bound.refl c (b := faint)).abs.mul (h.diff y u z v)

theorem sum (hs : Few s)
    (h : ∀ j : Hy J, Ev (j ∈ s) → Fine e (F j) a) : Fine e (∑ j ∈ s, F j) a where
  pin := by
    have g : Ev (∀ j ∈ s, Pin e (F j)) := ev_forall.mpr fun j => ev_imp.mpr fun hj => (h j hj).pin
    filter_upwards [g] with _ h
    intro y u hu
    simp only [Finset.sum_apply] at hu
    obtain ⟨j,hj,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    exact h j hj y u hne
  size y u := by
    simp only [Finset.sum_apply]
    exact hs.norm_sum fun _ hj => (h _ hj).size ..
  diff y u z v := by
    simp only [Finset.sum_apply,← Finset.sum_sub_distrib]
    exact hs.norm_sum fun _ hj => (h _ hj).diff ..

end Fine

omit [Request] [Design] [Scene] in
theorem net_sum {s : Finset J} (n : Net) (f : J → Surface) :
    n.integral (∑ j ∈ s, f j) = ∑ j ∈ s, n.integral (f j) :=
  map_sum n.functional ..

omit [Request] [Design] [Scene] in
theorem net_add (n : Net) (f g : Surface) :
    n.integral (f + g) = n.integral f + n.integral g :=
  n.integral_add ..

omit [Request] [Design] [Scene] in
theorem net_smul (n : Net) (c : ℝ) (f : Surface) : n.integral (c • f) = c • n.integral f :=
  map_smul (n.functional.restrictScalars ℝ) ..

variable [Yard]

structure Gauss (e : Hy Event) (K : Hy Surface) (a : Hy ℝ) : Prop where
  test {n : Hy Net} (hn : Ev (n.Good e (Ray.flow Yard.dome))) :
    ‖n.integral K‖ ≲[faint] a * n.credit e

structure Glow (e : Hy Event) (K : Hy Surface) (a : Hy ℝ) : Prop
    extends Fine e K a, Gauss e K a

namespace Gauss

theorem testPaid (h : Gauss e K a) {n : Hy Net} (hn : Paid e n b) :
    ‖n.integral K‖ ≲[faint] a * b :=
  (h.test hn.good).trans (.mul .rfl hn.credit)

theorem trans (h : Gauss e K a) (g : a ≲[faint] b) : Gauss e K b where
  test hn := (h.test hn).trans (g.mul .rfl)

theorem congr (h : Gauss e K a) (g : Ev (K = L)) : Gauss e L a where
  test hn := (Budget.Bound.of_ev_eq (g.mono fun h => by rw [h])).trans (h.test hn)

theorem add (h : Gauss e K a) (g : Gauss e L a) : Gauss e (K + L) a where
  test hn := by simpa only [net_add] using nadd (h.test hn) (g.test hn)

theorem smul (h : Gauss e K a) (c : Hy ℝ) : Gauss e (c • K) (c * a) where
  test hn := by
    simp only [net_smul,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact Budget.Bound.mul (.abs .rfl) (h.test hn)

theorem sum (hs : Few s)
    (h : ∀ j : Hy J, Ev (j ∈ s) → Gauss e (F j) a) : Gauss e (∑ j ∈ s, F j) a where
  test hn := by
    simp only [net_sum]
    exact hs.norm_sum fun _ hj => (h _ hj).test hn

end Gauss

namespace Glow
variable (h : Glow e K a)
include h

theorem trans (g : a ≲[faint] b) : Glow e K b :=
  ⟨h.toFine.trans g,h.toGauss.trans g⟩

theorem congr (g : Ev (K = L)) : Glow e L a :=
  ⟨h.toFine.congr g,h.toGauss.congr g⟩

theorem add (g : Glow e L a) : Glow e (K + L) a :=
  ⟨h.toFine.add g.toFine,h.toGauss.add g.toGauss⟩

theorem smul (c : Hy ℝ) : Glow e (c • K) (c * a) :=
  ⟨h.toFine.smul _,h.toGauss.smul _⟩

theorem neg : Glow e (-K) a :=
  ((h.smul (-1)).trans (.mul_left (.const _) .rfl)).congr (.of_forall (neg_one_smul ..))

omit h
theorem zero : Glow e 0 a where
  pin := .of_forall (fun _ _ h => (h rfl).elim)
  size _ _ := by simp only [Pi.zero_apply,norm_zero]; exact .zero
  diff _ _ _ _ := by simp only [Pi.zero_apply,sub_zero,norm_zero]; exact .zero
  test {n} _ := by
    change ‖n.functional 0‖ ≲[faint] _
    simp only [map_zero,norm_zero]; exact .zero

theorem sum (hs : Few s)
    (g : ∀ j : Hy J, Ev (j ∈ s) → Glow e (F j) a) : Glow e (∑ j ∈ s, F j) a :=
  ⟨Fine.sum hs (fun _ hj => (g _ hj).toFine),Gauss.sum hs (fun _ hj => (g _ hj).toGauss)⟩

end Glow

end

/-! ## Absolute bound on a net test -/

section
variable {e : Event}

theorem patch_integral_bound (hr : 0 ≤ e.tile.R) {f : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hs : Function.support f ⊆ (patch e).time)
    (hf : ∀ t ∈ (patch e).time, ‖f t‖ ≤ b) :
    ‖∫ t, f t‖ ≤ b * e.tile.R := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (patch e).time)
    (fun _ ht => by_contra fun hn => ht (hs hn))]
  refine (norm_setIntegral_le_of_norm_le_const (Page.patch_compact e).measure_lt_top hf).trans
    (mul_le_mul_of_nonneg_left ?_ hb)
  unfold LocalScale.time
  simp only [← Real.dist_eq]
  change volume.real (Metric.closedBall e.center.1 (0.001 * e.tile.R)) ≤ _
  rw [Real.volume_real_closedBall (by positivity)]
  linarith

def route (flow : VFlow) (s : ℝ) (p : Directions) (t : ℝ) : Directions :=
  let q := flow .pos s t (p.1,p.2.val)
  (q.1, sph.toSph q.2)

theorem angle_ne (x : S2) : x.val ≠ 0 := by
  intro h
  have g : x.val ⬝ᵥ x.val = 1 := x.property
  rw [h, zero_dotProduct] at g
  exact zero_ne_one g

variable [Ray.FlowTheory] {g : Ray.Metric} (hg : Ray.Good g)
include hg

theorem route_continuous (s p) : Continuous (route (Ray.flow g) s p) := by
  have h := Ride.of_flow hg .pos s (z := (p.1,p.2.val)) (angle_ne p.2)
  have hc := h.continuous hg
  exact hc.fst.prodMk (continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (g := sph.toSph) (sph.continuousAt_toSph (h.ne t)) hc.snd.continuousAt)

variable {K : Surface} (hc : Continuous (Function.uncurry K))
include hc

theorem strand_integral {w : Strand} (hw : w.Good e (Ray.flow g)) :
    w.integral K = ∫ t, w.weight t * K (t,(w.path t).1) (w.path t).2 := by
  let z := route (Ray.flow g) e.center.1 (w.path e.center.1)
  apply hintegral_eq
  have eq : (fun t => w.weight t * K (t,(w.path t).1) (w.path t).2)
      = fun t => w.weight t * K (t,(z t).1) (z t).2 := by
    funext t
    by_cases ht : w.weight t = 0
    · rw [ht,zero_mul,zero_mul]
    · rw [show w.path t = z t from hw.ray t (hw.supp ht)]
  rw [eq]
  have hz : Continuous z := route_continuous hg ..
  exact (hw.c1.continuous.mul
    (hc.comp ((continuous_id.prodMk hz.fst).prodMk hz.snd))).integrable_of_hasCompactSupport
    (.of_support_subset_isCompact (Page.patch_compact e)
      (fun _ ht => hw.supp (left_ne_zero_of_mul ht)))

variable (hr : 0 ≤ e.tile.R) {b : ℝ} (hb : 0 ≤ b) (hk : ∀ y u, ‖K y u‖ ≤ b)
include hr hb hk

theorem strand_abs {w : Strand} (hw : w.Good e (Ray.flow g)) :
    ‖w.integral K‖ ≤ (b * e.tile.R) * w.cost e := by
  rw [strand_integral hg hc hw,mul_comm _ (w.cost e),← mul_assoc]
  have ht : Tpath w.weight := ⟨hw.c1, .of_support_subset_isCompact (Page.patch_compact e) hw.supp⟩
  refine patch_integral_bound hr (mul_nonneg (T_nonneg ..) hb)
    (fun _ h => hw.supp (left_ne_zero_of_mul h)) (fun t _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (eval_le_T _ ht t) (hk ..) (norm_nonneg _) (T_nonneg ..)

theorem net_abs {n : Net} (hn : n.Good e (Ray.flow g)) :
    ‖n.integral K‖ ≤ (b * e.tile.R) * n.credit e := by
  unfold Net.integral Net.credit
  induction n with
  | nil => simp
  | cons w n ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact (norm_add_le ..).trans (add_le_add
      (strand_abs hg hc hr hb hk (hn _ (List.mem_cons_self ..)))
      (ih fun _ hw => hn _ (List.mem_cons_of_mem _ hw)))

end

variable [Request] [Design] [Scene]

section
variable [Yard] [Ray.FlowTheory] {e : Hy Event} {K : Hy Surface} {a : Hy ℝ}

theorem gauss_abs (hg : Ev (Ray.Good Yard.dome)) (hr : Ev (0 < e.tile.R))
    (hc : Ev (Continuous (Function.uncurry K)))
    (h : ∀ y : Hy ESU, ∀ u : Hy S2, ‖K y u‖ ≲[faint] a / e.tile.R) :
    Gauss e K a where
  test hn := by
    obtain ⟨b,hb,hb',hk⟩ := collect_unit (f := fun p : ESU × S2 => ‖K p.1 p.2‖)
      (fun _ => h ..)
    have hc' : b * e.tile.R ≲[faint] a := by price [hr,hb']
    refine (Budget.Bound.of_le (.of_forall (norm_nonneg _)) ?_).trans (hc'.mul .rfl)
    filter_upwards [hg,hr,hc,hb,hk,hn] with _ hg hr hc hb hk hn
    exact net_abs hg hc hr.le hb (fun y u => hk (y,u)) hn

theorem Fine.gauss (hg : Ev (Ray.Good Yard.dome)) (hr : Ev (0 < e.tile.R))
    (h : Fine e K a) : Gauss e K (a * softTax) :=
  gauss_abs hg hr ((h.zone hr).mono fun h => h.continuous) h.size

end

/-! ## Admissible prices -/

/-- Price with polynomial cost along with its reciprocal. -/
structure Coin (a : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  poly : a ≐[coarse] 1

namespace Coin
variable {a b c : Hy ℝ}

theorem one : Coin 1 := ⟨.of_forall zero_lt_one, ⟨.rfl,.rfl⟩⟩

theorem mul (h : Coin a) (g : Coin b) : Coin (a * b) where
  pos := (h.pos.and g.pos).mono fun ⟨h,g⟩ => mul_pos h g
  poly := by price [h.poly,g.poly]

theorem div (h : Coin a) (g : Coin b) : Coin (a / b) where
  pos := (h.pos.and g.pos).mono fun ⟨h,g⟩ => div_pos h g
  poly := by price [h.poly,g.poly]

theorem tax : Coin softTax := by
  unfold softTax
  exact ⟨by price [],by price []⟩

theorem of_tiny (h : Coin a) (g : b ≺[coarse] 1) : b ≲[faint] a := by
  price [g,h.poly]

theorem tiny (h : ∀ d : Hy ℝ, Coin d → a ≲[faint] d) : a ≺[coarse] 1 := by
  intro hn
  have hc : a ≐[coarse] 1 := ⟨(h _ one).mono (Budget.subpow_le_poly ..),hn⟩
  have hg : Coin (m * |a|) := ⟨by price [hc],by price [hc]⟩
  have hz := h _ hg
  have : m * |a| ≺[faint] a := by price [hc]
  exact this hz

theorem envelope (h : a ≲[coarse] 1) : ∃ b : Hy ℝ, Coin b ∧ a ≲[faint] b := by
  refine ⟨1 + |a|,⟨by price [],?_⟩,?_⟩
  · price [h]
  · price []

/-- Arbitrary admissible price, even times a polynomial, means negligible. -/
theorem tiny_mul (hb : b ≲[coarse] 1) (h : ∀ d : Hy ℝ, Coin d → a ≲[faint] d * b) :
    a ≺[coarse] 1 := by
  obtain ⟨C,hC,hb⟩ := envelope hb
  refine tiny fun d hd => ?_
  price [h _ (hd.div hC),hC.poly,hb]

end Coin

namespace Scheduled
variable [Pace] [Mosaic] [SiteAPI] {e : Hy Event} (h : Scheduled e)
include h

omit [Pace] [SiteAPI] in
theorem cheap : CheapEvent e := ⟨h.event,h.low⟩

theorem gearCoin : Coin e.tile.G :=
  ⟨h.gear.mono And.left,by price [h.gear,h.radius]⟩

theorem radiusCoin : Coin e.tile.R :=
  ⟨h.radius.mono And.left,by price [h.gear,h.radius]⟩

theorem pCoin {z : Hy (ℝ × ℝ)} (hz : Ticket e z) : Coin z.1 :=
  ⟨(h.size hz).mono And.left, by price [hz.ends,h.gearCoin.poly]⟩

end Scheduled

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Diag.Phase
