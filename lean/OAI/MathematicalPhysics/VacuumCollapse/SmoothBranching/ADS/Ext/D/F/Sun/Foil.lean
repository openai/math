module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Billing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Studio.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Material
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Prism
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.Ground

/-!
# Taping optical samples

To run the energy recipe in the packet calculus, we have to test the
Hamiltonian on samples. Afterwards we can use a tape result (the
Hamiltonian belongs to a suitable hull of products) to control its
texture and widths.

We first do the backdrop/geometry part of the problem:
at all probes needed for packet widths, the slightly non-null
samples of four-momentum have controlled gap against the glider.
This matters because a glider cutoff has to be resolved
even for the backdrop factors.

This file then proves a test theorem for the required hull, using
a guard in momentum to recover true hull membership. We apply it to
both tape readings and run the recipe. `Screenplay` specifies what
the wave construction and energy calculation should supply.

There is one other optical input, for the optical generator, dealt with
at the end using the card spectral condition. `Screenplay.land` goes
through solution and the plate seam modulo those contracts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Shell Yard

variable [Request] [Design] [Forecast] [Zoom]

section
/-- A probe with depth price adequate for a glance into the backdrop. -/
structure Glimpse (c : Chance) (x : K) (z : K → Pt) : Prop where
  strip : Strip c x
  arc : Arc z
  band {t} : t ∈ delta → ExactPrice 0 (z t).2
  close {t} : t ∈ delta → High (3*c.db) (z t - z 0)
  depth {t} : t ∈ delta → High (RoadRates.price x + 2*c.db) ((z t).1 2 - x)
  looks : ∃ cap r, RoadRates.price x + c.db ≤ cap ∧ ∀ t ∈ delta,
    Faces cap r (c.b.gCart (view c (z t)).1) (z t).2 (ghost c.b (z t).1)

variable {c : Chance} {x t : K} {z : K → Pt}

namespace Glimpse
variable (p : Glimpse c x z)
include p

theorem tiny (ht : t ∈ delta) : High (11*g c) ((z t).1 2) := by
  have e := (p.depth ht).mono
    (show 11*g c ≤ _ by price [p.strip.cost, clock_ranks c])
  simpa using e.add p.strip.wide

theorem site (h : Clock c) (ht : t ∈ delta) : (z t).1 ∈ site c.b (g c) :=
  h.yard.site_of_depth (p.tiny ht)

theorem peep (h : Clock c) : Peep c.b (g c) 0 (fun t => (z t).1) (fun t => (z t).2) :=
  ⟨p.arc.fst, p.arc.snd, fun _ ht =>
      (p.close ht).fst.mono (by price [clock_ranks c]), p.site h High.zero, fun _ => p.band⟩

end Glimpse

namespace Clock

variable (h : Clock c)
variable [ArcTheory] [Silo.Warden.LowTheory] {u : Pt}
include h

theorem glimpse_room (hu : Place c u) (a : Arc z) (m : Set.MapsTo z delta (room c u)) :
    Glimpse c (u.1 2) z where
  strip := hu.watch.strip
  arc := a
  band ht := (hu.move (m ht)).band
  close ht := by
    have d := (show Pair _ _ _ from m High.zero).symm.trans (m ht)
    exact high_prod_iff.mpr ⟨d.wide.mono (by
      price [crest_le_range c ((z 0).1 2), clock_ranks c]),
      d.mom.mono (by price [clock_ranks c])⟩

  depth ht := (show Pair _ _ _ from m ht).depth.mono (by
    zprice [clock_ranks c, hu.watch.low, hu.watch.strip.exact])
  looks := ⟨_, _, by zprice [clock_ranks c, hu.watch.low, hu.watch.strip.exact],
    fun _ ht => h.faces_room hu (m ht)⟩

variable [TransferTheory] [FilterTheory]

theorem glimpse_disc (hu : Strip c (u.1 2)) (b : ExactPrice 0 u.2)
    (a : Arc z)
    (m : Set.MapsTo z delta (disc (RoadRates.price (u.1 2)+4*c.db) u)) :
    Glimpse c (u.1 2) z where
  strip := hu
  arc := a
  band ht := J.Eye.exact_disc b ((high_prod_iff.mp (m ht)).2.mono (by
    price [hu.cost, clock_ranks c]))
  close ht := ((mem_disc.mp (m ht)).sub_trans (mem_disc.mp (m High.zero)).sub_symm).mono
    (by price [hu.cost, clock_ranks c])
  depth ht := ((high_prod_iff.mp (m ht)).1.apply 2).mono (by price [clock_ranks c])
  looks := by
    obtain ⟨_, g⟩ := h.yard.advected (h.sky_band hu)
    have cap : 0 ≤ RoadRates.price (u.1 2)+c.db := by price [hu.cost, clock_ranks c]
    have l := Faces.self g.base b.ne_zero g.ne cap
    refine ⟨_, _, le_rfl, fun t ht => g.faces_disc b l (z t)
      (disc_anti (by price [l.bound, clock_ranks c]) (m ht))⟩

end Clock

/-- Wide enough at every glimpse. -/
def Clear {A : Type} [Arcs A] (c : Chance) (f : Pt → A) : Prop :=
  ∀ ⦃x z⦄, Glimpse c x z → Arc (fun t => f (view c (z t)))

namespace Clear

variable [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
  {A : Type} [Arcs A] {f : Pt → A} (p : Clear c f) (h : Clock c) {u : Pt}
include p h

omit [TransferTheory] [FilterTheory] in
theorem station (hu : Place c u) : Hol (f ∘ view c) (room c u) :=
  fun _ a m => p (h.glimpse_room hu a m)

theorem hol (hu : u ∈ ribbon c) : Hol f (disc (fee c u) u) := by
  obtain ⟨X, v⟩ := u
  obtain ⟨q, hq, e⟩ := h.yard.onto_site (h.turf hu.1)
  change _ = X at e
  subst X
  have s : Strip c (q 2) := h.yard.level_at hq ▸ hu.1
  have g : Hol (f ∘ view c) (disc (RoadRates.price (q 2)+4*c.db) (q, v)) :=
    fun _ a m => p (h.glimpse_disc (u:=(q, v)) s hu.2 a m)
  refine (h.yard.cart_hol hq (by price [s.cost, clock_ranks c]) g).mono (disc_anti ?_)
  change _ ≤ RoadRates.price (c.b.level (c.b.pocketChart q))+6*c.db
  rw [h.yard.level_at hq]; price [clock_ranks c]

theorem wide (hu : u ∈ ribbon c) : Hol f (disc (baud c) u) :=
  (p.hol h hu).mono (disc_anti (by price [Strip.cost hu.1, clock_ranks c]))

end Clear

open J.Eye

variable {r : Pict.House}

namespace Setting

variable (h : Setting r)
include h

theorem region (hx : Strip r.c x) : Clip.InRange r.z x :=
  (h.lawful.inRange_iff _).mpr ⟨.of_le (by linarith only [hx.pos, r.c.L_pos]),
    .of_le (by linarith only [hx.upper, r.c.L_pos])⟩

theorem atrium {v} (hv : v ∈ ribbon r.c) : v.1 ∈ Clip.Atrium r.h.ann r.z :=
  (h.lawful.atrium_iff _).mpr (h.region hv.1)

theorem rates :
    Clip.span r.z = r.c.db ∧
    0 < Clip.pit r.z ∧ 10 * Clip.pit r.z ≤ r.c.db ∧
    Clip.ζ r.z ≤ r.c.db ∧
    6.1 * r.z.dialPrices.Δ ≤ r.c.db := by
  unfold Clip.span Clip.pit Clip.ζ Slip.dialPrices
  rw [show (r.z.age == 0) = false by simpa using h.lawful.age_ne, h.lawful.old,
    h.lawful.old_page, h.lawful.fee]
  refine ⟨rfl, ?_⟩
  simp [Dial.fees]
  unfold Pict.House.c
  ezprice [r.y.pos]

theorem gap_price : Price (100 * lip r.c) (beacon r.toPurse).gap := by
  change Price _ (mon (r.z.x * (r.y.page.v 220 : ℝ)))
  rw [h.lawful.fee]; unfold Pict.House.c
  ezprice [r.y.pos]

local notation "E" => beacon r.toPurse
local notation "mag₀" => 100 * lip r.c
local notation "M" => r.c.b.gCart
local notation "Q" => Emitter.query E
local notation "dr" => J.Eye.dir

variable (i : ℕ)

theorem query_diff (w) : Price (mag₀) ((Q) i w - ν (M w.1) (dr w.2)) := by
  rw [Emitter.query, ν, ← ktx_sub, sub_self]
  change Price _ (ktx (-((E).seed w + (E).gap * (i * (E).gap)) - -(E).seed w) 0)

  rw [neg_sub_neg, ← sub_sub, sub_self, zero_sub]
  exact Price.ktx (by zprice [h.gap_price, clock_ranks r.c]) Price.zero

variable [Silo.Warden.LowTheory]

theorem exact_query {w : Pt} (g : Healthy (M w.1)) (ne : w.2 ≠ 0) :
    ExactPrice 0 (Q i w) := by
  apply exact_disc _ ((h.query_diff i w).high (by price [clock_ranks r.c]))
  exact exact_ktx ((exact_energy g (dir_exact ne)).price.neg) (dir_exact ne)

open scoped Matrix

theorem defect_price {w : Pt} (g : Healthy (M w.1)) (ne : w.2 ≠ 0) :
    Price (mag₀) (Q i w ⬝ᵥ ((M w.1)⁻¹ *ᵥ Q i w)) := by
  let p := ν (M w.1) (dr w.2)
  have v := h.query_diff i w
  have a : Price (mag₀)
      (Q i w ⬝ᵥ ((M w.1)⁻¹ *ᵥ Q i w) - p ⬝ᵥ ((M w.1)⁻¹ *ᵥ p)) := by
    rw [← sub_add_sub_cancel _ (p ⬝ᵥ ((M w.1)⁻¹ *ᵥ Q i w)), ← sub_dotProduct, ← dotProduct_sub,
      ← Matrix.mulVec_sub]
    dsimp only [p]
    apply Price.add
    all_goals zprice [v, (h.exact_query i g ne).price, price_ν g (dir_exact ne), g.inv_price]
  rwa [show p ⬝ᵥ ((M w.1)⁻¹ *ᵥ p) = 0 from Shell.null g _, sub_zero] at a

variable [ArcTheory] {w : Pt}

local notation "B" => r.c.b
local notation "W" => g r.c
local notation "F" => (view r.c w)
local notation "M₀" => (M (Prod.fst (view r.c w)))
local notation "G₀" => (ghost r.c.b (Prod.fst w))
local notation "R" => (Q i F ⬝ᵥ Clip.kc r.c.b (Prod.fst w))

theorem ray_pairing (ws : w.1 ∈ site B W) (ne : w.2 ≠ 0) :
    Price (50 * lip r.c)
      (R - (-energy M₀ (dr w.2) * energy M₀ G₀ * gap M₀ w.2 G₀)) := by
  have kc_eq : Clip.kc B w.1 = Shell.raised M₀ G₀ := by
    refine Eq.trans ?_ (h.yard.normalize ws).2.2.symm
    exact (jac_mulVec (h.yard.chart_rate.atZ ws) _).symm
  have ng := (h.yard.normalize ws).1
  have nh := h.yard.healthy (h.yard.site_turf ws)
  have ge : gap M₀ (dr w.2) G₀ = gap M₀ w.2 G₀ := by
    simp only [gap, mismatch, J.Eye.dir, bearing_smul nh (inv_pos.mpr (mag_pos ne))]
  rw [kc_eq, ← ge, ← pairing nh (dir_exact ne).ne_zero ng, ← sub_dotProduct]
  obtain ⟨s, ps⟩ := exists_exact ng
  have cp : Price s (Shell.raised M₀ G₀) := price_raised nh ps
  apply Price.sum
  exact fun _ _ => ((h.query_diff i F _).mul (cp _)).mono (by
    price [h.yard.pale_cost ws ps, clock_ranks r.c])

local notation "amount" => (0 + Clip.band r.z x)

omit h [ArcTheory] [Silo.Warden.LowTheory] in
theorem x_price (hx : Strip r.c x) : Clip.X r.z x ≤ RoadRates.price x :=
  (Clip.X_eq _ _ hx.exact).trans_le (min_le_left ..)

omit [ArcTheory] [Silo.Warden.LowTheory] in
theorem fee (hx : Strip r.c x) :
    amount ≤ 2*RoadRates.price x + r.c.db := by
  rw [Clip.band]; linarith only [x_price hx, h.rates]

theorem classify (hx : Strip r.c x)
    {s cap p} (floor : RoadRates.price x + r.c.db ≤ cap)
    (ws : w.1 ∈ site B W) (v : Faces cap p M₀ w.2 G₀) (e : ExactPrice s G₀) :
    (amount ≤ s+2*p → Price amount R) ∧
    (s+2*p < amount → ExactPrice (s+2*p) R) := by
  have l : amount < 50 * lip r.c := by price [h.fee hx, hx.cost, clock_ranks r.c]
  have er := (h.ray_pairing i ws v.probe).high l
  have k := (exact_energy v.healthy (dir_exact v.probe)).neg.mul (exact_energy v.healthy e)
  rw [zero_add] at k
  constructor
  · intro a; simpa only [sub_add_cancel] using er.price.add ((k.price.mul v.angle).mono a)
  · intro a
    have b : p < cap := by price [a, floor, h.yard.pale_cost ws e, h.fee hx, clock_ranks r.c]
    exact exact_disc (k.mul (v.exact b)) (er.mono a.le)

variable (a : Glimpse r.c x z)
include a

local notation "point" => (fun t => view r.c (z t))
local notation "row" => (fun t => Prod.fst (z t))
local notation "path" => (fun t => Q i (view r.c (z t)))

theorem ok (ht : t ∈ delta) : Healthy (M (point t).1) :=
  h.yard.healthy (h.yard.site_turf (a.site h.toClock ht))

variable [TransferTheory] [FilterTheory]

theorem agap : Clip.AGap B r.z x 0 row path := by
  right
  constructor
  · intro t ht
    exact (h.defect_price i (w:=point t) (h.ok a ht) (a.band ht).ne_zero).mono
      (by price [h.fee a.strip, a.strip.cost, clock_ranks r.c])
  obtain ⟨s, m⟩ := h.yard.peep_mirror (a.peep h.toClock)
  obtain ⟨cap, p, g, v⟩ := a.looks
  have classify (t) (ht : t ∈ delta) :=
    h.classify i a.strip g (a.site h.toClock ht) (v _ ht) (m.exact _ ht)
  rcases le_or_gt amount (s+2*p) with e|e
  · exact .inl fun t ht => (classify t ht).1 e
  · exact .inr ⟨_, e, fun t ht => (classify t ht).2 e⟩

variable [ElemTheory]

theorem track : NullTrack (fun t => M (point t).1) (fun t => dr (z t).2) 0 :=
  let k := h.yard.peep_track (a.peep h.toClock)
  ⟨k.metric, k.inv, arc_dir a.arc.snd k.exact, k.healthy, fun _ ht => dir_exact (a.band ht).ne_zero⟩

theorem arc_query : Arc path :=
  (E).arc_query (z:=point) (h.track a).energy_arc (h.track a).momentum i

omit [TransferTheory] [FilterTheory] in
theorem high_query (ht : t ∈ delta) : High r.c.db (path t - path 0) := by
  have db : 0 ≤ r.c.db := by price [clock_ranks r.c]
  have d : High (2*r.c.db) (dr (z t).2 - dr (z 0).2) :=
    high_dir (a.band High.zero) (by linarith only [db])
      ((a.close ht).snd.mono (by linarith only [db]))
  have ws := a.site h.toClock High.zero
  have well := h.yard.world (h.yard.site_turf ws) le_rfl
  have m := dir_exact (a.band High.zero).ne_zero
  let y (s) := ((point s).1, dr (z s).2)
  have v : High (2*r.c.db) (y t - y 0) :=
    high_prod_iff.mpr ⟨(h.yard.sight.high_diff ws (a.close ht).fst
        (by price [clock_ranks r.c])).mono (by price [clock_ranks r.c]), d⟩
  have e : High r.c.db ((E).seed (point t) - (E).seed (point 0)) :=
    ((well.pilot_hol m).high_sub_disc (well.pilot_price m)
      (y:=y t) (z:=y 0) (v.mono (by price [clock_ranks r.c])) mem_disc_self v).mono
      (by price [clock_ranks r.c])
  dsimp only [Emitter.query, J.Eye.Probe.node]
  rw [← ktx_sub, neg_sub_neg, add_sub_add_right_eq_sub]
  exact e.sub_symm.ktx (d.mono (by linarith only [db]))

theorem probe : Clip.Ray r.z x 0 row path where
  obs := a.arc.fst
  mom := h.arc_query i a
  depth := h.region a.strip
  ht _ ht := (a.close ht).fst.mono (by price [h.rates])
  hx _ ht := (a.depth ht).mono (by price [h.rates, x_price a.strip])
  hy _ ht := ((a.close ht).fst.apply _).mono (by price [h.rates])
  pe _ ht := h.exact_query i (h.ok a ht) (a.band ht).ne_zero
  hp _ ht := (h.high_query i a ht).mono (by price [h.rates])

omit a

variable {back : Back} (eye : Clip.Eye r.c.b r.z back)
include eye

theorem backdrop {f} (hf : f ∈ back) :
    Clear r.c (fun w => f 0 (w.1, Q i w)) :=
  fun _ _ s => eye.arc hf (h.probe i s) (h.agap i s) (fun _ => 0)

omit [ElemTheory] [TransferTheory] [FilterTheory] in
theorem backdrop_at {f} (hf : f ∈ back) (hw : w ∈ ribbon r.c) (s) :
    f s (w.1, Q i w) = f 0 (w.1, Q i w) :=
  eye.still hf (h.atrium hw)
    (h.exact_query i (h.well hw.1).base hw.2.ne_zero).ne_zero s _

omit eye

local notation "strip" => ribbon r.c

omit [ElemTheory] in
theorem still {f} (l : LiftsOn f strip) (p : Clear r.c f) : Still r.c f :=
  ⟨l, p.wide h.toClock, fun v => p.hol h.toClock v.1, p.station h.toClock⟩

theorem mag_still : Still r.c (fun y => mag y.2) :=
  h.still (lifts_mag LiftsOn.id.snd) (fun _ _ s => arc_mag s.arc.snd (fun _ => s.band))

theorem seed_still : Still r.c (E).seed :=
  h.still ((E).lifts_seed h.yard.regular.toRegular .id (fun _ u => u.2.ne_zero)
      (fun _ u => h.yard.tube (h.turf u.1)) (fun _ u => (h.well u.1).base))
    (fun _ _ s => (h.track s).energy_arc)

theorem current_still : Still r.c (E).current := by
  apply h.still
  · have ok : ∀ w ∈ strip, Healthy (M w.1) := fun _ u => (h.well u.1).base
    exact (lifts_tilt (h.yard.cart_inv_reg.lifts.comp LiftsOn.id.fst
        (fun _ u => h.yard.tube (h.turf u.1))) ok
        (lifts_dir LiftsOn.id.snd (fun _ u => u.2.ne_zero))).inv
      (fun _ u => (tilt_exact (ok _ u) (dir_exact u.2.ne_zero)).ne_zero)
  · intro x z s
    have m := h.track s
    have t (v) (hv : v ∈ delta) := tilt_exact (m.healthy _ hv) (m.exact _ hv)
    exact (arc_tilt m.inv m.momentum m.energy_arc).inv
      (fun _ hv => (t _ hv).price) (t _ High.zero).low

omit [TransferTheory] [FilterTheory] [ElemTheory] in
theorem query_lifts : LiftsOn (Q i) strip :=
  (E).lifts_query h.yard.regular.toRegular .id (fun _ u => u.2.ne_zero)
    (fun _ u => h.yard.tube (h.turf u.1)) (fun _ u => (h.well u.1).base) i

end Setting
end

/-!
## Getting actual hulls on the angular samples

The query four-vector has exact unit price. Since studio tests extend a
little to either side, we first cut down by a cutoff which guards the
query. This lets us replace approximation *on* the domain with genuine
hull membership, in a slightly enlarged set of variables. We'll play
back those variables by an arbitrary map unaffected by angle shifts:
this simpler route doesn't need extension of the query map.
-/

open J.Eye
abbrev Pixel := Param × RayPt
abbrev Reel := Unit → Pixel → KC
abbrev play (q : Pt → RayPt) (g : Reel) : Color :=
  fun τ z => g () (τ, q z)

namespace Hood
open scoped Matrix

variable (y : Year)

abbrev e := y.x * (ADS.c 70 : ℝ)

def clamp (x : K) := min (max x 0) 1

def weight (p : K4) : K :=
  let d := p ⬝ᵥ p
  clamp (d * mon (-e y) - 1) * clamp (2 - d * mon (e y))

omit [Zoom] in
private theorem pos : 0 < e y := by eprice [y.pos]

section
omit [Request] [Design] [Forecast]

private theorem low {x} (h : clamp x ≠ 0) : 0 < x :=
  by by_contra! n; exact h (by simp [clamp, n])

private theorem high {x} (h : 1 ≤ x) : clamp x = 1 :=
  min_eq_right (h.trans (le_max_left ..))

private theorem price (x) : Price 0 (clamp x) :=
  (show Price 0 (1 : K) by zprice []).of_le (by simp [clamp]) (min_le_right ..)

private theorem lifts : Lifts clamp := (LiftsOn.id.max (.const _)).min (.const _)

private theorem dot {p : K4} {s} (h : ExactPrice s p) :
    ExactPrice (s+s) (p ⬝ᵥ p) := by

  refine ⟨Price.sum (fun i _ => (h.price i).mul (h.price i)), fun n => h.low ?_⟩
  rw [high_pi_iff]
  intro i
  have e : p i * p i ≤ p ⬝ᵥ p :=
    Finset.single_le_sum (f := fun i => p i * p i)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
  zprice +sign [n, e, mul_self_nonneg (p i)]

private theorem nn (p : K4) : 0 ≤ p ⬝ᵥ p :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end

theorem weight_price (p) : Price 0 (weight y p) :=
  ((price _).mul (price _)).mono (by norm_num)

theorem weight_lifts : Lifts (weight y) := by
  have h : Lifts (fun p : K4 => p ⬝ᵥ p) :=
    LiftsOn.sum (fun i _ => (LiftsOn.id.apply i).mul (LiftsOn.id.apply i))
  exact (((h.mul (.const _)).sub (.const _)).post lifts).mul
    (((LiftsOn.const _).sub (h.mul (.const _))).post lifts)

theorem weight_one {p} (h : ExactPrice 0 p) : weight y p = 1 := by
  unfold weight
  dsimp only
  rw [high, one_mul, high]
  · rw [le_sub_comm]
    norm_num
    zprice +sign [dot h, pos y]
  · rw [le_sub_iff_add_le]
    zprice +sign [dot h, pos y, mul_nonneg (nn p) (mon_pos (-e y)).le]

theorem rim {z : RayPt} (n : weight y z.2 ≠ 0) : z ∈ Studio.rim y := by
  unfold weight at n
  obtain ⟨l, u⟩ := mul_ne_zero_iff.mp n
  have l := sub_pos.mp (low l)
  have u := sub_pos.mp (low u)
  obtain ⟨s, h⟩ := exists_exact (show z.2 ≠ 0 from fun e => by norm_num [e] at l)
  have g := mul_nonneg (nn z.2) (mon_pos (e y)).le
  have v : -(e y) ≤ s ∧ s ≤ e y := by zprice +sign [dot h, l, u, g, pos y]
  exact ⟨h.price.mono v.1, h.low.mono v.2⟩

end Hood

/-- A hull on pixels, a test condition on colors. -/
def Shows (q : Pt → RayPt) (P : Color → Prop) (r : Reel) : Prop :=
  Hull (fun g => P (play q g)) r

def Covers (q : Pt → RayPt) (P : Color → Prop) (s : Set Pt) (f : Color) : Prop :=
  ∃ r, Shows q P r ∧ ∀ τ z, z ∈ s → f τ z = play q r τ z

open Hull

namespace Hood

variable {ρ : Type} [Finite ρ] [HullTheory]
variable {q : Pt → RayPt} {s : Set Pt} {P : Color → Prop} {y : Year}
  {v : Studio} {j : v.View} {π : Studio.Seat Unit ρ → Sky}
  {T : D.Strip Unit ρ → Prop} {F : Studio.Seat Unit ρ → OH}
  {a : Param → (ρ → K)}

theorem cover (t : j.Color y π T F) (al : Lifts a)
    (eq : ∀ z ∈ s, ExactPrice 0 (q z).2)
    (test : ∀ b ∈ j.back, ∀ g, T g → ∀ f : Color,
      (∀ τ z, z ∈ s → f τ z = b (π ((), a τ)) (q z) * g () (a τ, (q z).1)) → P f)
    {f : Color} (e : ∀ τ z, z ∈ s → f τ z = F ((), a τ) (q z)) :
    Covers q P s f := by
  let w : Reel := fun _ k => ↑(weight y k.2.2)
  refine ⟨fun i k => w i k * F ((), a k.1) k.2, ?_, fun τ z hz => ?_⟩
  case refine_2 =>
    simp only [play, w, weight_one y (eq _ hz), KC.ofK_one, one_mul, e τ z hz]

  let act (r : Lucid.Backdrop Unit ρ) : Reel :=
    fun i k => w i k * r i (a k.1, k.2)
  have aw : Good w := fun _ =>
    (LiftsOn.id.snd.snd.post (weight_lifts _)).ofK
  have n : IsNormal act :=
    (normal_mul aw).seq (normal_pull id fun _ =>
      (LiftsOn.id.fst.post al).pair LiftsOn.id.snd)
  refine stable.approx fun _ p _ => ?_
  obtain ⟨g, h, m⟩ := t.approx p
  refine ⟨act g, h.map n ?_, ?_⟩
  · rintro _ ⟨b, hb, r, hr, rfl⟩ gd
    exact Hull.mem (test b hb r hr _ fun _ z hz => by
      simp only [play, act, w, weight_one y (eq z hz), KC.ofK_one, one_mul]) (n.good gd)
  · rintro ⟨⟩ _ k _
    simp only [act, w, ← mul_sub]
    by_cases k0 : weight y k.2.2 = 0
    · rw [k0, KC.ofK_zero, zero_mul]
      exact Price.zero
    have h : Price p (F ((), a k.1) k.2 - g () (a k.1, k.2)) := m _ _ (rim y k0)
    exact ((weight_price y _).ofK.mul h.sub_symm).mono (by rw [zero_add])

end Hood

/-! The tests we use on reels. -/

omit [Request] [Design] [Forecast] in
theorem lifts_ink : Lifts ink := (LiftsOn.const _).pair (.pi fun i => by
  simp only [Pi.single_apply]
  by_cases e : i = 1
  · simp only [ite_eq_left e]; exact .id
  · simp only [ite_eq_right e]; exact .const _)

namespace Shows

variable {q : Pt → RayPt} {P : Color → Prop} {r : Reel} (h : Shows q P r)
variable [HullTheory]

include h

section
omit [Request] [Design] [Forecast]

theorem raises {s} (l : LiftsOn q s) : Raises (play q r) s :=
  (LiftsOn.id.fst.pair (l.comp LiftsOn.id.snd (fun _ hz => hz.2))).post (Hull.lifts h ())

theorem eq {z τ σ} (m : ∀ g, P g → g τ z = g σ z) :
    play q r τ z = play q r σ z :=
  (Hull.elim h (stable_eqAt () _ () _) (fun _ p l => ⟨l, m _ p⟩)).2

variable [ArcTheory] [IntegrationTheory]

theorem hol {s τ} (m : ∀ g, P g → Hol (g τ) s) : Hol (play q r τ) s := by
  intro a hd hm
  have v := Fan.Card.stable_arc_test () (fun t => (τ, q (a t))) (fun _ => 1)
  simp only [one_mul] at v
  exact (Hull.elim h v (fun _ p l => ⟨l, m _ p hd hm⟩)).2

theorem paint {c : Fan.Card} {s k τ}
    (m : ∀ g, P g → c.Paint k s (stripe g τ)) :
    c.Paint k s (stripe (play q r) τ) :=
  Fan.Card.Raw.of_hull () q (u := fun y ζ => (τ + ink ζ, y))
    (((LiftsOn.const _).add (LiftsOn.id.snd.post lifts_ink)).pair LiftsOn.id.fst)
    h (fun _ p _ => m _ p)

end

section
omit h [Request] [Design] [Forecast]

variable [IntegrationTheory]
private def factor (d : K) (k : Duo) (r : Reel) : Reel :=
  fun i p => fourierCoeffZ (fun x => r i (p.1 + trail d x, p.2)) k

private theorem norm (d k) : IsNormal (factor d k) := by
  unfold factor
  simp only [fourierCoeffZ_apply, smul_eq_mul]
  apply normal_kernel unitZ id
  · intro _
    simp only [waveZ, pairZ_prod, pairZ_k]
    exact (((LiftsOn.const _).mul LiftsOn.id.snd.fst).add
      ((LiftsOn.const _).mul LiftsOn.id.snd.snd)).wave
  · exact fun _ => (LiftsOn.id.fst.fst.add (LiftsOn.id.snd.post (lifts_trail d))).pair
      LiftsOn.id.fst.snd

private theorem padded (d k) : IsNormal (fun r i (p : KC × Pixel) => p.1 * factor d k r i p.2) :=
  (normal_mul (fun _ => LiftsOn.id.fst)).seq
    ((normal_pull id (fun _ => LiftsOn.id.snd)).seq (norm d k))

end

variable [IntegrationTheory] [ArcTheory]

theorem texture {f : Gateway} {n} (wall : n ≤ f.c.wall)
    (test : ∀ g, P g → Texture f n g) :
    Texture f n (play q r) where
  wall := wall
  hums {z} hz θ a := {
    lifts := (((LiftsOn.const _).add (lifts_trail _)).pair (.const _)).post (Hull.lifts h ())
    period x y hy := h.eq (fun _ p => ((test _ p).hums hz θ a).period x y hy)
    spectrum := by
      intro k hk ne
      by_contra m
      have g := norm (dial f) k
      exact ne ((Hull.mapElim h
        (stable_zeroAt () ((θ, a), q (view f.c z))) g
        (fun _ p l => ⟨g.good l, by
          by_contra w
          exact m (((test _ p).hums hz θ a).spectrum hk w)⟩)).2)
  }
  hol {z ℓ} hz t θ a b hd hm := by
    have g := norm (dial f) (f.road.pairFreq ℓ)
    have v := Fan.Card.stable_arc_test ()
      (fun i => ((θ, (b i).1), q (view f.c (b i).2)))
      (fun i => KC.phase (-clef f (b i) ℓ))
    exact (Hull.mapElim h v g (fun _ p l => ⟨g.good l, (test _ p).hol hz t θ a hd hm⟩)).2
  deck {z ℓ s} hz t k θ a := by
    have g := padded (dial f) (f.road.pairFreq ℓ)
    let w u := (KC.phase (-clef f (u, z) ℓ), (θ, u), q (view f.c z))
    exact (Hull.mapElim h (stable_eqAt () (w (a+s)) () (w a)) g
      (fun _ p l => ⟨g.good l, (test _ p).deck hz t k θ a⟩)).2

end Shows

/-- Tests anchored to either tape (West, East).
Pause for the periods and rear will be simpler to check on the actual
function at the end, so only ask for the calm axial pause here. -/
structure WestCoat (f : Gateway) (k : ℕ) (g : Color) : Prop where
  texture : Texture f (count f.c k) g
  wide {z} : z ∈ ribbon f.c → ¬East f.c (depth f.c z.1) →
    ∀ τ, Hol (g τ) (disc (baud f.c) z)
  quiet {z} : z ∈ ribbon f.c → Calm f.c (depth f.c z.1) →
    ∀ τ ζ, g (τ+ink ζ) z = g τ z

variable {c : Chance}
structure EastCoat (b : Badge c) (k : ℕ) (g : Color) : Prop where
  wide {z} : z ∈ Hot c → ∀ τ, Hol (g τ) (disc (baud c) z)
  paint {z τ} : z ∈ Hot c → Base τ →
    (b.card τ z).Paint k (disc (fee c z) z) (stripe g τ)

variable {f : Gateway} {d : Daylight f} {k : ℕ}

namespace Piece

theorem coat [IntegrationTheory] [HullTheory] [ArcTheory]
    {q} {g : Color} (le : k ≤ limit f.c)
    (l : LiftsOn q (ribbon f.c))
    (west : Covers q (WestCoat f k) (ribbon f.c) g)
    (east : Covers q (EastCoat d.badge k) (Hot f.c) g)
    (period : ∀ z ∈ ribbon f.c, ∀ τ a, Beat .merged f.c.y.time f.c.mz a →
      g (τ+(0, still a)) z = g τ z)
    (rear : ∀ z ∈ Hot f.c, ∀ τ θ, g (τ+veil θ) z = g τ z) :
    Piece d k g := by
  obtain ⟨_, w, ew⟩ := west
  obtain ⟨_, e, ee⟩ := east
  refine ⟨⟨LiftsOn.congr (w.raises l) (fun _ hz => (ew _ _ hz.2).symm), ?_, ?_, ?_⟩, ?_, le⟩
  · intro z hz τ
    by_cases h : East f.c (depth f.c z.1)
    · exact (e.hol (fun _ p => p.wide ⟨hz, h⟩ τ)).congr
        (fun _ hy => (ee _ _ ⟨d.clock.disc_ribbon hz hy, (d.clock.step_baud' hz hy).east h⟩).symm)
    · exact (w.hol (fun _ p => p.wide hz h τ)).congr
        (fun _ hy => (ew _ _ (d.clock.disc_ribbon hz hy)).symm)
  · intro z s hz h τ
    cases h with
    | cyclic ha => exact period _ hz _ _ ha
    | calm ζ m =>
      rw [ew _ _ hz, ew _ _ hz]; exact w.eq (fun _ p => p.quiet hz m _ ζ)
    | east _ m => exact rear _ ⟨hz, m⟩ _ _
  · intro z τ hz b
    exact (e.paint (fun _ p => p.paint hz b)).congr (fun _ hy =>
      funext fun _ => (ee _ _ (d.clock.hot hz hy)).symm)
  exact (w.texture (count_le le) (fun _ p => p.texture)).congr
    (fun _ hz _ => (ew _ _ (d.clock.ribbon_place hz)).symm)

end Piece

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [Silo.Warden.LowTheory]
  [FourierTheory] {g h : Color}

theorem WestCoat.light [ElemTheory] (w : WestCoat f k g) (d : Daylight f)
    {u} (s : Clear f.c u)
    (e : ∀ τ z, z ∈ ribbon f.c → h τ z = u z * g τ z) :
    WestCoat f k h where
  texture := by
    rw [← Nat.zero_add (count f.c k)]
    exact ((Texture.plain d (fun _ hz => s.station d.clock hz)).mul d w.texture
      (by rw [Nat.zero_add]; exact w.texture.wall)).congr
        (fun _ hz _ => (e _ _ (d.clock.ribbon_place hz)).symm)
  wide hz m τ := ((s.wide d.clock hz).mul (w.wide hz m τ)).congr
    (fun _ hy => (e _ _ (d.clock.disc_ribbon hz hy)).symm)
  quiet hz m τ ζ := by rw [e _ _ hz, e _ _ hz, w.quiet hz m]

theorem EastCoat.light [IntegrationTheory] {b : Badge c} (w : EastCoat b k g)
    (d : Clock c) (le : k ≤ limit c)
    {u} (s : Clear c u)
    (e : ∀ τ z, z ∈ Hot c → h τ z = u z * g τ z) :
    EastCoat b k h where
  wide hz τ := ((s.wide d hz.1).mul (w.wide hz τ)).congr
    (fun _ hy => (e _ _ ⟨d.disc_ribbon hz.1 hy, (d.step_baud' hz.1 hy).east hz.2⟩).symm)

  paint hz p := by
    have l := b.coherent hz p
    rw [← Nat.zero_add k]
    exact ((Fan.Card.Raw.scalar l (s.hol d hz.1)).mul (w.paint hz p) l
      (by rw [Nat.zero_add]; exact le)).congr
      (fun _ hy => funext fun _ => (e _ _ (d.hot hz hy)).symm)

end

/-! ## Issue of badges -/

abbrev Till (C : Fan.Cast) (t : Ledger) (z : Pt) (τ : Param) (r : Fan.Card)
    (c : Chance) :=
  r.Records c.y c.b C t (τ.2 0) z.1 (RoadRates.price (depth c z.1))

structure Seal (b : Badge c) (C : Fan.Cast) (t : Ledger) : Prop where
  lamp : b.lamp = C.lamp
  records {τ z} : z ∈ Hot c → Base τ → Till C t z τ (b.card τ z) c

theorem Seal.make {C : Fan.Cast} {t : Ledger}
    (pc : ExactPrice (0.4*c.db) C.lamp.h)
    (issue : Fan.Card.Issue c.y c.b C t) :
    ∃ b : Badge c, Seal b C t := by
  let : Nonempty Fan.Card := ⟨⟨fun _ => ∅, fun _ _ => 0⟩⟩
  have m (τ z) (hz : z ∈ Hot c) : ∃ r, Till C t z τ r c :=
    issue _ _ (east_far hz.2 hz.1.1.pos).1 (Strip.upper hz.1.1) _ hz.1.1.exact
  choose! R h using m
  exact ⟨⟨_, R, fun hz _ => (h _ _ hz).toPrinted, pc⟩,
    rfl, fun hz _ => h _ _ hz⟩

omit [Request] [Design] [Forecast] in
theorem Base.ink {τ} (b : Base τ) (ζ) :
    (τ+ink ζ).2 = ![τ.2 0, ζ, τ.2 2] := by
  ext i; fin_cases i <;> simp [Sun.ink, show τ.2 1 = 0 from b]

namespace Seal
variable [FourierTheory] {C : Fan.Cast} {t : Ledger} {b : Badge c}
  (s : Seal b C t)
include s

theorem east {g : Color}
    (paint : ∀ z ∈ Hot c, ∀ τ, Base τ →
      (b.card τ z).Paint k (disc (fee c z) z) (stripe g τ)) :
    EastCoat b k g where
  paint hz p := paint _ hz _ p
  wide {z} hz τ := by
    obtain ⟨σ, ζ, x, rfl⟩ := base_exists τ
    have h := paint _ hz _ x
    have le : fee c z ≤ baud c := by price [Strip.cost hz.1.1, clock_ranks c]
    exact (h.mono (disc_anti le)).hol_of
      (fun _ l => ((s.records hz x).width l).comp Hol.id.fst
        (fun _ hd => (high_prod_iff.mp hd).1)) ζ

theorem ledger (le : k ≤ limit c) {g}
    (h : t (tick k) g) :
    EastCoat b k (fun τ z => g () (τ.2, z.1)) := by
  apply s.east _; intro z hz τ p
  have w := (s.records hz p).ledger (by rwa [tick_size]) h (τ.2 2)
  rw [tick_size] at w
  exact (w.comp (t:=disc (fee c z) z) Hol.id.fst (fun _ hy => (high_prod_iff.mp hy).1)).congr
    (fun y _ => funext fun ζ => by simp [stripe, p.ink])

end Seal

/-! ## Payload through the energy recipe -/

variable {r : Pict.House}

namespace Piece
variable (d)
variable [ElemTheory] [IntegrationTheory] [FourierTheory]

theorem grade :
    Grade (fun k (f' : Param × Pt → K) => k ≤ limit f.c →
      Piece d k (dye (fun τ z => f' (τ, z)))) where
  const x _ := const x
  raise p l u := (p (l.trans u)).mono l u
  add p q u := ((p u).add (q u)).congr fun _ _ _ => (KC.ofK_add ..).symm
  sub p q u := ((p u).sub (q u)).congr fun _ _ _ => (KC.ofK_sub ..).symm
  mul p q u := ((p (by omega)).mul (q (by omega)) u).congr fun _ _ _ => (KC.ofK_mul ..).symm

end Piece

def image (r : Pict.House) (H : K → Ham) : Film :=
  fun τ => Energy r.toPurse (H τ.1) τ.2

def source (r : Pict.House) (H : K → Ham) : Film := image r H - pilotFilm r.c

abbrev point (r : Pict.House) (i : ℕ) (z : Pt) : RayPt :=
  (z.1, (beacon r.toPurse).query i z)

def sample (r : Pict.House) (H : K → Ham) (i : ℕ) : Film :=
  fun τ z => H τ.1 τ.2 (point r i z)

theorem Setting.cap (h : Setting r) :
    r.active.cap ≤ r.c.m.v 241.37 := by
  rw [h.lawful.valid.active.cap]
  exact (h.lawful.pages.small _).trans (by eprice [])

theorem Setting.wallet (h : Setting r) : r.active.cap ≤ limit r.c :=
  h.cap.trans (by eprice [])

variable {H : K → Ham}

theorem Setting.package [ElemTheory] [IntegrationTheory] [FourierTheory] [ArcTheory]
    [Silo.Warden.LowTheory] [FilterTheory] [TransferTheory]
    (h : Setting r) (sync : f.c = r.c)
    (p : ∀ i, Piece d r.active.cap (dye (sample r H i))) :
    d.box.has 1 (source r H) := by
  have cap : Daylight.unitCount f.c 1 ≤ limit f.c := by eprice []
  have cost : (beacon r.toPurse).rises r.active.cap ≤ Daylight.unitCount f.c 1 := by
    rw [sync]
    apply (rises_bound ..).trans
    apply (Nat.mul_le_mul_right _ h.cap).trans
    change r.c.m.v 241.37 * r.c.m.v 241.13 ≤ _
    eprice []
  have e := (beacon r.toPurse).payload (Piece.grade d)
    (a := fun x => x.1.2) (z := Prod.snd) (d:=r.active.cap) (H := fun x => H x.1.1)
    (fun _ => Piece.wash (sync.symm ▸ h.mag_still))
    (fun _ => Piece.wash (sync.symm ▸ h.current_still))
    (fun _ => Piece.wash (sync.symm ▸ h.seed_still))
    (fun i _ => p i) (cost.trans cap)
  have pilot : Piece d 0 (dye (pilotFilm r.c)) := by
    rw [← sync]
    exact Piece.wash d.clock.still_pilot
  exact ((e.mono cost cap).sub (pilot.mono (Nat.zero_le _) cap)).congr
    (fun _ _ _ => (KC.ofK_sub ..).symm)

/-- Geometry and energy data, with the represented Hamiltonian. -/
structure Launch (r : Pict.House) (w : K → Wind r.active) (back : Back) (H : K → Ham) :
    Prop extends Setting r where
  eye : Clip.Eye r.c.b r.z back
  flight (θ) : Flight r.toPurse (w θ) .refinement back (H θ)
  ga (θ a X) : X ∈ Fan.frameShelf r.c →
    Price (r.c.f * r.c.m.v 232.05) ((w θ).metric a X - r.ga X)

namespace Launch

variable {w : K → Wind r.active} {back : Back} (h : Launch r w back H)
include h

variable {X : K4}

omit h in
theorem ground (hx : X ∈ belt r.c) : X ∈ r.ground :=
  (Strip.price hx).high (by price [r.track_db, clock_ranks r.c])

omit h in
theorem shelf (hx : X ∈ belt r.c) : X ∈ Fan.frameShelf r.c :=
  let u := Strip.pos hx
  let v := Strip.upper hx
  ⟨(mul_nonpos_of_nonpos_of_nonneg (by norm_num) r.c.L_pos.le).trans u.le,
    v.trans (mul_le_mul_of_nonneg_right (by norm_num) r.c.L_pos.le)⟩

theorem anchor (hx : X ∈ belt r.c) (θ a) :
    Price (coreFee r.c) (bed r.toPurse (w θ) a X - r.h.ann.gCart X) := by
  have q := h.lawful.ga_close (ground hx)
  have p := h.ga θ a _ (shelf hx)
  have s := (p.mono (show coreFee r.c ≤ _ by eprice [r.c.y.pos])).sub_trans q
  intro i j
  have t := (s i j).re
  change Price _ (((w θ).metric a X i j) - ↑(r.h.ann.gCart X i j)).re at t
  rw [KC.sub_re, KC.ofK_re] at t
  exact t

theorem charge (q) : tab r.toPurse q = r.c.f * r.c.m.v q := by
  rw [tab, h.lawful.fee]; rfl

theorem vest (hx : X ∈ belt r.c) (θ a) :
    Vest r.toPurse (w θ) a X :=
  ⟨h.yard.tube (h.turf hx), (h.anchor hx θ a).mono (by rw [h.charge]; eprice [r.c.y.pos])⟩

variable [Silo.Warden.LowTheory]

theorem pose : Pose r.c (image r H) where
  conic _ _ hz _ a _ := (beacon r.toPurse).conic _ _ hz.2.ne_zero a
  yaw τ _ hz _ := (h.flight τ.1).turn (a:=0) (h.vest hz.1 _ _) hz.2.ne_zero _ _

variable [ArcTheory]
theorem bid : Bid r.c (seedBonus r.c) (source r H) := by
  intro τ z hz
  refine ((h.flight τ.1).band_price (a:=τ.2) (h.vest hz.1 _ _) hz.2 ?_ (h.anchor hz.1 _ _)).mono
    (by price [range_risk r.c (depth r.c z.1), clock_ranks r.c])
  rw [h.charge]; eprice [r.c.y.pos]

theorem fee (z) (hz : z ∈ ribbon r.c) (u : z.2 ⬝ᵥ z.2 = 1) :
    Price (payday r.c)
      ((pilotFilm r.c + source r H) 0 z - r.graph .surrogate (w 0) z) := by
  rw [source, add_sub_cancel]
  have g := (h.flight 0).fee (h.vest hz.1 _ _) u
  rw [h.charge] at g
  exact g

theorem exact (i z) (hz : z ∈ ribbon r.c) :
    ExactPrice 0 (point r i z).2 :=
  h.exact_query i (h.well hz.1).base hz.2.ne_zero

theorem period (i z) (hz : z ∈ ribbon r.c)
    (τ a) (ha : Beat .merged r.c.y.time r.c.mz a) :
    dye (sample r H i) (τ+(0, still a)) z = dye (sample r H i) τ z := by
  change KC.ofK (H (τ.1+0) (τ.2+still a) (point r i z)) = _
  rw [add_zero, show still a = a from ha.project, add_comm τ.2,
    (h.flight _).repeats (h.lawful.valid.merge.back ha) _ _ (h.exact i z hz)]
  rfl

end Launch

abbrev cloth {ρ : Type} (a : Param → (ρ → K)) (g : D.Strip Unit ρ) : Color :=
  fun τ z => g () (a τ, z.1)

/-- Two tape readings in one studio, accounting for all sample properties.
The joint taped family pays for West and also supplies lifts across
the whole ribbon; at the old end (East) use the rear identification
with an earlier Wind, to get the fan record. -/
structure Screenplay (r : Pict.House) (w : K → Wind r.active) (H : K → Ham)
    (d : Daylight f) (v : r.active.View) : Prop extends Launch r w v.back H where
  sync : f.c = r.c
  halo : v.Halo r.z.year 0 ∅
  real (θ a z) : ExactPrice 0 z.2 → KC.ofK (H θ a z) = v.H1 ((w θ).take a) z
  east : ∃ u : Wind r.active, ∃ (b : Ledger), ∃ C,
    Seal d.badge C b ∧ b.Owns u id r.active.cap ∧ (u.scene id).Fine ∧
    ∀ θ a z, z.1 ∈ belt r.c → East r.c (depth r.c z.1) → ExactPrice 0 z.2 →
      v.H1 ((w θ).take a) z = v.H1 (u.take a) z
  west : ∃ (ρ : Type) (_ : Finite ρ) (a : Param → (ρ → K)) (s : r.active.Scene Unit Unit ρ), ∃ π P,
    Lifts a ∧ (∀ τ : Param, s ((), a τ) = (w τ.1).take τ.2) ∧
    r.active.Deck π P ∧ s.Script π P ∧
    ∀ m ∈ r.active.thin Unit, ∀ g, P m g →
      WestCoat f r.active.cap (cloth a g)

namespace Screenplay
variable {w : K → Wind r.active} {v : r.active.View}
    (p : Screenplay r w H d v)

include p

theorem quota : r.active.cap ≤ limit f.c := p.sync.symm ▸ p.wallet

variable [Silo.Warden.LowTheory] [ArcTheory] [FilterTheory] [TransferTheory]
  [ElemTheory] [HullTheory]

private theorem cover {ρ : Type} [Finite ρ] {a : Param → ρ → K}
    {s : r.active.Scene Unit Unit ρ} {π P}
    (l : Lifts a) (deck : r.active.Deck π P) (script : s.Script π P)
    {Q : Color → Prop} {i}
    (test : ∀ m ∈ r.active.thin Unit, ∀ g, P m g → Q (cloth a g))
    {S : Set Pt} (inside : S ⊆ ribbon r.c)
    (light : ∀ u, Clear f.c u → ∀ g, Q g → ∀ h,
      (∀ τ z, z ∈ S → h τ z = u z * g τ z) → Q h)
    (e : ∀ (τ : Param) z, z ∈ S → v.H1 ((w τ.1).take τ.2) (point r i z) =
      v.H1 (s ((), a τ)) (point r i z)) :
    Covers (point r i) Q S (dye (sample r H i)) := by
  have pal := p.halo.color_H1 (Q := fun g => Q (cloth a g)) deck script test
  apply Hood.cover pal l (fun _ hz => p.exact i _ (inside hz))
  · intro b hb g tg h h'
    refine light _ (p.sync.symm ▸ p.backdrop i p.eye hb) _ tg _ ?_

    intro τ z hz
    rw [h' _ _ hz, point, p.backdrop_at i p.eye hb (inside hz)]
  · intro τ z hz
    exact (p.real _ _ _ (p.exact i _ (inside hz))).trans (e τ z hz)

variable [IntegrationTheory] [FourierTheory]

theorem sample_piece (i) : Piece d r.active.cap (dye (sample r H i)) := by
  obtain ⟨u, b, C, sig, own, fine, rear⟩ := p.east
  have ins : Hot f.c ⊆ ribbon r.c := fun _ hz => p.sync ▸ hz.1
  have e (θ a z) (hz : z ∈ Hot f.c) :
      v.H1 ((w θ).take a) (point r i z) = v.H1 (u.take a) (point r i z) :=
    let hz' : z ∈ Hot r.c := p.sync ▸ hz
    rear _ _ _ hz'.1.1 hz'.2 (p.exact i _ hz'.1)
  have vld := p.lawful.valid.active
  refine Piece.coat (q:=point r i) p.quota ?_ ?_ ?_ ?_ ?_
  · rw [p.sync]
    exact LiftsOn.id.fst.pair (p.query_lifts i)
  · obtain ⟨ρ, _, a, s, π, P, l, eval, dk, script, test⟩ := p.west
    exact p.cover l dk script test (by rw [p.sync])
      (fun _ hu _ hg _ => hg.light d hu) (fun τ _ _ => by rw [eval])
  · exact p.cover (a:=Prod.snd) LiftsOn.id.snd
      (own.deck (Cadence.mild .entered) le_rfl vld.cap_pos)
      (own.script vld.toSpecs le_rfl fine)
      (fun _ hm _ tg => sig.ledger p.quota (own.raise hm.1 le_rfl tg)) ins
      (fun _ hu _ hg _ => hg.light d.clock p.quota hu)
      (fun _ _ hz => e _ _ _ hz)

  · rw [p.sync]; exact p.period i
  · intro z hz τ θ
    have hh := p.exact i z (ins hz)
    simp only [dye, sample, veil, Prod.fst_add, Prod.snd_add, add_zero]
    rw [p.real _ _ _ hh, p.real _ _ _ hh, e _ _ _ hz, e _ _ _ hz]

theorem asset : Asset r.c d.box 1 (seedBonus r.c) (source r H) :=
  ⟨p.package p.sync p.sample_piece, p.pose.sub p.pilot_pose, p.bid⟩

end Screenplay

/-! ## Apron film

One other source besides the energy: we need a film giving the old
generator on the rear apron and still affordable on its larger depth
discs there. The input record `Veil` is adapted to this:
we have the necessary momentum width in addition to card control
at fixed momentum (get the joint version by separate holomorphy).
-/

namespace Setting

abbrev Cloth := K → Sky → Plate.Fn K

def wrap (S : Cloth) : Film :=
  fun τ z => S 0 0 (yaw τ.2 z)

def train (r : Pict.House) (S : Cloth) : Film :=
  paper r.c (don r.c) * wrap S

variable {C : Fan.Cast} {p : Plate K} {S : Cloth}
variable (h : Setting r) (v : Veil r.toPurse C p S) {z : Pt} {τ : Param}

omit [Request] [Design] [Forecast] in
theorem yaw_lifts : Lifts (Function.uncurry yaw) := by
  have l := (LiftsOn.id (U:=Set.univ (α:=Sky × Pt)))
  have y := l.fst.apply 1
  have e := l.snd.fst
  have p := l.snd.snd
  refine .pair (.add (.pi fun i => ?_) (.pi fun i => ?_)) (.pi fun i => ?_)

  · fin_cases i
    · exact e.apply 0
    · exact (y.cos.mul (e.apply 1)).sub (y.sin.mul (e.apply 2))
    · exact (y.sin.mul (e.apply 1)).add (y.cos.mul (e.apply 2))
    · exact e.apply 3
  · simp only [Pi.single_apply]
    by_cases k : i = 0
    · simp only [ite_eq_left k]; exact l.fst.apply 0
    · simp only [ite_eq_right k]; exact .const _
  · fin_cases i
    · exact (y.cos.mul (p.apply 0)).sub (y.sin.mul (p.apply 1))
    · exact (y.sin.mul (p.apply 0)).add (y.cos.mul (p.apply 1))
    · exact p.apply 2

include h

theorem rack : shelf r.toPurse = brim r.c := by
  rw [shelf, h.lawful.dial]; rfl

include v

theorem wrap_pose : Pose r.c (wrap S) where
  conic τ _ hz _ ha _ := by
    unfold wrap
    rw [show yaw τ.2 = Plate.rigid _ _ from rfl, Plate.rigid_zoom]
    exact v.regular.conic (h.ribbon_yaw hz τ.2).2.ne_zero ha
  yaw τ _ _ a := by
    unfold act
    rw [add_comm]
    exact congrArg (S 0 0) (Plate.rigid_add _ _ _ _ _)

omit h in
theorem wrap_raises : Raises (dye (wrap S)) (ribbon r.c) :=
  (v.regular.lifts.comp
    ((LiftsOn.id.fst.snd.pair LiftsOn.id.snd).post yaw_lifts)
    (fun _ hz => Plate.rigid_mem_band _ _ hz.2.2)).ofK

omit h in
theorem wrap_period (hz : z ∈ ribbon r.c)
    {a} (ha : Beat .merged r.c.y.time r.c.mz a) (τ) :
    wrap S (τ+(0, D.still a)) z = wrap S τ z := by
  rw [add_comm]
  change S 0 0 (Plate.rigid (a 0 + _) (a 1 + _) z) = _
  rw [Plate.rigid_add]
  have nz := Plate.rigid_mem_slit (τ.2 0) (τ.2 1) (z:=z) hz.2.ne_zero
  exact (v.time _ ha.round.2 _ (Plate.rot_mem_slit _ nz)).trans (v.spin _ ha.spin _ nz)

omit v

/-- A whole spatial disc can use the veil. -/
theorem wraps (hz : z ∈ ribbon r.c) (l : Fuzzy (brim r.c) (depth r.c z.1)) :
    disc (Sun.fee r.c z) z.1 ⊆ {X | apron r.toPurse (r.h.level X)} := by
  intro X hx
  have u := h.step_east hz.1 hx
  change apron _ _
  rw [apron, h.rack]
  exact ⟨l.trans u.fore, (u.strip hz.1).hi⟩

theorem wraps_over (hz : z ∈ ribbon r.c) (l : Fuzzy (brim r.c) (depth r.c z.1)) :
    Fan.Card.pocketOver r.c.b (disc (Sun.fee r.c z) z.1) ⊆
      {q | apron r.toPurse (q 2)} := by
  intro q hq
  have u := (h.step_east hz.1 hq.2).strip hz.1
  have site := h.yard.site_of_turf hq.1 (h.turf u)
  simp only [Set.mem_ofPred]
  rw [← h.yard.level_at site]
  exact h.wraps hz l hq.2

include v

omit h in
theorem rack_eq (b : Base τ) (hz : z ∈ Plate.slit) (ζ) :
    dye (wrap S) (τ+ink ζ) z =
      ↑(S 0 ![τ.2 0, ζ, 0] z) := by
  have e : ![τ.2 0, ζ, 0] = D.still (τ+ink ζ).2 := by
    rw [b.ink]
    ext i; fin_cases i <;> rfl
  rw [e, v.rigid _ _ hz]
  rfl

omit h in
theorem rack_lifts (b : Base τ) (hz : z ∈ ribbon r.c) :
    Lifts (fun ζ => KC.ofK (S 0 ![τ.2 0, ζ, 0] z)) :=
  ((wrap_raises v).comp (((LiftsOn.const τ).add lifts_ink).pair (.const z))
    (fun _ _ => ⟨trivial, hz⟩)).congr (fun _ _ => rack_eq v b hz.2.ne_zero _)

theorem rack_hol (hz : z ∈ ribbon r.c) (l : Fuzzy (brim r.c) (depth r.c z.1))
    {X} (hx : X ∈ disc (Sun.fee r.c z) z.1) :
    Hol (fun p => dye (wrap S) τ (X, p)) (disc (Sun.fee r.c z) z.2) := by
  let y := Plate.rigid (τ.2 0) (τ.2 1)
  have t : apron r.toPurse (r.h.level (y (X, z.2)).1) := by
    change apron r.toPurse (depth r.c (yaw τ.2 (X, z.2)).1)
    rw [yaw_eq, h.depth_turn]
    exact h.wraps hz l hx

  have b : (X, z.2) ∈ Plate.band := hz.2
  have a := v.shape _ _ (Plate.rigid_mem_band (τ.2 0) (τ.2 1) b) t
  refine (a.comp ((Plate.hol_rigid (U:=Set.univ) (τ.2 0) (τ.2 1)).snd.comp
    (Hol.pair (.const X) .id) (fun _ _ => trivial)) ?_).linear
      (Algebra.linearMap K KC)
  intro p hp
  have e : (X, p) ∈ disc (Sun.fee r.c z) (X, z.2) :=
    high_prod_iff.mpr ⟨mem_disc.mp mem_disc_self, hp⟩
  refine ((high_prod_iff.mp (Plate.rigid_mem_disc (τ.2 0) (τ.2 1) e)).2).mono ?_
  change 6 * r.c.db ≤ RoadRates.price (depth r.c z.1)+6*r.c.db
  price [Strip.cost hz.1, clock_ranks r.c]

open Fan.Card

theorem wrap_paint [ArcTheory] [FourierTheory] (hz : z ∈ ribbon r.c)
    (l : Fuzzy (brim r.c) (depth r.c z.1))
    {t card} (m : Till C t z τ card r.c) (b : Base τ) :
    card.Paint 1 (disc (Sun.fee r.c z) z) (stripe (dye (wrap S)) τ) := by
  have l' : 5e-11*r.c.d.Ldiam ≤ depth r.c z.1 := by
    have e := l.two_mul (Strip.pos hz.1).le
    change 1e-10 * r.c.d.Ldiam ≤ _ at e
    linarith only [e]
  rw [disc_prod]
  refine Raw.of_flat (X:=id) (f:=stripe (dye (wrap S)) τ) ?_ (fun X hx _ => h.rack_hol v hz l hx)
  intro q hq
  have disc (X) (hx : X ∈ disc (Sun.fee r.c z) z.1) : (X, q) ∈ ribbon r.c :=
    h.disc_fan hz (high_prod_iff.mpr ⟨hx, hq⟩)
  refine (m.coat l' (h.wraps_over hz l) (v.cast q (disc _ mem_disc_self).2) 0
    (fun _ hx => rack_lifts v b (disc _ hx))).congr ?_
  exact fun _ hx => funext fun _ => (rack_eq v b (disc _ hx).2.ne_zero _).symm

omit h v in
theorem train_west (hz : z ∈ ribbon r.c) (w : ¬East r.c (depth r.c z.1)) (S τ) :
    train r S τ z = 0 :=
  mul_eq_zero_of_left (don_west (Strip.pos hz.1) w) _

omit h v in
theorem train_dark (r S) : DarkZero r.c (train r S) :=
  fun _ _ hz k => train_west hz k.calm.west _ _

theorem train_pose : Pose r.c (train r S) :=
  (h.wrap_pose v).paper_mul h.toClock _

theorem train_fit (hz : z ∈ ribbon r.c) (l : 3 * brim r.c ≤ depth r.c z.1)
    (m : z.2 ⬝ᵥ z.2 = 1) (x : r.h.Cone (r.port 0.65) z.1 z.2) :
    Price (r.tier 0.65 z.1) (train r S 0 z - p.S z) := by
  have g := h.wraps hz (.of_le (by linarith only [l, brim_pos r.c])) mem_disc_self
  change Price _ (don _ _ * S _ _ (Plate.rigid 0 0 z) - _)
  rw [Plate.rigid_zero, don, Profile.switch_one (don_step r.c) l, one_mul]
  exact v.close _ _ m g x

variable [ElemTheory]

theorem train_bid : Bid r.c (seedBonus r.c) (train r S) := by
  intro τ z hz
  by_cases l : East r.c (depth r.c z.1)
  · change Price _ (don _ _ * S 0 0 (yaw τ.2 z))
    rw [risk, ite_eq_left l]
    by_cases w : don r.c (depth r.c z.1) = 0
    · rw [w, zero_mul]; exact Price.zero
    have m : apron r.toPurse (r.h.level (yaw τ.2 z).1) := by
      change apron _ (depth r.c _)
      rw [yaw_eq, h.depth_turn]
      exact h.wraps hz (.of_le (by linarith only [loads_don w, brim_pos r.c])) mem_disc_self
    refine (((don_profile r.c).price _).mul (v.small _ (h.ribbon_yaw hz τ.2).2 m)).mono ?_
    rw [Purse.stipend, h.lawful.fee]
    change _ ≤ 0 + r.c.f * 0.06 * r.c.m.K * _
    eprice [r.c.y.pos]
  · rw [train_west hz l]; exact Price.zero

variable [ArcTheory] [FourierTheory] [IntegrationTheory]

omit [ArcTheory] [FourierTheory] [IntegrationTheory] in
theorem wide_v (hz : z ∈ ribbon r.c) :
    Hol (dye (train r S) τ) (disc (baud r.c) z) := by
  have e : r.width 75 = baud r.c := by rw [Purse.width, h.lawful.fee]
  have g := (v.regular.rigid_comp (τ.2 0) (τ.2 1)).hol z hz.2
  rw [e] at g
  exact ((h.profile_baud (don_profile r.c) hz).mul g).linear (Algebra.linearMap K KC)

theorem train_wear {b : Badge r.c} {t} (m : Seal b C t) :
    Wear b 1 (dye (train r S)) where
  wide hz _ := h.wide_v v hz
  lifts := (((h.depth_lifts.comp (LiftsOn.id.snd.fst) (fun _ _ => trivial)).post
    (don_profile r.c).lifts).ofK.mul (wrap_raises v)).congr
      (fun _ _ => (KC.ofK_mul ..).symm)
  rest hz a τ := congrArg KC.ofK (by
    cases a with
    | cyclic k => exact congrArg (_ * ·) (wrap_period v hz k τ)
    | calm _ s => rw [train_west hz s.west, train_west hz s.west]
    | east _ _ => simp [train, wrap, paper, veil])

  paint {z τ} hz a := by
    have coh := b.coherent hz a
    by_cases l : Fuzzy (brim r.c) (depth r.c z.1)
    · have w := h.wrap_paint v hz.1 l (m.records hz a) a
      have u := Raw.scalar (k:=0) (X:=Prod.fst) coh
        ((h.profile_east (don_profile r.c) hz.1).linear (Algebra.linearMap K KC))
      exact (u.mul w coh (by eprice [])).congr
        (fun _ _ => funext fun _ => (KC.ofK_mul ..).symm)
    · refine (Raw.scalar coh (Hol.const 0)).congr (fun q hq => funext fun _ => ?_)
      have w : don r.c (depth r.c q.1) = 0 := by
        by_contra n
        apply l
        exact (Fuzzy.of_le (by linarith only [loads_don n, brim_pos r.c])).trans
          (h.step_east' hz.1 hq).back
      simp [stripe, dye, train, paper, w]

theorem train_asset (sync : f.c = r.c) {t} (m : Seal d.badge C t) :
    Asset r.c d.box 1 (seedBonus r.c) (train r S) := by
  have u : ∀ b : Badge f.c, Seal b C t → Wear b 1 (dye (train r S)) := by
    rw [sync]
    exact fun _ => h.train_wear v
  have cap : Daylight.unitCount f.c 1 ≤ limit f.c := by eprice []
  refine ⟨⟨(u d.badge m).mono (by eprice []), ?_, cap⟩, h.train_pose v, h.train_bid v⟩
  have g := Texture.plain d (u:=fun _ => 0) (fun _ _ => Hol.const 0)
  refine (g.mono d (Nat.zero_le _) (count_le cap)).congr fun z hz τ => ?_
  rw [sync] at hz ⊢
  have w := hz.watch.west
  rw [← h.depth_view hz] at w
  rw [dye, train_west (h.ribbon_place hz) w, KC.ofK_zero]
  rfl

end Setting

variable [FourierTheory] [IntegrationTheory] [ElemTheory] [ArcTheory]
  [FilterTheory] [TransferTheory] [Silo.Warden.LowTheory]
  [HullTheory] [GenericTheory]
  [Geo.StaffTheory] [Geo.OrthoTheory] [Geo.Locate] [Geo.MeridianTheory] [Newton] [Surgery]

/-- Through optical solution and plate seam. -/
theorem Screenplay.land
    {w : K → Wind r.active} {v : r.active.View}
    (h : Screenplay r w H d v)
    {C p S t} (veil : Veil r.toPurse C p S) (sig : Seal d.badge C t)
    (lee : r.Lee (3 * brim r.c) 0.65 (r.width 75) (w 0) p) (axis : r.Axis r.wall p) :
    ∃ g q, Landing r (w 0) p d.box g q := by
  have e := h.asset
  have s := h.train_asset veil h.sync sig
  refine Surgery.stitch h.toSetting ⟨h.sync ▸ d.casts, lee, axis, e, s, ?_, Setting.train_dark _ _,
    h.fee, fun _ => h.train_fit veil⟩
  rw [← h.sync] at e s ⊢
  exact d.solves e s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun
