module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Bills
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand.Charts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthXBandLine
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthMacroFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Scope.MacroIsolation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Release
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundrySpecs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.OneWay

/-!
# EXBand: clearing rulings

Exterior band solution, step 1.
Release along a whole arc through the equation zone. Use start as a
barrier; post to select the switch and end. Only a short final portion
needs tilted clocks. Enclose the arc in a tube of inverse-subpower radius:
* isolation works throughout;
* we can enter with a single-patch source;
* on exit, though we can owe a residual, it has no impact
  near **any** ruling.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand

set_option autoImplicit false
noncomputable section

open Ep Cyl ER
open scoped Accelerate FastAdditive

section
open scoped Dominance Epoch Price VDom VPrice

epoch_bundle Routes where
  release := Bad.release
  arc := xArc
  regular := station_good

variable [Epoch]

def support [Cur] (s : Side) : Set (X 4) := {x | 3 ≤ startX s x}

def target (s : Side) (x : ℋ (X 4)) := Ev (x ∈ zone s)

/-- Tube for the permitted surgery at a contact. It swallows the small
source patch; hence if a bad point (on *any* ruling halo) gets through
the surgery into the residual, it remained in this tube. Then isolation
puts it right back on this ruling halo and the local exact equation
applies. -/
structure Corridor (s : Side) (x : ℋ (X 4))
    (l : ℋ Ruling) (u v δ : ℋ ℝ) : Prop where
  ruling : Ev (l ∈ s.region.rulings)
  ball : Ev (Metric.closedBall x H.val⁻¹ ⊆ Bad.tube l u v δ)
  route : Bad.Route s.region l (target s) (support s) u v δ
  time (y : ℋ (X 4)) : Ev (y ∈ Bad.tube l u v δ) → K.Bd a (y 0)
  gate : Ev (Bad.tube l u v δ ⊆ gate s)
  captures (y : ℋ (X 4)) :
    Ev (y ∈ Bad.tube l u v δ) → target s y → ¬ Clear s y →
      Ev (y 0 ∈ Set.Icc u v) ∧ Bad.Touch y (l.pt (y 0))

open Filter Topology Set

/-! ## Support stability -/

variable {s : Side}

section
variable [Cur] {C : ℝ} (m : Map C)
include m

lemma Map.closed : IsClosed (support s) :=
  isClosed_le continuous_const
    (continuous_iff_continuousAt.mpr (fun x => (m.start_reg s x trivial).continuousAt))

lemma Map.tempo {y : X 4} (ok : y ∈ gate s) (level : startX s y = 3) :
    (ST.coord univ (sky s)).TempoAt (startX s) y := by
  have reg : CAt 1 (startX s) y := (m.start_reg s y trivial).lower le_top
  refine ⟨(Atlas.funcAt_euclid (mem_univ y)).mpr (.of_cAt reg (by decide)), fun v fut nz => ?_⟩
  obtain ⟨r, w, pos, unit, fw, rfl⟩ := via_unit (m.temporal s y) fut nz
  have speed := (m.speed_sky ok unit fw).start (by rw [level]; constructor <;> norm_num)
  change 0 < (Atlas.euclid univ).deriv _ _ _
  rw [Atlas.deriv_euclid (mem_univ y), eDeriv_of_cAt thick_univ trivial reg, map_smul]
  exact mul_pos pos ((inv_pos.mpr (one_pos.trans_le m.one)).trans_le speed)

lemma Map.stable {D : Set (X 4)} (safe : D ⊆ gate s) :
    Bad.Stable s.region.actual D (support s) := by
  rintro _ _ high ⟨x, h, mem, rfl, rfl⟩
  have cont : ContinuousOn x (Icc 0 1) := h.cont
  refine OneWay.pass (q := 3) (f := startX s ∘ x) ?_ ?_ high (right_mem_Icc.mpr zero_le_one)
  · exact fun t ht => (m.start_reg s (x t) trivial).continuousAt.comp_continuousWithinAt
      (cont t ht)
  intro t ht level
  have ht' : t ∈ Icc 0 1 := ⟨ht.1, ht.2.le⟩
  obtain ⟨u, nhd, mono⟩ := h.test t ht' _ (m.tempo (safe (mem ht')) level)
  filter_upwards [OneWay.right_le ht nhd, self_mem_nhdsWithin] with z hz tz
  exact mono (mem_of_mem_nhdsWithin ht' nhd) hz tz.le

end

/-! ## Preparing the tube radius

We take the margin δ of the surgery very small on the scale
of the overall geometry, including ruling isolation, but still
invsubpower. In particular the tube about our arc need not be
tiny on the scale of the vacuum layer.
-/

structure Setting [Cur] (s : Side) (C D δ : ℝ) : Prop extends Map C where
  arc_const : 1 ≤ D
  small : macroX * D ≤ C⁻¹/100
  positive_margin : 0 < δ
  thin : factor C * (1 + D) * δ ≤ macroX/100
  isolate : ∀ l ∈ s.region.rulings, ∀ k ∈ s.region.rulings,
    ∀ t ∈ l.times, ∀ u ∈ k.times,
      l.pt t ∈ gate s → dist (l.pt t) (k.pt u) ≤ 2*δ → l = k
  arc : ∀ l ∈ s.region.rulings, ∃ a b, XArc s l a b D
  at_station : ∀ x ∈ tube 1, Temporal (station.G s x)
  velocity : ∀ x v, v 0 = 1 → Future (sky s x) dtCov v →
    H.val⁻¹ * ‖v‖ ≤ widthX^2 / 2
  inv : H.val⁻¹ ≤ widthX^4

variable {C D : ℝ}

theorem setting [Ladder] [Air] [Routes] (s : Side) :
    ∃ C D : ℝ, ∃ δ : ℋ ℝ, Bad.Room δ ∧ Ev (Setting s C D δ) := by
  obtain ⟨C, one, m⟩ := map_exists
  obtain ⟨D, arc_const, arcs⟩ := Routes.arc
  obtain ⟨η, margin, inside⟩ := gate_safe s
  obtain ⟨S, scope⟩ := Air.scope s.region _ margin
  obtain ⟨A, size⟩ := (Air.climate.temper s.region).actual.size
  obtain ⟨B, bpos, norm⟩ := temporal_norm_le 3 A
  let δ : ℋ ℝ := min (S.val⁻¹ / 2) (macroX / 100 / (factor C * (1+D)))
  have pos : Ev (0 < δ) := by
    evt [m]
    unfold δ
    price only [S.pos, m.factor_one, m.positive, arc_const]
  have room : K.Lo 0 δ := by
    unfold δ at pos ⊢
    dominance only [scope.radius.2, aperture.2, factor_mag one, arc_const, pos]
  have small : Ev (macroX * D ≤ C⁻¹/100) :=
    (Air.climate.aperture.1.mul_const D).eventually (ge_mem_nhds (by rw [zero_mul]; positivity))
  have vel : Ev (H.val⁻¹ * B ≤ widthX^2 / 2) := by dominance only [width_mag]
  have inv : Ev (H.val⁻¹ ≤ widthX^4) := by dominance only [width_mag]
  refine ⟨C, D, δ, ⟨pos, room⟩, ?_⟩
  evt [m, arcs, margin.1, inside, scope.isolate, size, pos, small, vel, inv, Routes.regular]
    with m arcs eta inside isolate size pos small vel inv reg
  refine ⟨m, arc_const, small, pos, ?_, ?_, ?_, ?_, ?_, inv⟩
  · unfold δ
    exact (le_div_iff₀' (by price only [m.factor_one, arc_const])).mp (min_le_right ..)
  · intro l hl k hk t ht u hu ok d
    apply isolate l hl k hk t ht u hu
    · exact (inside _ ok).mono (by price only [eta.1])
    exact d.trans ((le_div_iff₀' (by norm_num)).mp (min_le_left ..))
  · intro l hl
    obtain ⟨r, h, rfl⟩ := Region.mem_rulings.mp hl
    cases s
    · exact ⟨_, _, (arcs r h).1⟩
    · exact ⟨_, _, (arcs r h).2⟩
  · intro x hx
    exact (reg.bg.geometry.geo.good.good s x hx).eventually_temporal.self_of_nhds
  · intro x v unit fut
    refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr H.pos.le)).trans vel
    simpa only [unit, mul_one] using norm _ (m.temporal s x) (size x) v fut

namespace Setting
variable [Cur] {δ : ℝ} (m : Setting s C D δ)
include m

lemma aperture_arc : macroX ≤ D⁻¹ := by
  price only [m.arc_const, m.small, m.one]

lemma aperture_marker : macroX ≤ C⁻¹/100 :=
  (le_mul_of_one_le_right m.positive.le m.arc_const).trans m.small

lemma radius : factor C * δ ≤ macroX/100 := by
  price only [m.factor_one, m.arc_const, m.positive_margin, m.thin]

lemma radius_le : δ ≤ macroX/100 :=
  (le_mul_of_one_le_left m.positive_margin.le m.factor_one).trans m.radius

lemma radius_unit : δ ≤ 1 := by price only [m.radius_le, m.aperture]

lemma tiny {x y : X 4} (d : dist x y ≤ δ) :
    factor C * dist x y ≤ macroX/100 :=
  (mul_le_mul_of_nonneg_left d (by price only [m.factor_one])).trans m.radius

/-- A zone point cannot be near endpoints of the surgery segment. -/
lemma endpoints {x y : X 4} (hx : x ∈ zone s) (d : dist x y ≤ (1+D)*δ) :
    1.7 < startX s y ∧ postX s y < macroX/8 := by
  have near : factor C * dist x y ≤ macroX/100 := by
    price only [d, m.factor_one, m.thin]
  constructor
  · vprice [near, m.start_factor s x y, hx.2.1, m.aperture]
  · vprice [near, m.post_factor s x y, hx.2.2, m.zone_post, m.positive]

end Setting

/-! ## Segment choice within a ruling

Start at level 1.7; switch and finish at posts ±macroX/8.
-/

section
variable [Cur]

structure Segment (s : Side) (C D δ : ℝ) (l : Ruling) (u w v : ℝ) : Prop
    extends Setting s C D δ where
  ruling : l ∈ s.region.rulings
  order : w ∈ Icc u v
  length : v - u ≤ D
  vel (t t') : dist (l.pt t) (l.pt t') ≤ D * |t-t'|
  times : Icc u v ⊆ l.times
  center : ∀ t ∈ Icc u v, l.pt t ∈ zoneX s 1.7 (macroX/4)
  start_at : startX s (l.pt u) = 1.7
  switch : postX s (l.pt w) = -(macroX/8)
  finish : postX s (l.pt v) = macroX/8
  early : ∀ t ∈ Icc u w, postX s (l.pt t) ≤ -(macroX/10)
  late : ∀ t ∈ Icc w v, -(macroX/8) ≤ postX s (l.pt t)
  slope_end : ∀ t ∈ Icc w v, DifferentiableAt ℝ l.pt t ∧ deriv l.pt t 0 = 1 ∧
    D⁻¹ ≤ fderiv ℝ (postX s) (l.pt t) (deriv l.pt t)

variable {δ : ℝ}

omit [Epoch] [Cur] in
lemma along {l : Ruling} {f : X 4 → ℝ} (reg : COn ⊤ f univ)
    {t : ℝ} (ht : DifferentiableAt ℝ l.pt t) :
    HasDerivAt (f ∘ l.pt) (fderiv ℝ f (l.pt t) (deriv l.pt t)) t :=
  ((reg _ trivial).diff le_top).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt

/-- Find the surgery segment through a contact. IVT gives the endpoints;
start and post levels are barriers (one-way). -/
theorem Setting.segment (m : Setting s C D δ) {l : Ruling} (r : l ∈ s.region.rulings)
    {t : ℝ} (ht : t ∈ l.times) {x : X 4} (hx : x ∈ zone s) (d : dist x (l.pt t) ≤ δ) :
    ∃ u w v, t ∈ Icc u v ∧ Segment s C D δ l u w v := by
  have c := m.endpoints hx (d.trans (by price only [m.positive_margin, m.arc_const]))
  obtain ⟨a, b, g⟩ := m.arc l r
  have time : t ∈ Icc a b := by
    refine ⟨le_of_not_gt fun lt => ?_, g.finish t ht⟩
    price only [g.inlet t ht lt.le, c.1]
  let S := startX s ∘ l.pt
  let P := postX s ∘ l.pt
  have sc : ContinuousOn S (Icc a b) := fun _ h =>
    (along (m.start_reg s) (g.future _ (g.times h)).1).continuousAt.continuousWithinAt
  have pc : ContinuousOn P (Icc a b) := fun _ h =>
    (along (m.post_reg s) (g.future _ (g.times h)).1).continuousAt.continuousWithinAt

  -- crossings given by endpoint levels
  have pos := m.positive
  obtain ⟨u, hu, start⟩ := intermediate_value_Icc time.1
    (sc.mono (Icc_subset_Icc le_rfl time.2))
    (show 1.7 ∈ Icc (S a) (S t) from
      ⟨(g.inlet a (g.times ⟨le_rfl, g.ab⟩) le_rfl).trans (by norm_num), c.1.le⟩)
  obtain ⟨v, hv, finish⟩ := intermediate_value_Icc time.2
    (pc.mono (Icc_subset_Icc time.1 le_rfl))
    (show macroX/8 ∈ Icc (P t) (P b) from
      ⟨c.2.le, (show macroX/8 ≤ D⁻¹ by price only [m.aperture_arc, pos]).trans g.endcap⟩)
  have low : P u ≤ -0.3 := m.apart s (l.pt u) (start.le.trans (by norm_num))
  have sub := Icc_subset_Icc hu.1 hv.2
  obtain ⟨w, hw, switch⟩ := intermediate_value_Icc (hu.2.trans hv.1) (pc.mono sub)
    (show -(macroX/8) ∈ Icc (P u) (P v) by
      constructor <;> price only [m.aperture, pos, low, finish])

  -- no return through any post level in the crossing window
  have preserve {i j q : ℝ} (ui : u ≤ i) (ij : i ≤ j) (jv : j ≤ v) (gap : |q| ≤ macroX)
      (high : q ≤ P i) : q ≤ P j := by
    have k := (Icc_subset_Icc ui jv).trans sub
    refine OneWay.pass (pc.mono k) ?_ high (right_mem_Icc.mpr ij)
    rintro z hz rfl
    have hz' := g.times (k (Ico_subset_Icc_self hz))
    have vel := g.slope z hz' (gap.trans m.aperture_arc)
    exact (OneWay.rising (along (m.post_reg s) (g.future _ hz').1)
      (pos.trans_le (m.aperture_arc.trans vel))).2.mono fun _ h => h.le
  have high (z) (hz : z ∈ Icc u v) : P z ≤ macroX/4 := by
    by_contra! h
    have p := preserve hz.1 hz.2 le_rfl (by vprice [pos]) h.le
    price only [p, finish, pos]
  have early (z) (hz : z ∈ Icc u w) : P z ≤ -(macroX/10) := by
    by_contra! h
    have p := preserve hz.1 hz.2 hw.2 (by vprice [pos]) h.le
    price only [p, switch, pos]
  have late (z) (hz : z ∈ Icc w v) : -(macroX/8) ≤ P z :=
    preserve hw.1 hz.1 hz.2 (by vprice [pos]) switch.ge

  -- package; the start level is also a barrier
  refine ⟨u, w, v, ⟨hu.2, hv.1⟩, m, r, hw, (sub_le_sub hv.2 hu.1).trans g.length, g.vel,
    sub.trans g.times, ?_, start, switch, finish, early, late, ?_⟩
  · intro z hz
    refine ⟨g.cyl z (g.times (sub hz)), OneWay.pass (sc.mono sub) ?_ start.ge hz, high z hz⟩
    intro i hi eq
    have hi' := g.times (sub (Ico_subset_Icc_self hi))
    obtain ⟨dif, tick, fut⟩ := g.future i hi'
    have cyl := g.cyl i hi'
    have speed := m.speed s _ _ _ cyl (by rw [dist_self]; positivity) (m.at_station _ cyl)
      tick fut
    have vel := speed.start ⟨eq.ge.trans' (by norm_num), eq.le.trans (by norm_num)⟩
    exact (OneWay.rising (along (m.start_reg s) dif)
      ((inv_pos.mpr (one_pos.trans_le m.one)).trans_le vel)).2.mono fun _ h => h.le
  · intro z hz
    have both : z ∈ Icc u v := ⟨hw.1.trans hz.1, hz.2⟩
    have ht := g.times (sub both)
    exact ⟨(g.future _ ht).1, (g.future _ ht).2.1, g.slope _ ht
      ((show |P z| ≤ macroX by vprice [late z hz, high z both, pos]).trans m.aperture_arc)⟩

omit [Epoch] [Cur] in
lemma dist_time {l : Ruling} {t : ℝ} {y : X 4} :
    |y 0 - t| ≤ dist y (l.pt t) :=
  norm_le_pi_norm (y - l.pt t) 0

namespace Segment
variable {l : Ruling} {u w v : ℝ} (h : Segment s C D δ l u w v) {y : X 4}
include h

lemma tail_short : v - w ≤ C⁻¹/100 := by
  have dif : DifferentiableOn ℝ (postX s ∘ l.pt) (Icc w v) :=
    fun t ht => (along (h.post_reg s) (h.slope_end _ ht).1).differentiableAt.differentiableWithinAt
  have hi := (convex_Icc w v).mul_sub_le_image_sub_of_le_deriv dif.continuousOn
    (dif.mono interior_subset) (C := D⁻¹) (fun t ht => by
      obtain ⟨d, _, lo⟩ := h.slope_end t (interior_subset ht)
      rwa [(along (h.post_reg s) d).deriv])
    w ⟨le_rfl, h.order.2⟩ v ⟨h.order.2, le_rfl⟩ h.order.2
  rw [Function.comp_apply, Function.comp_apply, h.finish, h.switch] at hi
  calc
    _ ≤ D * macroX := (inv_mul_le_iff₀ (one_pos.trans_le h.arc_const)).mp
      (hi.trans (by price only [h.positive]))
    _ ≤ _ := (mul_comm ..).trans_le h.small

lemma first : Bad.tube l u w δ ⊆ Bad.tube l u v δ := by
  rintro y ⟨t, ht, d⟩
  exact ⟨_, ⟨ht.1, ht.2.trans h.order.2⟩, d⟩

lemma second : Bad.tube l w v δ ⊆ Bad.tube l u v δ := by
  rintro y ⟨t, ht, d⟩
  exact ⟨_, ⟨h.order.1.trans ht.1, ht.2⟩, d⟩

lemma zone_tube : Bad.tube l u v δ ⊆ zoneX s 1.5 (macroX/2) := by
  rintro y ⟨t, ht, d⟩
  apply h.transfer (h.center t ht) (h.tiny d) <;> price only [h.positive, h.aperture]

lemma gate_tube : Bad.tube l u v δ ⊆ gate s := by
  intro y hy
  obtain ⟨a, b, c⟩ := h.zone_tube hy
  exact ⟨a, b.trans' (by norm_num), c⟩

lemma safe : Bad.tube l u v δ ⊆ s.region.safe :=
  fun _ hy => h.into_safe (h.gate_tube hy)
    (by rw [dist_self, mul_zero]; price only [h.positive])

lemma vac_head : Bad.tube l u w δ ⊆ vacZoneX s := by
  intro y hy
  obtain ⟨a, b, _⟩ := h.zone_tube (h.first hy)
  obtain ⟨t, ht, d⟩ := hy
  refine ⟨a, b, ?_⟩
  vprice [h.post_factor s y (l.pt t), h.tiny d, h.early t ht, width_pos, h.positive]

lemma tail_time (hy : y ∈ Bad.tube l w v δ) : |y 0 - w| ≤ C⁻¹/50 := by
  obtain ⟨t, ht, d⟩ := hy
  vprice [dist_time.trans d, h.radius_le, h.aperture_marker, h.tail_short, ht.1, ht.2]

lemma tail_inner (side : s = .inner) (hy : y ∈ Bad.tube l w v δ) :
    rad y ∈ Icc 0.9 0.99 := by
  subst s
  obtain ⟨a, _, c⟩ := h.zone_tube (h.second hy)
  have lo : -0.01 ≤ postX .inner y := by
    obtain ⟨t, ht, d⟩ := hy
    vprice [h.post_factor .inner y (l.pt t), h.tiny d, h.late t ht, h.aperture]
  have b : 0.5 ≤ rad y := by
    by_contra! lt
    price only [lo, (h.short y lt.le).1]
  have := (h.post_overlap y ⟨b, a⟩).1
  constructor <;> price only [c, lo, this, h.aperture]

lemma around {y : X 4} {z t r : ℝ} (d : dist y (l.pt t) ≤ r) (hz : |t-z| ≤ r) :
    dist y (l.pt z) ≤ (1+D) * r := by
  rw [add_mul, one_mul]
  apply (dist_triangle y (l.pt t) (l.pt z)).trans
  exact add_le_add d ((h.vel ..).trans (mul_le_mul_of_nonneg_left hz
    (zero_le_one.trans h.arc_const)))

lemma time (hy : y ∈ Bad.tube l u v δ) (hx : y ∈ zone s) : y 0 ∈ Icc u v := by
  obtain ⟨t, ht, d⟩ := hy
  constructor
  · by_contra! lt
    exact (h.endpoints hx (h.around d (z := u) (by vprice [dist_time.trans d, ht.1, lt]))).1.ne'
      h.start_at
  · by_contra! gt
    exact (h.endpoints hx (h.around d (z := v) (by vprice [dist_time.trans d, ht.2, gt]))).2.ne
      h.finish

/-- If there's another near ruling, isolation means *same ruling*.
Bound error also for re-centering the time. -/
lemma same (hy : y ∈ Bad.tube l u v δ) {k} (r : k ∈ s.region.rulings)
    {z} (hz : z ∈ k.times) (d : dist y (k.pt z) ≤ δ) :
    dist y (l.pt (y 0)) ≤ (1+D) * dist y (k.pt z) := by
  obtain ⟨t, ht, d'⟩ := hy
  have eq := h.isolate l h.ruling k r _ (h.times ht) z hz
    (h.gate_tube ⟨t, ht, by rw [dist_self]; exact h.positive_margin.le⟩)
    (by vprice [d, d'])
  subst k
  apply h.around le_rfl
  rw [abs_sub_comm]
  exact dist_time

lemma duration {x : X 4} (hx : x ∈ Bad.tube l u v δ) (hy : y ∈ Bad.tube l u v δ) :
    |y 0 - x 0| ≤ D + 2 := by
  obtain ⟨t, ht, d⟩ := hx
  obtain ⟨z, hz, e⟩ := hy
  vprice [dist_time.trans d, dist_time.trans e, ht.1, ht.2, hz.1, hz.2,
    h.radius_unit, h.length]

end Segment
end

/-! ## The tilt

Final piece, short on the scale of the coefficient C in the post
speed bound. Tilt positively to beat this speed error through
the solve. The clock cutoff is above target even with this tilt,
and low enough that we stay in vacuum below the cutoff.
-/

section
variable [Cur]

def tilt (s : Side) (w : ℝ) := tilted (postX s) (widthX^2) w

def cutoff (C : ℝ) := C⁻¹/4 * widthX^2

namespace Segment
variable {δ : ℝ} {l : Ruling} {u w v : ℝ} (h : Segment s C D δ l u w v)
  {y : X 4}
include h

lemma smooth : COn ⊤ (tilt s w) (Bad.tube l w v δ) :=
  fun _ _ => tilted_reg (h.post_reg s _ trivial)

lemma dtilt (y e : X 4) (unit : e 0 = 1) :
    fderiv ℝ (tilt s w) y e = fderiv ℝ (postX s) y e + widthX^2 :=
  tilted_speed (h.post_reg s _ trivial) unit

lemma forward (t) (ht : t ∈ Icc w v) :
    D⁻¹ ≤ fderiv ℝ (tilt s w) (l.pt t) (deriv l.pt t) := by
  obtain ⟨_, unit, lo⟩ := h.slope_end t ht
  rw [h.dtilt _ _ unit]
  exact lo.trans (le_add_of_nonneg_right (sq_nonneg _))

lemma before (hy : y ∈ Bad.tube l w v δ) (hx : y ∈ zone s) :
    tilt s w y ≤ cutoff C - H.val⁻¹ := by
  unfold tilt cutoff tilted
  have sq : widthX^2 ≤ C⁻¹/100 :=
    (show widthX^2 ≤ macroX by price only [h.narrow, h.width, width_pos]).trans h.aperture_marker
  price +defeq only [hx.2.2, h.inv, (abs_le.mp (h.tail_time hy)).2, sq, width_pos]

lemma post_bound (hy : y ∈ Bad.tube l w v δ) (sol : tilt s w y ≤ cutoff C) :
    postX s y ≤ C⁻¹/3 * widthX^2 := by
  unfold tilt cutoff tilted at sol
  price +defeq only [sol, (abs_le.mp (h.tail_time hy)).1, h.one, width_pos]

lemma vac_tail :
    Bad.clip (tilt s w) (cutoff C) (Bad.tube l w v δ) ⊆ vacZoneX s := by
  rintro y ⟨hy, sol⟩
  obtain ⟨a, b, _⟩ := h.zone_tube (h.second hy)
  have coef : C⁻¹/3 ≤ 1 := by price only [inv_le_one_of_one_le₀ h.one]
  have sq : widthX^2 ≤ widthX := by price only [width_pos, h.narrow]
  exact ⟨a, b, (h.post_bound hy sol).trans ((mul_le_of_le_one_left (sq_nonneg _) coef).trans sq)⟩

lemma temporal_unit (hy : y ∈ Bad.tube l w v δ) (sol : tilt s w y ≤ cutoff C)
    (e : X 4) (unit : e 0 = 1) (fut : Future (sky s y) dtCov e) :
    H.val⁻¹ * ‖e‖ ≤ fderiv ℝ (tilt s w) y e := by
  rw [h.dtilt _ _ unit]
  have ok := h.gate_tube (h.second hy)
  have lo := (h.speed_sky ok unit fut).post (ok.2.1.trans' (by norm_num))
  have err : C * max (postX s y) 0 ≤ widthX^2 / 3 := by
    have cpos := one_pos.trans_le h.one
    rw [← le_inv_mul_iff₀ cpos, ← mul_div_assoc, ← div_mul_eq_mul_div]
    exact max_le (h.post_bound hy sol) (by positivity)
  have small : widthX^8 ≤ widthX^2/6 := by price only [h.narrow, width_pos]
  price only [lo, err, small, h.velocity y e unit fut]

lemma spacelike (y) (hy : y ∈ Bad.clip (tilt s w) (cutoff C) (Bad.tube l w v δ)) :
    Bad.Temp s.region.actual (tilt s w) H.val⁻¹ y := by
  intro e fut
  by_cases z : e = 0
  · simp [z]
  obtain ⟨r, v, pos, unit, fv, rfl⟩ := via_unit (h.temporal s y) fut z
  rw [map_smul, norm_smul, Real.norm_of_nonneg pos.le, mul_left_comm, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h.temporal_unit hy.1 hy.2 _ unit fv) pos.le

end Segment
end

section
variable {w : ℋ ℝ}

lemma tilt_drift {k : ℕ∞} {c : ℋ ℝ} {y : ℋ (X 4)}
    (drift : ordinary.Drift k (postX s) y (fun _ => c) 1)
    (cost : Ev (1 ≤ c)) :
    ordinary.Drift k (tilt s w) y (fun _ => c) 1 := by
  unfold tilt tilted
  simp only [mul_sub]
  apply drift.add
  refine Gauge.Drift.sub ?_ (.const _)
  let p : X 4 →L[ℝ] ℝ := .proj 0
  refine Gauge.Drift.of_linear (widthX^2 • p) ?_
  intro i
  simp only [smul_apply, smul_eq_mul]
  dominance only [width_mag, cost, show 0 < υX from Epoch.tiny_pos _]

variable [Air] [Ladder]

lemma post_drift (y : ℋ (X 4)) :
    ordinary.Drift ⊤ (postX s) y (fun _ => H.val ^ (1e-8 : ℝ)) 1 := by
  have reg := (Air.markers.post s).lower (Nat.zero_le _)
  refine ⟨reg.uc y trivial, fun W ne _ _ => ?_⟩
  simp only [List.map_const', List.prod_replicate, one_mul]
  conv => rhs; ext; rw [← Real.rpow_mul_natCast H.pos.le]
  have jet := (reg.jet W).all_val y
  have len : 0 < (W.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr ne
  simp only [Nat.sub_zero, zero_add, max_eq_left (show 0 ≤ 11 * υX by price only)] at jet
  dominance +defeq only [jet, len]

lemma tilt_good {l : ℋ Ruling} {u v δ : ℋ ℝ}
    (e : Ev (Segment s C D δ l u w v)) :
    Bad.Tilt l w v δ (tilt s w) := by
  have one : 1 ≤ D := by obtain ⟨_, h⟩ := e.exists; exact h.arc_const
  refine ⟨e.mono Segment.smooth, ?_, fun y _ => tilt_drift (post_drift y)
    (Ev.all (Real.one_le_rpow H.one_lt.le (by norm_num))),
    D⁻¹, by positivity, e.mono Segment.forward⟩
  intro y hy
  have reg := Air.post s y (fun side => by evt [e, hy]; exact e.tail_inner side hy)
  have big : 100 ≤ preM := by price only
  exact tilt_drift (reg.drift.lower (by exact_mod_cast (by omega : 50 ≤ preM/2))) (Ev.all le_rfl)

end

/-! ## Opening corridors -/

variable {x : ℋ (X 4)}

lemma contact (h : ¬ Clear s x) :
    ∃ l : ℋ Ruling, ∃ t : ℋ ℝ, Ev (l ∈ s.region.rulings) ∧ Ev (t ∈ l.times) ∧
      Bad.Touch x (l.pt t) := by
  simp only [Clear, not_forall] at h
  obtain ⟨l, hl, t, ht, gap⟩ := h
  exact ⟨l, t, hl, ht, Scale.not_lo_iff.mp gap⟩

omit [Epoch] in
lemma within {δ : ℋ ℝ} (room : Bad.Room δ) {y : ℋ (X 4)} (near : Bad.Touch x y) :
    Ev (dist x y ≤ δ) := by
  obtain ⟨b, neg, d⟩ := near
  vdom [d, room.1, room.2, neg]

omit [Epoch] in
lemma in_tube {l : ℋ Ruling} {u v δ : ℋ ℝ} (room : Bad.Room δ) (h : Bad.Hits l u v x) :
    Ev (x ∈ Bad.tube l u v δ) := by
  obtain ⟨t, ht, near⟩ := h
  evt [ht, within room near] with ht d
  exact ⟨t, ht, d⟩

variable [Ladder] [Air]

lemma accurate {T : ℋ (Set (X 4))} (h : Ev (T ⊆ vacZoneX s)) :
    Bad.Accurate s.region T := by
  intro x hx
  have ok : Ev (x ∈ vacZoneX s) := by evt [h, hx]; exact h hx
  have price : -(vacX : ℝ) ≤ -(Epoch.num 800000 : ℝ) := by price only
  exact ⟨((Air.vacuum s).1.bd.of_val x ok).mono price, ((Air.vacuum s).2.bd.of_val x ok).mono price⟩

lemma route {l : ℋ Ruling} {u v w δ : ℋ ℝ} (room : Bad.Room δ)
    (e : Ev (Segment s C D δ l u w v)) :
    Bad.Route s.region l (target s) (support s) u v δ := by
  refine ⟨room, e.mono Segment.times, e.mono Segment.safe, e.mono (fun h => h.closed),
    w, e.mono Segment.order, ?_, ?_⟩
  · -- cylinder through switch
    refine ⟨Bad.cyl, w+2, .inl (Ev.all rfl), ?_, ?_, .inl (Ev.all rfl), ?_⟩
    · intro y hit _
      evt [in_tube room hit, e] with hy h
      obtain ⟨t, ht, d⟩ := hy
      unfold Bad.cyl
      vprice +defeq [dist_time.trans d, ht.2, h.radius_unit, H.one_lt]
    · exact e.mono fun h => h.stable (fun _ hy => h.gate_tube (h.first hy.1))
    · exact fun _ => accurate (e.mono fun h _ hy => h.vac_head hy.1)
  · -- tilt through final crossing
    have exterior : s.region ≠ .interior := by cases s <;> nofun
    refine ⟨tilt s w, cutoff C, .inr ⟨exterior, tilt_good e⟩, ?_, ?_,
      .inr (e.mono Segment.spacelike), fun _ => accurate (e.mono Segment.vac_tail)⟩
    · intro y hit hx
      unfold target at hx
      evt [in_tube room hit, hx, e] with hy hx h
      exact h.before hy hx
    · exact e.mono fun h => h.stable (fun _ hy => h.gate_tube (h.second hy.1))

theorem opens [Routes] (hx : Base s x) (h : ¬ Clear s x) :
    ∃ (l : ℋ Ruling) (u v δ : ℋ ℝ), Corridor s x l u v δ := by
  obtain ⟨l, t, r, ht, near⟩ := contact h
  obtain ⟨C, D, δ, room, set⟩ := setting s
  have prep : Ev (∃ u w v, t ∈ Icc u v ∧ Segment s C D δ l u w v) := by
    evt [set, r, ht, hx.zone, within room near] with m r ht hx d
    exact m.segment r ht hx d
  simp only [Ev.exists_iff, Ev.and_iff] at prep
  obtain ⟨u, w, v, time, e⟩ := prep
  refine ⟨l, u, v, δ, r, ?_, route room e, ?_, e.mono Segment.gate_tube, ?_⟩
  · have radius : Ev (H.val⁻¹ + dist x (l.pt t) ≤ δ) := by
      obtain ⟨b, neg, d⟩ := near
      vdom [d, neg, room.1, room.2, a_pos]
    evt [radius, time]
    intro y hy
    exact ⟨t, time, (dist_triangle y x _).trans ((add_le_add hy le_rfl).trans radius)⟩
  · intro y hy
    have le : Ev (|y 0 - x 0| ≤ D+2) := by
      evt [within room near, time, e, hy] with d ht h hy
      exact h.duration ⟨_, ht, d⟩ hy
    vdom [le, hx.time, a_pos]
  · intro y hy target_point bad
    constructor
    · unfold target at target_point
      evt [e, hy, target_point]
      exact e.time hy target_point
    obtain ⟨k, z, r, hz, near⟩ := contact bad
    have le : Ev (dist y (l.pt (y 0)) ≤ (1+D) * dist y (k.pt z)) := by
      evt [e, hy, r, hz, within room near] with h hy r hz d
      exact h.same hy r hz d
    obtain ⟨b, neg, d⟩ := near
    exact ⟨b, neg, by vdom [le, d]⟩

/-! ## Release -/

theorem input_bound {f : ℋ TenF} (h : Patch s (coin 0) f x) :
    Bad.Bound .red (support s) 0 (coin 0) (coin 0) f := by
  refine ⟨h.bill.smooth, ?_, h.bill.band⟩
  obtain ⟨_, _, m⟩ := map_exists
  evt [m, h.bill.starts] with m start
  apply closure_minimal _ m.closed
  intro y ne
  exact le_of_not_gt (fun lt => ne (start y lt))

omit [Ladder] [Air] in
theorem Corridor.kept {l : ℋ Ruling} {u v δ : ℋ ℝ} (C : Corridor s x l u v δ) {g : ℋ TenF} {b c : ℝ}
    (h : Bad.Bound .red (support s ∩ Bad.tube l u v δ) 0 b c g)
    (hb : b ≤ coin 10) (hc : c ≤ coin 10) :
    Charge (LocalHit s) (coin 10) (coin 10) g := by
  refine ⟨h.smooth, h.band.mono le_rfl hb hc, fun y hy => ?_⟩
  have site := (hy.and h.supp).mono fun k => k.2 (subset_tsupport _ k.1)
  refine ⟨⟨site.mono And.left, C.time _ (site.mono And.right)⟩, ?_⟩
  evt [C.gate, site] with gate here
  exact (tail_le (gate here.2).1).trans (by norm_num)

theorem clear_line [Routes] (s : Side) : RulingStep s := by
  intro f x p hx
  obtain ⟨l, u, v, δ, C⟩ := opens p.toBase hx
  obtain ⟨g, hg, hPg, eqn⟩ := Routes.release _ _ _ _ _ _ _ C.ruling C.route
    .red 0 (coin 0) (coin 0) (by price only) f (input_bound p)
  have fee1 : coin 0 + Bad.rate * a ≤ coin 10 := by unfold Bad.rate; price only
  have fee2 : coin 0 + Bad.rate * (coin 0 + ((0:ℕ) + 1 : ℝ) * a) ≤ coin 10 := by
    unfold Bad.rate; price only
  have keep := Corridor.kept C hPg fee1 fee2
  refine ⟨g, C.kept hg fee1 fee2, keep.basic, ?_⟩
  intro y h gap
  by_contra bad
  change Ev (Bad.op s.region .red g y ≠ f y) at gap
  have ty : Ev (y ∈ Bad.tube l u v δ) := by
    evt [p.small, C.ball, hPg.supp, gap] with small ball supp diff
    by_cases hf : f y = 0
    · exact (supp (subset_tsupport _ (diff.trans_eq hf))).2
    · exact ball (small y hf)
  obtain ⟨t, touch⟩ := C.captures y ty h bad
  exact (Ev.not_iff.mp gap) (eqn y t touch h)

end

public theorem ruling : Usually (∀ s, RulingStep s) := by
  refine (Routes.usually.and (Air.usually.and ladder)).mono ?_
  rintro _ ⟨_, _, _⟩
  exact clear_line

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.XBand
