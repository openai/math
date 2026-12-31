module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondAirAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondAirConn
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Hearing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPinnedPristine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WorldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTubeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenueAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasSub
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalNormal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicShoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Change
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondFlightAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Face
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job.SecondLineupAPI
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Geometry of the node exclusion [V M4]

Ray geometry entirely at the base station. Includes:

* `flee`: a ray from inside crosses to exterior or hits axis, giving
  a `Safe` escape arc if it misses bad nodes before crossing.
* `dense`: clean times along such arcs (starting clean).
* `after_node`: defense gives safety of every direction right behind a node.
* `behind`: a point there not clean starts a `Lane` (outgoing arc of the node's
  own beam).
* `angles`: a ray from a lane point enjoys backward separation unless
  tangent to the lane (then it's safely escaping).

Names like `after_node` above are under `Geo`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank

set_option autoImplicit false

@[expose] public section

noncomputable section

open Focus Aug Set Filter Topology Ray Pinned.Track Cyl

section
open StableAttractors.ST Atlas

/-- A causal interval strictly after its null stem has no width. -/
lemma needle {G : GField} (hg : GoodSide 2 .inner G) {p a b x y : X 4}
    (hb : (spacetime G).Interior b) (hn : ¬ Ch G p b)
    (hne : p ≠ a) (hpa : (spacetime G).Le p a)
    (hax : (spacetime G).Le a x) (hxb : (spacetime G).Le x b)
    (hay : (spacetime G).Le a y) (hyb : (spacetime G).Le y b)
    (he : x 0 = y 0) : x = y := by
  let S := spacetime G
  let W := {z | S.Interior z}
  let R := S.sub W
  have l : (1 : ℕ∞) ≤ 2 := by decide
  have g := hg.regular.good
  have g₁ := hg.regular.of_le l
  have ho : RelOpen S.pts W := ⟨fun _ hz => hz.1, fun _ hz => Interior.eventually hz g⟩
  have r : R.Regular 2 := hg.regular.sub ((g.sub_rel ho).thickSub g)
  have o : R.Open := (open_sub_iff g).2 fun _ hz => ⟨hz.2, ho.2 _ hz.2⟩
  have hbase := hg.base_inner l
  have past {z u} (h : S.Le z u) (hu : u ∈ W) : z ∈ W := by
    apply hbase.interior z h.left
    intro hz
    have face := hbase.face z hz
    obtain rfl := face.minimal g₁.rev ((rev_le g₁).2 h)
    exact face.not_interior g₁.rev hu
  have cv : S.CausalConvex W := fun _ _ _ _ hu _ h => past h hu
  have sub {z u} := sub_le (p := z) (q := u) g₁ (r.of_le l)
  have lift {z u} (h : S.Le z u) (hub : S.Le u b) : R.Le z u :=
    sub.mpr (cv.leIn (past (h.trans hub) hb) (past hub hb) h)
  have no {z} (hz : S.Le z b) : ¬ R.Lt p z := fun h =>
    hn (((ch_iff g₁).2 (sub_lt.mp h).lt).trans_le hg l hz)
  have hab := hax.trans hxb
  have le := lift hpa hab
  obtain ⟨v, hv, ht, ht'⟩ := le.exists_light r o (no hab) hne
  have ext {z} (haz : S.Le a z) (hzb : S.Le z b) :=
    shoot_continue r o hv ht zero_lt_one
      (show R.Le (R.exp p v) z from ht'.symm ▸ lift haz hzb) (no hzb)
  obtain ⟨s, hs, -, rfl⟩ := ext hax hxb
  obtain ⟨t, ht, -, rfl⟩ := ext hay hyb
  have cau := r.shoot_causal le.left ⟨hv.1.le, hv.2.le⟩
  by_contra hne
  rcases le_total s t with h|h
  · exact (strict_spacetime g₁
      (sub.mp (cau.le h (ordConnected_times.out hs ht))).le hne).ne he
  · exact (strict_spacetime g₁
      (sub.mp (cau.le h (ordConnected_times.out ht hs))).le (Ne.symm hne)).ne he.symm

end

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  {K : Scale} {p : ℋ (Play c)} [c.Ready]

/-- Open-ended ray escapes to the exterior, or ends at an axis
crossing. Required to miss nodes only in the indicated set. -/
def Safe (j : Job c) (K₀ : Set (X 4)) (a : ℝ) (z : Phase 3) : Prop :=
  ∃ b > a, Flows j.G 0 a b z ∧
    (∀ t ∈ Ico a b, j.root.land a z t ∈ interior j.arena \ (j.nodes ∩ K₀)) ∧
    (0 < j.root.airGap (j.root.land a z b) ∨
      (flow j.G 0 a b z).1 = j.D.o ∧
      ∀ σ : ℝ, σ ≠ 0 → (path j.G σ a z b).2 0 ≠ 0)

namespace Geo

/-! ### Basic geometry -/

open Veil
variable (g : World v K p) {x : X 4} {a b t : ℝ} {z : Phase 3}
include g

-- Common hypotheses include readiness throughout.

set_option linter.unusedSectionVars false

lemma good : j.root.Good := g.deck.good

lemma charts : j.root.orbit.Charts (mid c) := (good g).solves.charts
lemma center : j.D.o = focus := g.deck.nest.sturdy.choose_spec.center

lemma nest (hl : j.root.airGap x ≤ 0) (hx : x ∈ j.D.punct) :
    x ∈ interior j.arena :=
  g.deck.air_interior hl hx

lemma nongap (hl : j.root.airGap x < 0) : x ∈ interior j.arena :=
  g.deck.air_inside hl

lemma mark (t) : event t (j.root.mark.orbit.p t) =
    j.root.orbit.phi (X.cons t focus) :=
  (good g).mark_ray t

/-- Coming to axis from strictly inside implies transverse to the axis generator. -/
lemma axis_cross (hi : j.root.airGap (event a z) < 0) (hf : Flows j.G 0 a b z)
    (ho : (flow j.G 0 a b z).1 = j.D.o) (σ : ℝ) (hs : σ ≠ 0) :
    (path j.G σ a z b).2 0 ≠ 0 := by
  have off : z.1 ≠ focus := by
    simpa [event] using Station.clear_nonfocus ((good g).clear_inside hi)
  exact mul_ne_zero hs (Station.Face.pole (good g) hf off (ho.trans (center g)))

/-! ### Nodes and nominal flights -/

variable {i : j.Id}

lemma sight (i : j.Id) : j.root.Sight (j.nominal i) := g.guard.lineup.sight i

lemma vertex_gap (i : j.Id) : j.root.airGap (j.vertex i) < 0 := (sight g i).inside

omit g [c.Ready] in
lemma node (hx : x ∈ j.nodes) : ∃ i n, x = j.echo n (j.vertex i) := by
  obtain ⟨i, n, t, h, ht⟩ := hx
  obtain rfl := sub_eq_zero.mp (abs_nonpos_iff.mp ht)
  exact ⟨i, n, by rw [Job.vertex, ← h, j.echo_echo_neg]⟩

lemma echo_gap (n : ℤ) : j.root.airGap (j.echo n x) = j.root.airGap x :=
  (good g).airGap_periodic.int_mul n x

lemma node_gap (hx : x ∈ j.nodes) : j.root.airGap x < 0 := by
  obtain ⟨i, n, rfl⟩ := node hx
  rw [echo_gap g]
  exact vertex_gap g i

lemma width : 0 ≤ 32*j.w := mul_nonneg (by norm_num) g.guard.pos.le
lemma closed : IsClosed j.nodes := g.guard.vertices_closed g.deck (width g)

lemma post (h : j.root.Pilot a z)
    (hseg : Segment j.root.glass a t z (tube 1)) (ht : j.root.airTime a z < t) :
    0 < j.root.airGap (j.root.land a z t) := by
  exact lt_of_not_ge (fun hn => ht.not_ge ((h.land_le (good g) hseg).mp hn))

lemma over (h : j.root.Pilot a z)
    (hx : (flow j.root.glass 0 a (j.root.airTime a z) z).1 ≠ j.D.o) :
    ∀ᶠ t in 𝓝 (j.root.airTime a z),
      Segment j.root.glass a t z (interior (tube 1) ∩ interior j.arena) := by
  have s := good g
  have seg := h.segment s le_rfl
  have both : Segment j.root.glass a (j.root.airTime a z) z (interior (tube 1) ∩ interior j.arena) := by
    refine ⟨seg.flows, fun u hu => ⟨seg.stays u hu, ?_⟩⟩
    rw [uIcc_of_le (h.time_gt s).le] at hu
    rcases hu.2.eq_or_lt with rfl|l
    · exact nest g ((h.land_eq s (seg.subset interior_subset)).2 rfl).le
        (by simpa [Wedge.Drum.punct, event] using hx)
    · exact nongap g (h.advance s l).inside
  exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
    (both.eventually (isOpen_interior.inter isOpen_interior))

/-- For a ray starting strictly inside, only need to avoid excluded nodes
until crossing. -/
lemma flee (h : j.root.Pilot a z) {U : Set (X 4)}
    (hn : ∀ t ∈ Ico a (j.root.airTime a z), j.root.land a z t ∉ j.nodes ∩ U) :
    Safe j U a z := by
  have s := good g
  have hb := h.time_gt s
  by_cases hx : (flow j.root.glass 0 a (j.root.airTime a z) z).1 = j.D.o
  · have f := (h.segment s le_rfl).flows
    refine ⟨_, hb, f, fun t ht => ⟨nongap g (h.advance s ht.2).inside, hn t ht⟩,
      Or.inr ⟨hx, axis_cross g h.inside f hx⟩⟩
  · obtain ⟨t, ht, seg⟩ :=
      (frequently_gt_nhds (j.root.airTime a z) |>.and_eventually (over g h hx)).exists
    have seg' := seg.subset (inter_subset_left.trans interior_subset)
    refine ⟨t, hb.trans ht, seg.flows, fun u hu => ?_, Or.inl (post g h seg' ht)⟩
    have hi := mem_uIcc_of_le hu.1 hu.2.le
    exact ⟨(seg.stays u hi).2, fun hm => hn u ⟨hu.1, (h.land_lt s
      (seg'.mono hi)).1 (node_gap g hm.1)⟩ hm⟩

lemma safe (hz : z.2 ≠ 0)
    (hx : j.root.airGap (event a z) < 0) {U : Set (X 4)}
    (hU : Disjoint j.nodes U) : Safe j U a z :=
  flee g ⟨hz, hx⟩ fun _ _ h => disjoint_left.mp hU h.1 h.2

/-- Primary beam. -/
abbrev line (j : Job c) (i : j.Id) := (j.beam i).tube j.G 0
abbrev aim (j : Job c) (i : j.Id) := j.root.aim (j.nominal i)
abbrev arc (j : Job c) (i : j.Id) := j.root.land (j.tv i) (aim j i)

lemma vertex_line (i : j.Id) : j.vertex i ∈ line j i :=
  (g.guard.beam_of (width g) i).pos_mem (by simp [Job.tv])

lemma fire (i : j.Id) (t) : arc j i t = (j.beam i).a.fire j.G (j.beam i).o t :=
  j.port_hit i (g.guard.beam i).center t

lemma arc_eq (h : x ∈ line j i) : arc j i (x 0) = x := by
  obtain ⟨_, y, ⟨_, hy⟩, he⟩ := h
  obtain rfl := dist_le_zero.mp hy
  rw [fire g]
  exact he

lemma on_arc (ht : t ≤ (j.beam i).hi) : arc j i t ∈ line j i := by
  rw [fire g]
  exact Beam.fire_mem ((g.guard.beam i).center.center le_rfl) ht

lemma flight (ht : t ≤ (j.beam i).hi) :
    Flows j.root.glass 0 (j.tv i) t (aim j i) :=
  (g.guard.segment g.deck ((g.guard.beam i).center.center (width g)) ht).flows

lemma aim_eq (i : j.Id) : event (j.tv i) (aim j i) = j.vertex i := by
  have h := arc_eq g (vertex_line g i)
  unfold arc Station.land at h
  rwa [show j.vertex i 0 = j.tv i from rfl, flow_self] at h

lemma pilot (i : j.Id) : j.root.Pilot (j.tv i) (aim j i) :=
  ⟨(flight g le_rfl).start.snd_ne, by rw [aim_eq g]; exact vertex_gap g i⟩

lemma unique_near (h : x ∈ line j i) :
    ∀ᶠ y in 𝓝 x, ∀ k n, j.echo n y ∈ line j k → i = k ∧ n = 0 := by
  have hw := width g
  have hi := Beam.tube_mono hw h
  filter_upwards [g.guard.scene_local g.deck le_rfl (g.guard.avoids i hi)] with y hy k n hk
  exact g.guard.isolated i k n x (.inl hi) (hy k n (.inl (Beam.tube_mono hw hk)))

lemma line_near (h : x ∈ line j i) : ∀ᶠ y in 𝓝 x, y ∈ j.lines → y ∈ line j i := by
  filter_upwards [unique_near g h] with y hy hl
  obtain ⟨k, n, hn⟩ := hl
  obtain ⟨rfl, he⟩ := hy k _ hn
  rwa [he, Job.echo_zero] at hn

lemma node_near (h : x ∈ line j i) : ∀ᶠ y in 𝓝 x, y ∈ j.nodes → y = j.vertex i := by
  filter_upwards [unique_near g h] with y hy hn
  obtain ⟨k, n, rfl⟩ := node hn
  obtain ⟨rfl, he⟩ := hy k (-n) (by rw [Job.echo_neg_echo]; exact vertex_line g k)
  simp [show n = 0 from neg_eq_zero.mp he, Job.echo_zero]

omit g [c.Ready] in
lemma land_cont (hf : Flows j.root.glass 0 a t z) :
    Tendsto (j.root.land a z) (𝓝 t) (𝓝 (j.root.land a z t)) :=
  hf.event_deriv.continuousAt

omit g [c.Ready] in
/-- Rays meeting non-isolatedly coincide in direction. -/
lemma collision {w : Phase 3} (hf : Flows j.root.glass 0 a t z)
    (hg : Flows j.root.glass 0 b t w) (he : j.root.land a z t = j.root.land b w t)
    (h : ∃ᶠ s in 𝓝[≠] t, j.root.land a z s = j.root.land b w s) :
    ∃ r > 0, flow j.root.glass 0 b t w = dil r (flow j.root.glass 0 a t z) := by
  have hv := sub_eq_zero.mp ((hf.event_deriv.sub hg.event_deriv).deriv.symm.trans
    (deriv_zero_of_frequently_const (c := 0) (h.mono fun _ h => sub_eq_zero.mpr h)))
  apply Station.Face.axis_prop hf.good hg.good he.symm
  rw [hv, event, Ray.momentum, cov, X.dot_cons, mul_one]
  change - Ray.H _ _ _ _ + taut _ _ = 0
  rw [hg.good.taut_rhs, neg_add_cancel]

lemma isolated (hf : Flows j.root.glass 0 a t z) (ht : a ≤ t)
    (hx : event a z ∉ j.lines) (h : j.root.land a z t ∈ line j i) :
    ∀ᶠ s in 𝓝[≠] t, j.root.land a z s ∉ j.lines := by
  have hf' := flight g (show t ≤ _ from h.1)
  by_contra! ho
  obtain ⟨r, hr, hh⟩ := collision hf' hf (arc_eq g h) (by
    have he := (land_cont hf).eventually (line_near g h)
    exact (ho.and_eventually (he.filter_mono nhdsWithin_le_nhds)).mono
      fun _ hu => arc_eq g (hu.2 hu.1))
  -- Run backwards together; the launch wasn't clean after all.
  have ha := ht.trans h.1
  have f := flight g ha
  have eq := hf.flow_symm
  rw [hh, (hf'.change f).flow_dil hr, hf'.flow_change f] at eq
  apply hx
  rw [← eq]
  exact Job.tube_tubes (on_arc g ha)

omit g [c.Ready] in
lemma plus (j : Job c) (n : ℤ) (a) (z) :
    event (a+n*j.root.L) z = j.echo n (event a z) := by
  simp only [event, Job.echo, ← X.cons_add, add_zero]

lemma land_echo (n : ℤ) :
    j.root.land (a+n*j.root.L) z (t+n*j.root.L) = j.echo n (j.root.land a z t) := by
  rw [Station.land, ((good g).glass_periodic.int_mul n).flow, plus]
  rfl

/-- If we launch clean, clean times lose only isolated points along the flight
as long as we stay in the interior of the arena. -/
lemma dense (ht : a ≤ t) (hf : Flows j.root.glass 0 a t z)
    (hx : event a z ∈ clean j) (hy : j.root.land a z t ∈ interior j.arena) :
    ∀ᶠ u in 𝓝[≠] t, j.root.land a z u ∈ clean j := by
  have near := (land_cont hf).mono_left (show 𝓝[≠] t ≤ _ from nhdsWithin_le_nhds)
  by_cases h : j.root.land a z t ∈ j.lines
  swap
  · exact near.eventually (g.clean_open.eventually_mem ⟨hy, h⟩)
  obtain ⟨i, m, hm⟩ := h
  let n := -m
  let d := n*j.root.L
  have ev := isolated g (i := i)
    ((flows_periodic ((good g).glass_periodic.int_mul n)).mpr hf)
    (add_le_add_left ht d) (by rw [plus, Job.echo_tubes]; exact hx.2)
    (by rw [land_echo g]; exact hm)
  have shift : Tendsto (·+d) (𝓝[≠] t) (𝓝[≠] (t+d)) :=
    (Homeomorph.addRight d).map_punctured_nhds_eq t |>.le
  filter_upwards [near.eventually (isOpen_interior.eventually_mem hy), shift.eventually ev]
    with u hu he
  rw [land_echo g, Job.echo_tubes] at he
  exact ⟨hu, he⟩

/-! ### Defense -/

lemma miss (he : event (j.tv i) z = j.vertex i)
    (ht : j.tv i < t) (hs : Segment j.root.glass (j.tv i) t z (tube 1)) :
    j.root.land (j.tv i) z t ∉ j.nodes := by
  intro hn
  obtain ⟨k, n, hh⟩ := node hn
  have s := good g
  have h₀ := (s.event_euler _ z).trans (congrArg j.root.orbit.phi he)
  have h₁ := (s.euler_land hs).symm.trans (congrArg j.root.orbit.phi hh)
  exact g.guard.defensible.no_link i k n h₀ ht (s.euler_segment.mpr hs)
    (h₁.trans ((charts g).phi_shift n _))

lemma avoid_open (i : j.Id) :
    IsOpen ((j.nodes \ {j.vertex i})ᶜ) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  by_cases he : x = j.vertex i
  · subst x
    filter_upwards [node_near g (vertex_line g i)] with y hy hy'
    exact hy'.2 (hy hy'.1)
  · have h : x ∈ j.nodesᶜ := fun hn => hx ⟨hn, he⟩
    filter_upwards [(closed g).isOpen_compl.eventually_mem h] with y hy hy'
    exact hy hy'.1

def Watch (j : Job c) (i : j.Id) (a : ℝ) (z : Phase 3) : Prop :=
  Segment j.root.glass a (j.root.airTime a z) z (j.nodes \ {j.vertex i})ᶜ

lemma watch_open (hz : z.2 ≠ 0) (he : event (j.tv i) z = j.vertex i) :
    ∀ᶠ r in 𝓝 (j.tv i, z), Watch j i r.1 r.2 := by
  have h : j.root.Pilot (j.tv i) z := ⟨hz, he.symm ▸ vertex_gap g i⟩
  have s := good g
  have hs := (h.segment s le_rfl).subset interior_subset
  have hold : Watch j i (j.tv i) z := by
    refine ⟨hs.flows, fun u hu hn => ?_⟩
    have hu' := (uIcc_of_le (h.time_gt s).le ▸ hu : u ∈ Icc _ _)
    rcases hu'.1.eq_or_lt with rfl|l
    · exact hn.2 (by rw [flow_self, he]; rfl)
    · exact miss g he l (hs.mono hu) hn.1
  exact ((continuous_fst.tendsto _).prodMk_nhds
    ((h.time_reg s).continuousAt.tendsto.prodMk_nhds (continuous_snd.tendsto _))).eventually
    (Segment.eventually hold (avoid_open g i))

omit g [c.Ready] in
lemma all_directions {P : ℝ → Phase 3 → Prop} {x : X 4}
    (h : ∀ z : Phase 3, z.2 ≠ 0 → event (x 0) z = x → ∀ᶠ r in 𝓝 (x 0, z), P r.1 r.2) :
    ∀ᶠ y in 𝓝 x, ∀ m ∈ shell 3, P (y 0) (y.tail, m) := by
  apply (isCompact_shell 3).eventually_forall_of_forall_eventually
  intro m hm
  have c : Continuous (fun r : X 4 × X 3 => (r.1 0, r.1.tail, r.2)) := by fun_prop
  have ne := freq_pos.mp ((show Ray.freq (x.tail, m) = 1 from hm).symm ▸ one_pos)
  exact (c.tendsto (x, m)).eventually (h _ ne (X.cons_tail x))

/-- Shortly after the vertex every direction is safe. -/
lemma after_node (i : j.Id) :
    ∀ᶠ x in 𝓝 (j.vertex i), j.tv i < x 0 →
      ∀ m ∈ shell 3, ∀ U, Safe j U (x 0) (x.tail, m) := by
  have ev := all_directions (P := Watch j i) (x := j.vertex i) (fun _ => watch_open g)
  filter_upwards [ev, (good g).airGap_open.eventually_mem (vertex_gap g i)]
    with x hx hl hlt m hm U
  have seg : Segment .. := hx m hm
  refine flee g ⟨seg.flows.start.snd_ne, by simpa [event]⟩ fun t ht hn => ?_
  exact seg.stays t (mem_uIcc_of_le ht.1 ht.2.le)
    ⟨hn.1, fun he => (hlt.trans_le ht.1).ne' (congrArg (fun x : X 4 => x 0) he)⟩

end Geo

open Geo in
/-- A short node-free exit arc of a beam.
`edge`: entire causal interval lies on the arc. `alone`: no other line nearby. -/
structure Lane (j : Job c) (i : j.Id) (a b : ℝ) : Prop where
  start : a < b
  short : b < a + j.root.L
  flight (t) : t ∈ Icc a b → Flows j.root.glass 0 (j.tv i) t (aim j i)
  route (t) : t ∈ Icc a b → arc j i t ∈ interior j.arena \ j.nodes
  causal : (spacetime j.G).Causal (arc j i) (Icc a b)
  exterior : 0 < j.root.airGap (arc j i b)
  edge (x : X 4) :
    (spacetime j.G).Le (arc j i a) x →
    (spacetime j.G).Le x (arc j i b) →
    x = arc j i (x 0)
  alone (t) : t ∈ Icc a b →
    ∀ᶠ x in 𝓝 (arc j i t), x ∈ j.lines → x = arc j i (x 0)

namespace Geo
variable (g : World v K p) {x : X 4} {a b t : ℝ} {z : Phase 3}
include g

lemma tube_arena : interior j.arena ⊆ interior (tube 1) :=
  interior_mono fun _ hx => g.valid.small hx.1

lemma core (hx : x ∈ interior j.arena) :
    (spacetime (j.root.G .inner)).Interior (j.root.orbit.phi x) := by
  have c := charts g
  apply Atlas.interior_euclid.mpr
  change x ∈ c.homeo ⁻¹' interior (tube 1)
  rw [Homeomorph.preimage_interior]
  exact interior_mono (fun _ h => (c.phi_tube (R := 1) (by norm_num)).mpr h) (tube_arena g hx)

lemma thread {d} (e : ℝ → X 4) (time : ∀ t, e t 0 = t)
    (hc : (spacetime j.G).Causal e (Icc d b)) (hb : e b ∈ interior j.arena)
    (hn : ¬ Ch (j.root.G .inner) (j.root.orbit.phi (e d)) (j.root.orbit.phi (e b)))
    (ha : d < a)
    (hl : (spacetime j.G).Le (e a) x) (hr : (spacetime j.G).Le x (e b)) :
    x = e (x 0) := by
  have l : a ≤ x 0 := by simpa [time] using time_spacetime g.reg hl
  have r : x 0 ≤ b := by simpa [time] using time_spacetime g.reg hr
  have ne : j.root.orbit.phi (e d) ≠ j.root.orbit.phi (e a) := fun h =>
    ha.ne (by simpa [time] using congrArg (fun x : X 4 => x 0) h)
  apply (charts g).homeo.injective
  change j.root.orbit.phi _ = j.root.orbit.phi _
  exact needle (good g).sideTwo (core g hb) hn ne
    (g.toLab (hc.le ha.le (Icc_subset_Icc le_rfl (l.trans r))))
    (g.toLab hl) (g.toLab hr)
    (g.toLab (hc.le l (Icc_subset_Icc ha.le r)))
    (g.toLab (hc.le r (Icc_subset_Icc (ha.le.trans l) le_rfl)))
    (by simp [time])

/-- Right after the vertex: clean or starting a lane. -/
lemma behind (i : j.Id) :
    ∀ᶠ x in 𝓝 (j.vertex i), j.tv i < x 0 →
      x ∈ clean j ∨ ∃ a b, arc j i a = x ∧ Lane j i a b := by
  have s := good g
  let d := j.tv i
  let z := aim j i
  let t := j.root.airTime d z
  have p := pilot g i
  have l : d < t := p.time_gt s
  have seg := p.segment s le_rfl
  have off : (flow j.root.glass 0 d t z).1 ≠ j.D.o := by
    rw [center g]
    have h := p.land_focus s (seg.subset interior_subset)
    simp only [Station.land, event, X.tail_cons] at h
    exact fun he => (sight g i).cross (h.mp he).2
  have db := g.guard.defensible
  have stop : t < j.root.L := db.stop i
  have end' : t < (j.beam i).hi := g.guard.reach_hi g.deck i
  obtain ⟨b, hn, ⟨ht, hs⟩, ⟨-, hb⟩, seg⟩ := ((db.protected_arc i).and
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT stop)).and
    ((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT end')).and
    ((over g p off).filter_mono nhdsWithin_le_nhds)))).exists
  have tube := seg.subset (inter_subset_left.trans interior_subset)
  have cau := causal_segment g.reg tube
  rw [uIcc_of_le (l.trans ht).le] at cau
  filter_upwards [line_near g (vertex_line g i),
    isOpen_interior.eventually_mem (nongap g (vertex_gap g i)),
    (continuous_apply 0).continuousAt.eventually (gt_mem_nhds (l.trans ht))]
    with x hx hi hab hda
  by_cases hl : x ∈ j.lines
  swap
  · exact .inl ⟨hi, hl⟩
  let a := x 0
  right
  refine ⟨a, b, arc_eq g (hx hl), hab,
    hs.trans (lt_add_of_pos_left _ ((db.start i).trans hda)),
    fun t ht => flight g (ht.2.trans hb.le), ?_,
    cau.mono (Icc_subset_Icc hda.le le_rfl), post g p tube ht, ?_, ?_⟩
  · intro u hu
    have du := hda.trans_le hu.1
    have mem := mem_uIcc_of_le du.le hu.2
    exact ⟨(seg.stays u mem).2, miss g (aim_eq g i) du (tube.mono mem)⟩
  · intro y
    refine thread g (arc j i) (fun _ => rfl) cau seg.mem.2 ?_ hda
    have start : arc j i (j.tv i) = j.vertex i := arc_eq g (vertex_line g i)
    rw [start]
    exact hn
  · intro u hu
    filter_upwards [line_near g (on_arc g (hu.2.trans hb.le))] with y hy hl
    exact (arc_eq g (hy hl)).symm

/-! ### Backward feet -/

variable {i : j.Id} (L : Lane j i a b)

omit g [c.Ready] in
lemma land_shift (hf : Flows j.root.glass 0 a t z) :
    Tendsto (fun r : ℝ × Phase 3 => j.root.land r.1 r.2 t) (𝓝 (a, z)) (𝓝 (j.root.land a z t)) := by
  have h := hf.reg.continuousAt.tendsto.comp ((continuous_fst.tendsto (a, z)).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto _)))
  -- Infer first; avoids expensive defeq during elaboration.
  have H := (event_reg t _).continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds h)
  exact H

lemma slope_safe (hs : Segment j.root.glass t b z (interior j.arena \ j.nodes))
    (ht : t < b) (he : 0 < j.root.airGap (j.root.land t z b)) :
    ∀ᶠ r in 𝓝 (t, z), ∀ U, Safe j U r.1 r.2 := by
  filter_upwards [(land_shift hs.flows).eventually ((good g).airGap_outer_open.eventually_mem he),
    (isOpen_lt continuous_fst continuous_const).eventually_mem ht,
    ((continuous_fst.tendsto _).prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (continuous_snd.tendsto _))).eventually
        (hs.eventually (isOpen_interior.sdiff (closed g)))] with r he' ht' hr U
  refine ⟨b, ht', hr.flows, fun u hu => ?_, Or.inl he'⟩
  have hs' := hr.stays u (mem_uIcc_of_le hu.1 hu.2.le)
  exact ⟨hs'.1, fun h => hs'.2 h.1⟩

lemma closed_le : IsClosed {p : X 4 × X 4 | (spacetime j.G).Le p.1 p.2} := by
  have h := (gh_spacetime g.reg).closed
  exact isClosed_of_closure_subset (fun _ hp =>
    h.2 ⟨hp, closure_minimal h.1 ((tube_closed 1).prod (tube_closed 1)) hp⟩)

include L

/-- Any direction here escapes or is transverse. In the latter alternative
we ensure that stepping this way a little backwards lands outside the future
of the launch (`edge`), persistently. -/
lemma angles
    {t : ℝ} (ht : t ∈ Ioo a b) {w : Phase 3} (hw : w.2 ≠ 0)
    (hx : event t w = arc j i t) :
    (∀ᶠ r in 𝓝 (t, w), ∀ K₀, Safe j K₀ r.1 r.2) ∨
    (Transverse j t w ∧
      ∀ᶠ s in 𝓝[<] t, ∀ᶠ r in 𝓝 (t, w),
        ¬ (spacetime j.G).Le (arc j i a) (j.root.land r.1 r.2 s)) := by
  have l := ht.1.le
  have r := ht.2.le
  have mem := L.route t ⟨l, r⟩
  have f := L.flight t ⟨l, r⟩
  have gw : Ray.Good j.root.glass 0 t w :=
    good_null.mpr ⟨by rw [hx]; exact f.good.metric, hw⟩
  have hs : j.root.land t w t = arc j i t := by
    rw [Station.land, flow_self, hx]
  by_cases hf : ∃ᶠ s in 𝓝[≠] t, arc j i s = j.root.land t w s
  · obtain ⟨q, hq, he⟩ := collision f gw.flows hs.symm hf
    rw [flow_self] at he
    subst w
    have fb := L.flight b ⟨L.start.le, le_rfl⟩
    left
    apply slope_safe g (Segment.to_dil ⟨f.change fb, ?_⟩ hq) ht.2
    · rw [Station.land, (f.change fb).flow_dil hq, f.flow_change fb]
      exact L.exterior
    · intro u hu
      rw [uIcc_of_le r] at hu
      have hu : u ∈ Icc a b := ⟨l.trans hu.1, hu.2⟩
      rw [f.flow_change (L.flight u hu)]
      exact L.route u hu
  right
  have hseg : Segment j.root.glass t t w (interior j.arena) :=
    Segment.self gw (by rw [hx]; exact mem.1)
  have ev : ∀ᶠ s in 𝓝[<] t,
      j.root.land t w s ∈ clean j ∧ ∀ᶠ r in 𝓝 (t, w),
        ¬ (spacetime j.G).Le (arc j i a) (j.root.land r.1 r.2 s) := by
    have alone := (land_cont gw.flows).eventually (hs.symm ▸ L.alone t ⟨l, r⟩)
    filter_upwards [(not_frequently.mp hf).filter_mono (nhdsLT_le_nhdsNE _),
      self_mem_nhdsWithin,
      alone.filter_mono nhdsWithin_le_nhds,
      ((tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)).eventually
        (hseg.eventually isOpen_interior)).filter_mono nhdsWithin_le_nhds]
      with s hne hs hal hs'
    refine ⟨⟨hs'.mem, fun hl => hne (hal hl).symm⟩, ?_⟩
    have le := le_segment_of_ge g.reg (show s < t from hs).le
      (hs'.subset ((tube_arena g).trans interior_subset))
    rw [hx] at le
    have hnot : ¬ (spacetime j.G).Le (arc j i a) (j.root.land t w s) := fun hl =>
      hne (L.edge _ hl (le.trans (L.causal.le r (Icc_subset_Icc l le_rfl)))).symm
    exact (tendsto_const_nhds.prodMk_nhds (land_shift hs'.flows)).eventually
      ((closed_le g).isOpen_compl.eventually_mem hnot)
  exact ⟨⟨by rw [hx]; exact mem, (ev.mono fun _ h => h.1).frequently⟩,
    ev.mono fun _ h => h.2⟩

end Geo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Flank
