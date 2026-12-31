module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicShoot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoEnd
import Mathlib.Topology.Order.LeftRight -- internal
import Mathlib.Algebra.Order.Group.Pointwise.Bounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import Mathlib.Analysis.Calculus.Deriv.Add -- internal
import Mathlib.Analysis.Calculus.Deriv.Mul -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTRepresentative -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicTransport

-- internal

/-!
# Endpoints of geodesics

If a nonstationary geodesic has a position limit, that end of the affine
parameter interval is finite and we can attach the endpoint
(`Geodesic.extend_top`). Applied on the maximal interval this means there
is already a final parameter, at a boundary hit (`Regular.ends_shoot_top`,
`Regular.shoot_top_boundary`). Also the other ends.

Strategy: take a chart of the limit point. On a sufficiently small
neighborhood, from any nonzero direction one can escape: there is a
trajectory long enough to leave the neighborhood (in the representative,
not necessarily in spacetime). Comparing with such a trajectory from a
late parameter proves finite length of the parameter interval **and** the
coordinate geodesic extension at that end. This pulls back through the
chart even in the presence of boundaries.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open Set Filter Topology

variable {S : ST} {x y : ℝ → S} {w w' : ℝ → X 4} {I : Set ℝ} {p : S}
  {v : X 4} {s t a : ℝ}

-- begin internal

open Atlas Mat Function

variable {G : X 4 → Mat 4} {q : X 4}

/-- The forward coordinate trajectory can be continued long enough to
obtain a point outside set U. -/
private def Escape (G : X 4 → Mat 4) (U : Set (X 4)) (r : ℝ) (z d : X 4) : Prop :=
  ∃ T ≥ r, ∃ y u, Coord.Geodesic G y u (Icc r T) ∧ y r = z ∧ u r = d ∧ y T ∉ U

private lemma escape_local (hg : MetricAt 2 G q) (hv : v ≠ 0) :
    ∀ᶠ a in 𝓝 ((0, q), v), Escape G (Metric.ball q a.1.1) 0 a.1.2 a.2 := by
  let F := fun _ : ℝ => Coord.spray G
  have r : CAt 1 (Coord.spray G) (q, v) := Coord.spray_reg hg
  have i : CAt 1 (uncurry F) (0, q, v) :=
    ContDiffAt.comp (f := Prod.snd) ((0 : ℝ), q, v) r contDiffAt_snd
  have f := (Ode.regular_of_contDiffAt i (by simp)).flows
  have hd := f.hasDerivAt
  rw [Ode.flow_self] at hd
  have d : HasDerivAt (fun t => (Ode.flow F 0 t (q, v)).1) v 0 :=
    (ContinuousLinearMap.fst ℝ (X 4) (X 4)).hasFDerivAt.comp_hasDerivAt _ hd
  have good : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Ode.Flows F 0 δ (q, v) :=
    mem_nhdsWithin_of_mem_nhds (Ode.isOpen_flows.mem_nhds f)
  obtain ⟨δ, fd, hδ, hne⟩ := (good.and ((eventually_mem_nhdsWithin).and
    ((d.eventually_ne (c := q) hv).filter_mono (nhdsGT_le_nhdsNE _)))).exists
  change 0 < δ at hδ
  -- By continuity this exit also works at nearby data and for small radii.
  let pt := (((0 : ℝ), q), v)
  have j : ContinuousAt (fun a => ((0 : ℝ), δ, a.1.2, a.2)) pt := by fun_prop
  have m : ContinuousAt (fun a => a.1.1) pt := by fun_prop
  have k := (fd.continuousAt.fst.tendsto.comp j).dist (tendsto_const_nhds (x := q))
  filter_upwards [j.tendsto.eventually fd.eventually, m.tendsto.eventually_lt k (dist_pos.mpr hne)]
    with ⟨⟨_, z⟩, w⟩ flow exit
  refine ⟨δ, hδ.le, fun t => (Ode.flow F 0 t (z, w)).1, fun t => (Ode.flow F 0 t (z, w)).2,
    ?_, by simp, by simp, exit.not_gt⟩
  rw [← uIcc_of_le hδ.le]
  exact Coord.geodesic_iff.mpr (fun t ht => (flow.sol t ht).2)

private def Zone (G : X 4 → Mat 4) (U : Set (X 4)) : Prop :=
  ∀ z ∈ U, ∀ d, d ≠ 0 → ∀ r, Escape G U r z d

private lemma escape (hg : MetricAt 2 G q) : ∃ U ∈ 𝓝 q, Zone G U := by
  -- Uniform neighborhood for unit initial velocities by compactness.
  have near : ∀ᶠ a in 𝓝 (0, q), ∀ b ∈ Metric.sphere 0 1,
      Escape G (Metric.ball q a.1) 0 a.2 b :=
    (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v hv => escape_local hg (by rintro rfl; simp at hv)
  obtain ⟨A, ha, B, hb, ex⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨R, Rpos, hr⟩ := (eventually_mem_set.mpr ha).exists_gt
  refine ⟨_, inter_mem hb (Metric.ball_mem_nhds q Rpos), fun z hz d hne r => ?_⟩
  -- Scale to arbitrary nonzero velocity.
  let c := ‖d‖
  have hc : 0 < c := norm_pos_iff.mpr hne
  have esc : Escape G (Metric.ball q R) 0 z (c⁻¹ • d) := by
    apply ex (show (R, z) ∈ A ×ˢ B from ⟨hr, hz.1⟩)
    simpa [norm_smul, c] using inv_mul_cancel₀ hc.ne'
  obtain ⟨δ, hδ, y₀, u₀, h₀, y₁, u₁, exit⟩ := esc
  let T := r + δ / c
  have rt : r ≤ T := le_add_of_nonneg_right (div_nonneg hδ hc.le)
  let f t := (t-r)*c
  have fe : f T = δ := by simp [f, T, hc.ne']
  let y := y₀ ∘ f
  let u t := c • u₀ (f t)
  have hy : Coord.Geodesic G y u (Icc r T) := by
    refine h₀.comp (fun t ht => ⟨mul_nonneg (sub_nonneg.mpr ht.1) hc.le,
      (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 r) hc.le).trans fe.le⟩)
      (f := f) (a := c) (fun t _ => ?_)
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using ((hasDerivAt_id' t).sub_const r).mul_const c
  refine ⟨T, rt, y, u, hy, by simp [y, f, y₁], by simp [u, f, u₁, hc.ne'], ?_⟩
  rw [show y T = y₀ δ from congrArg y₀ fe]
  exact fun m => exit m.2

private lemma coord_tail {U : Set (X 4)} {r : ℝ} {z d : ℝ → X 4}
    (hI : OrdConnected I) (hr : r ∈ I)
    (hl : Tendsto z (topOf I) (𝓝 q)) (h : Coord.Geodesic G z d (I ∩ Ici r))
    (hg : ∀ t ∈ I ∩ Ici r, MetricAt 2 G (z t)) (hne : d r ≠ 0)
    (zone : Zone G U) (m : MapsTo z (I ∩ Ici r) U) :
    BddAbove I ∧ ∃ y u,
      Coord.Geodesic G y u (Icc r (sSup I)) ∧ u r = d r ∧
      EqOn y z (I ∩ Ici r) ∧ y (sSup I) = q := by
  have hi : I.Nonempty := ⟨_, hr⟩
  have := topOf_neBot hi
  obtain ⟨T, rt, y, u, hy, yr, ur, exit⟩ := zone _ (m ⟨hr, le_refl r⟩) _ hne r
  -- Comparison until exit forces the given tail to be shorter.
  let J := (I ∩ Ici r) ∩ Icc r T
  have eq : EqOn y z J :=
    ((h.mono inter_subset_left).unique (hy.mono inter_subset_right)
      (fun t ht => hg _ ht.1) ((hI.inter ordConnected_Ici).inter ordConnected_Icc)
      (show r ∈ J from ⟨⟨hr, le_refl r⟩, left_mem_Icc.mpr rt⟩) yr.symm ur.symm).1.symm
  have bd (t) (ht : t ∈ I) : t ≤ T := by
    by_contra! hlt
    have ht' : T ∈ I ∩ Ici r := ⟨hI.out hr ht ⟨rt, hlt.le⟩, rt⟩
    apply exit
    rw [eq ⟨ht', right_mem_Icc.mpr rt⟩]
    exact m ht'
  have hb : BddAbove I := ⟨T, fun t => bd t⟩
  have bt := csSup_le hi bd
  have e : EqOn y z (I ∩ Ici r) := fun t ht =>
    eq ⟨ht, ht.2, bd _ ht.1⟩
  refine ⟨hb, y, u, hy.mono (Icc_subset_Icc_right bt), ur, e, ?_⟩
  have me : I ∩ Ici r ∈ topOf I := inter_mem self_mem_topOf (eventually_ge_topOf hr)
  have lim : topOf I ≤ 𝓝[Icc r T] (sSup I) := by
    refine le_inf ?_ (le_principal_iff.mpr (mem_of_superset me fun t ht => ⟨ht.2, bd _ ht.1⟩))
    exact SupConvergenceClass.tendsto_coe_atTop_isLUB _ _ (isLUB_csSup hi hb)
  exact tendsto_nhds_unique ((hy.continuousOn (sSup I) ⟨le_csSup hb hr, bt⟩).mono_left lim)
    (hl.congr' (eventually_of_mem me fun _ ht => (e ht).symm))

-- end internal

lemma Geodesic.extend_top (h : S.Geodesic x w I) (hS : S.Regular 2)
    (hI : OrdConnected I) (hs : s ∈ I) (hw : w s ≠ 0)
    (hp : p ∈ S.pts) (hl : Tendsto x (topOf I) (𝓝 p)) :
    BddAbove I ∧ ∃ y u, S.Geodesic y u (insert (sSup I) I) ∧
      EqOn x y I ∧ EqOn w u I ∧ y (sSup I) = p := /-impl-/ by
  have hi : I.Nonempty := ⟨_, hs⟩
  have h1 : S.Regular 1 := hS.of_le (by decide)
  obtain ⟨c, hc, hp⟩ := hS.good.exists_chart hp
  have c1 : S.IsChart 2 c := hc.of_le (by decide)
  have lim := tendsto_nhdsWithin_iff.mpr ⟨hl,
    eventually_of_mem self_mem_topOf (fun _ ht => h.maps ht)⟩
  have L := ((hc.coord_tendsto hp).mono_right nhdsWithin_le_nhds).comp lim
  have hg := hS.repMetric hc
  obtain ⟨U, hU, zone⟩ := escape (hg.metricAt (hc.maps hp))
  have ev : ∀ᶠ t in topOf I, x t ∈ c.dom ∧ c.coord (x t) ∈ U :=
    (lim.eventually (eventually_mem_set.mpr (hc.dom_mem hp))).and (L hU)
  obtain ⟨r, hr, m⟩ := (eventually_topOf hi).mp ev
  have map : MapsTo x (I ∩ Ici r) c.dom := fun _ ht => (m _ ht.1 ht.2).1
  have xr := map ⟨hr, le_refl r⟩
  have g1 := hg.of_le (show 1 ≤ _ from by decide)
  have geo := (geodesic_chart h1 c1 g1 map).mp (h.mono inter_subset_left)
  have nz : (c.jac (x r)).mv (w r) ≠ 0 := by
    rw [← mv_zero (c.jac _)]
    exact (mv_injective (hc.det _ xr)).ne (h.ne_zero h1 hI hs hr hw)
  obtain ⟨hb, y, u, hy, ur, eq, ep⟩ := coord_tail hI hr L geo
    (fun _ ht => hg.metricAt (hc.maps (map ht))) nz zone (fun _ ht => (m _ ht.1 ht.2).2)
  -- The extended interval still maps into the chart since the endpoint does.
  have yr : (c.pt ∘ y) r = x r := by
    rw [comp_apply, eq ⟨hr, le_refl r⟩]
    exact hc.left xr
  have uy : (c.jac (c.pt (y r))).inv.mv (u r) = w r := by
    rw [show c.pt (y r) = x r from yr, ur, inv_mv_mv (hc.det _ xr)]
  have ym : MapsTo y (Icc r (sSup I)) c.box := by
    intro t ht
    rcases ht.2.eq_or_lt with h | h
    · rw [h, ep]; exact hc.maps hp
    obtain ⟨v, hv, lt⟩ := exists_lt_of_lt_csSup hi h
    have hi' := hI.out hr hv (show t ∈ Icc r v from ⟨ht.1, lt.le⟩)
    rw [eq ⟨hi', ht.1⟩]
    exact hc.maps (map ⟨hi', ht.1⟩)
  have endGeo := (geodesic_pt h1 c1 g1 ym).mpr hy
  -- Glue back to the original by shooting from r.
  have rs := le_csSup hb hr
  have em := endGeo.mem_times ordConnected_Icc (left_mem_Icc.mpr rs) (right_mem_Icc.mpr rs)
  have ee := endGeo.shoot hS ordConnected_Icc (left_mem_Icc.mpr rs) (right_mem_Icc.mpr rs)
  rw [yr, uy] at em ee
  rw [comp_apply, ep, hc.left hp] at ee
  have ext : MapsTo (fun t => t - r) (insert (sSup I) I) (S.times (x r) (w r)) := by
    rintro t (rfl | ht)
    · exact em
    · exact h.mem_times hI hr ht
  have g := (hS.geodesic_shoot _ _).comp ext (a := 1)
    (fun t _ => ((hasDerivAt_id' t).sub_const r).hasDerivWithinAt)
  simp only [one_smul] at g
  exact ⟨hb, _, _, g, fun _ ht => (h.shoot hS hI hr ht).symm,
    fun _ ht => (h.shootVel hS hI hr ht).symm, ee⟩

-- begin internal

private lemma last_mem (hS : S.Regular 2) (hp : p ∈ S.pts)
    (hg : S.Geodesic y w (insert t (S.times p v)))
    (hy : EqOn (S.shoot p v) y (S.times p v))
    (hw : EqOn (S.shootVel p v) w (S.times p v))
    (ht : t ∈ closure (S.times p v)) :
    t ∈ S.times p v := by
  have hc := (ordConnected_times.isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset_iff.mpr ⟨ht, subset_closure⟩)).ordConnected
  have h0 : 0 ∈ S.times p v := zero_mem_times.mpr hp
  exact (hg.eq_shoot hS hc (Or.inr h0) ((hy h0).symm.trans (shoot_zero hp v))
    ((hw h0).symm.trans (shootVel_zero hp v))).1 (mem_insert _ _)

-- end internal

lemma Regular.ends_shoot_top (hS : S.Regular 2) (hp : p ∈ S.pts) (hv : v ≠ 0) :
    S.Ends (S.shoot p v) (topOf (S.times p v)) ↔ ∃ t, IsGreatest (S.times p v) t := /-impl-/ by
  constructor
  · rintro ⟨q, hq, hl⟩
    have h0 : 0 ∈ S.times p v := zero_mem_times.mpr hp
    obtain ⟨hb, y, u, hg, hx, hw, _⟩ := (hS.geodesic_shoot p v).extend_top hS
      ordConnected_times h0 (by rwa [shootVel_zero hp]) hq hl
    exact ⟨_, last_mem hS hp hg hx hw (csSup_mem_closure ⟨_, h0⟩ hb), fun _ => le_csSup hb⟩
  · rintro ⟨t, ht⟩
    rw [topOf_pure ht]
    exact ⟨_, shoot_mem ht.1, tendsto_pure_nhds _ _⟩

lemma Regular.shoot_top_boundary (hS : S.Regular 2)
    (ht : IsGreatest (S.times p v) t) :
    ¬ S.Interior (S.shoot p v t) := /-impl-/ by
  intro hi
  exact frequently_gt_nhds t (eventually_of_mem (hS.times_mem ht.1 hi) (fun _ hu => (ht.2 hu).not_gt))

lemma Regular.no_ends_shoot_top (hS : S.Regular 2) (ho : S.Open)
    (hp : p ∈ S.pts) (hv : v ≠ 0) :
    ¬ S.Ends (S.shoot p v) (topOf (S.times p v)) := /-impl-/ by
  intro h
  obtain ⟨t, ht⟩ := (hS.ends_shoot_top hp hv).mp h
  exact hS.shoot_top_boundary ht (ho.interior hS.good (shoot_mem ht.1))

open scoped Pointwise in -- internal
lemma Geodesic.extend_bot (h : S.Geodesic x w I) (hS : S.Regular 2)
    (hI : OrdConnected I) (hs : s ∈ I) (hw : w s ≠ 0)
    (hp : p ∈ S.pts) (hl : Tendsto x (botOf I) (𝓝 p)) :
    BddBelow I ∧ ∃ y u, S.Geodesic y u (insert (sInf I) I) ∧
      EqOn x y I ∧ EqOn w u I ∧ y (sInf I) = p := /-impl-/ by
  let J := -I
  have mem : MapsTo Neg.neg I J := fun t ht => by simpa [J]
  have ne : J.Nonempty := ⟨_, mem hs⟩
  have hj : OrdConnected J := hI.preimage_anti (fun _ _ h => neg_le_neg h)
  have n : Tendsto Neg.neg (topOf J) (botOf I) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro A hA
    obtain ⟨t, ht, m⟩ := (eventually_botOf ⟨_, hs⟩).mp (eventually_mem_set.mpr hA)
    exact (eventually_topOf ne).mpr ⟨_, mem ht,
      fun r hr le => m _ hr (by simpa using neg_le_neg le)⟩
  have g := h.comp (show MapsTo Neg.neg J I from fun _ hr => hr)
    (fun t _ => (hasDerivAt_id' t).neg.hasDerivWithinAt)
  obtain ⟨hb, y, u, hg, hx, hu, ep⟩ := g.extend_top hS hj (mem hs) (by simpa) hp (hl.comp n)
  rw [show sInf I = -sSup J by simp [J]]
  have m : MapsTo Neg.neg (insert (-sSup J) I) (insert (sSup J) J) := by
    simpa only [neg_neg] using mem.insert (-sSup J)
  refine ⟨bddAbove_neg.mp hb, _, _, hg.comp m (fun t _ => (hasDerivAt_id' t).neg.hasDerivWithinAt),
    fun t ht => by simpa using hx (mem ht), fun t ht => ?_, by simpa⟩
  simpa using congrArg Neg.neg (hu (mem ht))

lemma Regular.ends_shoot_bot (hS : S.Regular 2) (hp : p ∈ S.pts) (hv : v ≠ 0) :
    S.Ends (S.shoot p v) (botOf (S.times p v)) ↔ ∃ t, IsLeast (S.times p v) t := /-impl-/ by
  constructor
  · rintro ⟨q, hq, hl⟩
    have h0 : 0 ∈ S.times p v := zero_mem_times.mpr hp
    obtain ⟨hb, y, u, hg, hx, hw, _⟩ := (hS.geodesic_shoot p v).extend_bot hS
      ordConnected_times h0 (by rwa [shootVel_zero hp]) hq hl
    exact ⟨_, last_mem hS hp hg hx hw (csInf_mem_closure ⟨_, h0⟩ hb), fun _ => csInf_le hb⟩
  · rintro ⟨t, ht⟩
    rw [botOf_pure ht]
    exact ⟨_, shoot_mem ht.1, tendsto_pure_nhds _ _⟩

lemma Regular.shoot_bot_boundary (hS : S.Regular 2)
    (ht : IsLeast (S.times p v) t) :
    ¬ S.Interior (S.shoot p v t) := /-impl-/ by
  intro hi
  exact frequently_lt_nhds t (eventually_of_mem (hS.times_mem ht.1 hi) (fun _ hu => (ht.2 hu).not_gt))

lemma Regular.no_ends_shoot_bot (hS : S.Regular 2) (ho : S.Open)
    (hp : p ∈ S.pts) (hv : v ≠ 0) :
    ¬ S.Ends (S.shoot p v) (botOf (S.times p v)) := /-impl-/ by
  intro h
  obtain ⟨t, ht⟩ := (hS.ends_shoot_bot hp hv).mp h
  exact hS.shoot_bot_boundary ht (ho.interior hS.good (shoot_mem ht.1))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
