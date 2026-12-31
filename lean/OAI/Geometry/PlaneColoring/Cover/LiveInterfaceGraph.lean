module

public import OAI.Geometry.PlaneColoring.Cover.StraddleRule
import OAI.GeometricTopology.Continuum.DustNonseparation
import Mathlib.Topology.Separation.Connected

/-!
# Interface graph and Dust Rule

-/

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable (H : Cover) {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p : Palette} {s t : ℝ}

/-! ## Dust Rule

We first prove liveness on any nontrivial connected piece of a common locus.
A witness to nonliveness at some x there forces the whole piece onto the witness's
unit sphere (perturb the witness in both directions across x's circle); we could
choose two distinct witnesses. -/

private lemma on_sphere (h : IsPreconnected K) (hK : K ⊆ H.locus p) (hx : x ∈ K)
    (hd : dist y x = 1) (hy : H.M y ⊆ p) : K ⊆ Metric.sphere y 1 := by
  have hf : y ∈ closure (Metric.ball x 1) := by
    rw [closure_ball x one_ne_zero]; exact hd.le
  have hg : y ∈ closure (Metric.closedBall x 1)ᶜ := by
    rw [closure_compl, interior_closedBall x one_ne_zero]
    exact not_lt.mpr hd.ge
  rw [mem_closure_iff_frequently] at hf hg
  have he : ∀ᶠ w in 𝓝 y, ∃ a, K ⊆ H a ∧ w ∈ H a := by
    filter_upwards [H.eventually_M_subset y] with w hw
    obtain ⟨a, ha⟩ := H.M_nonempty w
    exact ⟨a, fun _ hk => H.mem_M.mp (hK hk (hy (hw ha))), H.mem_M.mp ha⟩
  intro z hz
  rw [Metric.mem_sphere, dist_comm]
  apply le_antisymm
  · by_contra! hgt
    have he' : ∀ᶠ w in 𝓝 y, 1 < dist w z :=
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hgt
    obtain ⟨w, hw, hw', a, ha, haw⟩ := (hf.and_eventually (he'.and he)).exists
    exact H.straddle h ha ⟨x, hx, hw⟩ ⟨z, hz, hw'⟩ haw
  · by_contra! hlt
    have he' : ∀ᶠ w in 𝓝 y, dist w z < 1 :=
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hlt
    obtain ⟨w, hw, hw', a, ha, haw⟩ := (hg.and_eventually (he'.and he)).exists
    exact H.straddle h ha ⟨z, hz, hw'⟩ ⟨x, hx, lt_of_not_ge hw⟩ haw

lemma live_on_common_set (h : IsPreconnected K) (hnt : K.Nontrivial) (hK : K ⊆ H.locus p)
    (hx : x ∈ K) : H.Live x p := by
  rw [live_iff_ray]
  refine ⟨hK hx, fun t ht => ?_⟩
  have hc : Continuous (fun t => x + ray t) := continuous_const.add continuous_ray
  obtain ⟨s, hne, hs⟩ := ((frequent_ray_ne t).and_eventually <|
    hc.continuousAt.eventually (H.eventually_M_subset _)).exists
  have hne' : x + ray s ≠ x + ray t := fun eq => hne (add_left_cancel eq)
  exact h.infinite_of_nontrivial hnt ((sphere_inter_finite hne' 1 1).subset (subset_inter
    (H.on_sphere h hK hx (dist_add_ray' x s) (hs.trans ht))
    (H.on_sphere h hK hx (dist_add_ray' x t) ht)))

lemma dust_of_not_live (h : ¬ H.Live x p) :
    ∃ U ∈ 𝓝 x, Dust (U ∩ H.locus p) := by
  refine ⟨_, (H.isClosed_live p).isOpen_compl.mem_nhds h, ?_⟩
  by_contra hn
  obtain ⟨K, hK, -, hc, hnt⟩ := not_dust.mp hn
  obtain ⟨z, hz⟩ := hnt.nonempty
  exact (hK hz).1 (H.live_on_common_set hc hnt (hK.trans inter_subset_right) hz)

/-! ## Interface edges -/

lemma Edge.ne {H : Cover} (h : H.Edge x a b) : a ≠ b := h.1

lemma Edge.symm {H : Cover} (h : H.Edge x a b) : H.Edge x b a :=
  ⟨h.ne.symm, fun U hU => by rw [inter_comm (H b)]; exact h.2 U hU⟩

lemma Edge.live {H : Cover} (h : H.Edge x a b) : H.Live x {a,b} := by
  by_contra hn
  obtain ⟨U, hU, hd⟩ := H.dust_of_not_live hn
  exact h.2 U hU (hd.mono fun _ hz => ⟨hz.1, Finset.insert_subset (H.mem_M.mpr hz.2.1)
    (Finset.singleton_subset_iff.mpr (H.mem_M.mpr hz.2.2))⟩)

lemma Edge.left {H : Cover} (h : H.Edge x a b) : a ∈ H.M x := h.live.subset (by simp)

lemma Edge.right {H : Cover} (h : H.Edge x a b) : b ∈ H.M x := h.symm.left

lemma Blocker.pair_ne {H : Cover} (h : H.Blocker x {a, b}) : a ≠ b := by
  rintro rfl
  simpa using h.card_ge

lemma Blocker.pair_reverse {H : Cover} (h : H.Blocker x {a, b}) : H.Blocker x {b, a} :=
  Finset.pair_comm a b ▸ h

lemma Blocker.pair_nonedge {H : Cover} (h : H.Blocker x {a, b}) : ¬ H.Edge x a b :=
  fun he => h.not_live he.live

lemma isClosed_edge (a b : Color) : IsClosed {x | H.Edge x a b} := by
  rw [isClosed_iff_frequently]
  intro x hx
  obtain ⟨_, (he : H.Edge _ a b)⟩ := hx.exists
  refine ⟨he.ne, fun U hU => ?_⟩
  obtain ⟨_, (he' : H.Edge _ a b), hU'⟩ := (hx.and_eventually (eventually_mem_nhds_iff.mpr hU)).exists
  exact he'.2 U hU'

lemma edge_of_presubset (hne : a ≠ b) (h : IsCompact K) (hc : IsPreconnected K)
    (hnt : K.Nontrivial) (hK : K ⊆ H a ∩ H b) (hx : x ∈ K) : H.Edge x a b :=
  ⟨hne, fun _ hU hd => not_dust_nhds hc h hnt hx hU
    (hd.mono fun _ hz => ⟨hz.2, hK hz.1⟩)⟩

lemma Edge.exists_continuum {H : Cover} (h : H.Edge x a b) (hU : U ∈ 𝓝 x) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ K.Nontrivial ∧ K ⊆ U ∧ K ⊆ H a ∩ H b := by
  obtain ⟨K, hK, hc, hpc, hnt⟩ := not_dust.mp (h.2 U hU)
  exact ⟨K, hc, hpc, hnt, hK.trans inter_subset_left, hK.trans inter_subset_right⟩

/-! ## Connectivity -/

/-- Union of colors from a palette (the "branches" later on). -/
def branchRegion (H : Cover) (p : Palette) : Set ℂ := {x | ∃ a ∈ p, a ∈ H.M x}

lemma branchRegion_closed (p : Palette) : IsClosed (H.branchRegion p) := by
  rw [isClosed_iff_frequently]
  rintro x hx
  obtain ⟨_, ⟨a, ha, ha'⟩, hsub⟩ := (hx.and_eventually (H.eventually_M_subset x)).exists
  exact ⟨a, ha, hsub ha'⟩

lemma branchRegion_dust {q : Palette}
    (h : ∀ a ∈ p, ∀ b ∈ q, Dust (U ∩ (H a ∩ H b))) :
    Dust (U ∩ (H.branchRegion p ∩ H.branchRegion q)) := by
  have hd : Dust (U ∩ ⋃ i : p × q, H i.1 ∩ H i.2) :=
    dust_inter_iUnion (fun i => h _ i.1.2 _ i.2.2) (fun i => (H.closed _).inter (H.closed _))
  apply hd.mono
  rintro x ⟨hx, ⟨a, ha, ha'⟩, b, hb, hb'⟩
  exact ⟨hx, mem_iUnion.mpr ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, H.mem_M.mp ha', H.mem_M.mp hb'⟩⟩

private lemma point_of_branch {q : Palette} (h : IsOpen U) (hu : a ∈ H.used U)
    (hp : a ∈ p) (hq : a ∉ q) :
    ∃ x ∈ U, x ∈ H.branchRegion p ∧ x ∉ H.branchRegion q := by
  obtain ⟨x, hx, ha⟩ := H.mem_used.mp hu
  obtain ⟨y, ha', hy⟩ := ((H.frequently_interior (H.mem_M.mp ha)).and_eventually
    (h.eventually_mem hx)).exists
  refine ⟨y, hy, ⟨a, hp, H.mem_M.mpr (interior_subset ha')⟩, ?_⟩
  rintro ⟨b, hb, hb'⟩
  obtain rfl := H.eq_of_mem_of_interior (H.mem_M.mp hb') ha'
  exact hq hb

/-- In a connected open region the colors are connected via non-dust intersections.
Removing the dust across a hypothetical separation would not disconnect. -/
lemma used_connected (h : IsOpen U) (hc : IsPreconnected U) :
    PaletteConnected (H.used U) (fun a b => ¬ Dust (U ∩ (H a ∩ H b))) := by
  rintro p hp ⟨a, ha⟩ ⟨b, hb⟩
  by_contra! hd
  let q := H.used U \ p
  let D := H.branchRegion p ∩ H.branchRegion q
  have hdust : Dust (U ∩ D) := H.branchRegion_dust hd
  have hD : IsClosed D := (H.branchRegion_closed p).inter (H.branchRegion_closed q)
  have hc' := hdust.isPreconnected_sdiff (h.sdiff hD) h hc
  have hcov : U \ D ⊆ H.branchRegion p ∪ H.branchRegion q := by
    intro x hx
    obtain ⟨c, hc⟩ := H.M_nonempty x
    by_cases hp : c ∈ p
    · exact .inl ⟨c, hp, hc⟩
    · exact .inr ⟨c, Finset.mem_sdiff.mpr ⟨H.M_subset_used hx.1 hc, hp⟩, hc⟩
  have haq : a ∉ q := fun h => (Finset.mem_sdiff.mp h).2 ha
  obtain ⟨hbu, hbp⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨x, hx, hxp, hxq⟩ := H.point_of_branch h (hp ha) ha haq
  obtain ⟨y, hy, hyq, hyp⟩ := H.point_of_branch h hbu hb hbp
  obtain ⟨_, ⟨_, hn⟩, hz⟩ := isPreconnected_closed_iff.mp hc' _ _
    (H.branchRegion_closed _) (H.branchRegion_closed _) hcov
    ⟨x, ⟨hx, fun hd => hxq hd.2⟩, hxp⟩ ⟨y, ⟨hy, fun hd => hyp hd.1⟩, hyq⟩
  exact hn hz

lemma edge_of_nondust_region (hne : a ≠ b) (hd : ¬ Dust (U ∩ (H a ∩ H b))) :
    ∃ x ∈ U, H.Edge x a b := by
  obtain ⟨K, hK, hco, hpc, hnt⟩ := not_dust.mp hd
  obtain ⟨x, hx⟩ := hnt.nonempty
  exact ⟨x, (hK hx).1, H.edge_of_presubset hne hco hpc hnt (hK.trans inter_subset_right) hx⟩

lemma used_edge_connected (h : IsOpen U) (hc : IsPreconnected U) :
    PaletteConnected (H.used U) (fun a b => ∃ x ∈ U, H.Edge x a b) := by
  intro p hp hp' hq
  obtain ⟨a, ha, b, hb, hd⟩ := H.used_connected h hc p hp hp' hq
  have hne : a ≠ b := by rintro rfl; exact (Finset.mem_sdiff.mp hb).2 ha
  exact ⟨a, ha, b, hb, H.edge_of_nondust_region hne hd⟩

lemma eventually_edge_local (x : ℂ) :
    ∀ᶠ y in 𝓝 x, ∀ a b, H.Edge y a b → H.Edge x a b := by
  simp only [eventually_all]
  intro a b
  by_cases h : H.Edge x a b
  · exact Eventually.of_forall fun _ _ => h
  exact ((H.isClosed_edge a b).isOpen_compl.eventually_mem h).mono
    fun _ hy he => (hy he).elim

lemma edge_connected (x : ℂ) : PaletteConnected (H.M x) (H.Edge x) := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp
    ((H.eventually_M_subset x).and (H.eventually_edge_local x))
  have hu : H.used (Metric.ball x r) = H.M x :=
    Finset.Subset.antisymm (H.used_subset (fun _ hy => (hr' hy).1))
      (H.M_subset_used (Metric.mem_ball_self hr))
  rw [← hu]
  intro p hp hp' hq
  obtain ⟨a, ha, b, hb, _, hy, he⟩ :=
    H.used_edge_connected Metric.isOpen_ball (convex_ball x r).isPreconnected p hp hp' hq
  exact ⟨a, ha, b, hb, (hr' hy).2 a b he⟩

lemma palette_neighbor_of_conn {e : Color → Color → Prop} (h : PaletteConnected p e)
    (hc : 2 ≤ p.card) (ha : a ∈ p) : ∃ b ∈ p, a ≠ b ∧ e a b := by
  have hn : (p \ {a}).Nonempty :=
    Finset.sdiff_nonempty_of_card_lt_card (by rw [Finset.card_singleton]; omega)
  obtain ⟨_, ha', b, hb, he⟩ :=
    h {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _) hn
  obtain rfl := Finset.mem_singleton.mp ha'
  obtain ⟨hbp, hn⟩ := Finset.mem_sdiff.mp hb
  exact ⟨b, hbp, Ne.symm (mt Finset.mem_singleton.mpr hn), he⟩

lemma exists_edge (hm : 2 ≤ (H.M x).card) (ha : a ∈ H.M x) :
    ∃ b, H.Edge x a b := by
  obtain ⟨b, -, -, he⟩ := palette_neighbor_of_conn (H.edge_connected x) hm ha
  exact ⟨b, he⟩

lemma edge_of_pair (hne : a ≠ b) (h : H.M x = {a,b}) : H.Edge x a b := by
  have hc : 2 ≤ (H.M x).card := by simp [h, hne]
  obtain ⟨c, he⟩ := H.exists_edge hc (show a ∈ H.M x by simp [h])
  have hc := he.right
  rw [h, Finset.mem_insert, Finset.mem_singleton] at hc
  obtain rfl := hc.resolve_left he.ne.symm
  exact he

lemma live_card_le_two (hm : (H.M x).card ≤ 2) : H.Live x (H.M x) := by
  have hn := Finset.card_pos.mpr (H.M_nonempty x)
  have hc : (H.M x).card = 1 ∨ (H.M x).card = 2 := by omega
  rcases hc with h | h
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    rw [ha]
    exact H.live_singleton (by simp [ha])
  · obtain ⟨a, b, hne, he⟩ := Finset.card_eq_two.mp h
    rw [he]
    exact (H.edge_of_pair hne he).live

lemma live_connected (x : ℂ) :
    PaletteConnected (H.M x) (fun a b => H.Live x {a,b}) := by
  intro p hp hp' hq
  obtain ⟨a, ha, b, hb, he⟩ := H.edge_connected x p hp hp' hq
  exact ⟨a, ha, b, hb, he.live⟩

end OAI.Geometry.PlaneColoring.Cover
