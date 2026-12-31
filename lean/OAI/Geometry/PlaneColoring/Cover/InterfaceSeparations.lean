module

public import OAI.Geometry.PlaneColoring.Cover.StrokeRule

/-!
# Separations of the interface graph

Suppose removing a color separates the interface graph into two nonempty parts with
no edges between them. The removed color then has two antipodal contacts. Each part
covers an arc about its contact and has points approaching the center along the
asymptotic normal.
-/

open OAI.GeometricTopology.Continuum

@[expose] public section

noncomputable section

open Filter Set _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover

open LocalGeometry

variable {H : Cover} {x y : ℂ} {a b c : Color} {K L U : Set ℂ} {p q : Palette} {s t : ℝ}

/-- Partition after removal of c. -/
structure BranchData (m : Palette) (c : Color) (p q : Palette) : Prop where
  mem : c ∈ m
  left : p.Nonempty
  right : q.Nonempty
  disj : Disjoint p q
  parts : p ∪ q = m.erase c

namespace BranchData
variable {m : Palette}

lemma sub (d : BranchData m c p q) : p ⊆ m.erase c := by
  rw [← d.parts]; exact Finset.subset_union_left

lemma sub' (d : BranchData m c p q) : p ⊆ m := d.sub.trans (Finset.erase_subset _ _)

lemma symm (d : BranchData m c p q) : BranchData m c q p :=
  ⟨d.mem, d.right, d.left, d.disj.symm, by rw [Finset.union_comm, d.parts]⟩

lemma card (d : BranchData m c p q) : p.card + q.card + 1 = m.card := by
  rw [← Finset.card_union_of_disjoint d.disj, d.parts]
  exact Finset.card_erase_add_one d.mem

end BranchData

structure EdgeCut (H : Cover) (x : ℂ) (c : Color) (p q : Palette) : Prop
    extends BranchData (H.M x) c p q where
  sep : ∀ a ∈ p, ∀ b ∈ q, ¬ H.Edge x a b

/-- Output from one side of a cut. -/
structure ArcData (H : Cover) (x : ℂ) (c : Color) (p : Palette) (y : ℂ) : Prop where
  unit : dist x y = 1
  contact : c ∈ H.M y
  covered : ∀ᶠ v in 𝓝 x, dist v y = 1 → v ∈ H.branchRegion p
  normal : ∃ᶠ w : ℝ × ℂ in 𝓝 (0, y - x), w.1 ≠ 0 ∧ x + w.1 • w.2 ∈ H.branchRegion p

namespace EdgeCut

lemma symm (d : H.EdgeCut x c p q) : H.EdgeCut x c q p :=
  ⟨d.toBranchData.symm, fun b hb a ha he => d.sep a ha b hb he.symm⟩

private def Safe (H : Cover) (x y : ℂ) : Prop :=
  H.M y ⊆ H.M x ∧ ∀ a b, H.Edge y a b → H.Edge x a b

private lemma safe_nhds (H : Cover) (x : ℂ) : ∀ᶠ y in 𝓝 x, Safe H x y :=
  (H.eventually_M_subset x).and (H.eventually_edge_local x)

private lemma cross_dust (d : H.EdgeCut x c p q) :
    ∃ U ∈ 𝓝 x, Dust (U ∩ (H.branchRegion p ∩ H.branchRegion q)) := by
  refine ⟨{y | Safe H x y}, safe_nhds H x, H.branchRegion_dust ?_⟩
  intro a ha b hb
  by_contra hd
  have hne : a ≠ b := by rintro rfl; exact Finset.disjoint_left.mp d.disj ha hb
  obtain ⟨y, ⟨-, hy⟩, he⟩ := H.edge_of_nondust_region hne hd
  exact d.sep a ha b hb (hy a b he)

/-- A connected set off c in the safe neighborhood can only meet one branch. -/
private lemma stays (d : H.EdgeCut x c p q) (hc : IsPreconnected K)
    (hK : ∀ z ∈ K, Safe H x z ∧ c ∉ H.M z)
    (hp : (K ∩ H.branchRegion p).Nonempty) :
    ∀ z ∈ K, H.M z ⊆ p := by
  have hsplit z (hz : z ∈ K) a (ha : a ∈ H.M z) : a ∈ p ∨ a ∈ q := by
    rw [← Finset.mem_union, d.parts, Finset.mem_erase]
    exact ⟨fun he => (hK z hz).2 (he ▸ ha), (hK z hz).1.1 ha⟩
  have hcov : K ⊆ H.branchRegion p ∪ H.branchRegion q := by
    intro z hz
    obtain ⟨a, ha⟩ := H.M_nonempty z
    exact (hsplit z hz a ha).imp (fun h => ⟨a, h, ha⟩) (fun h => ⟨a, h, ha⟩)
  intro z hz b hb
  by_contra hn
  have hq : (K ∩ H.branchRegion q).Nonempty :=
    ⟨z, hz, b, (hsplit z hz b hb).resolve_left hn, hb⟩
  obtain ⟨w, hw, ⟨a', ha', hwa⟩, b', hb', hwb⟩ := isPreconnected_closed_iff.mp hc _ _
    (H.branchRegion_closed p) (H.branchRegion_closed q) hcov hp hq
  obtain ⟨i, hi, j, hj, he⟩ := H.edge_connected w (p ∩ H.M w) Finset.inter_subset_right
    ⟨a', Finset.mem_inter.mpr ⟨ha', hwa⟩⟩
    ⟨b', Finset.mem_sdiff.mpr ⟨hwb, fun hb => Finset.disjoint_right.mp d.disj hb'
      (Finset.mem_inter.mp hb).1⟩⟩
  obtain ⟨hwj, hj⟩ := Finset.mem_sdiff.mp hj
  have hjq := (hsplit w hw j hwj).resolve_left (fun h => hj (Finset.mem_inter.mpr ⟨h, hwj⟩))
  exact d.sep i (Finset.mem_inter.mp hi).1 j hjq ((hK w hw).1.2 i j he)

private lemma short_arc {v z : ℂ} (hy : dist y z = 1) (hv : dist v z = 1) :
    ∃ K, IsPreconnected K ∧ y ∈ K ∧ v ∈ K ∧
      ∀ w ∈ K, dist w z = 1 ∧ dist w y ≤ dist v y := by
  obtain ⟨s, rfl⟩ := exists_add_ray_eq (show dist z y = 1 by rwa [dist_comm])
  rw [dist_eq_norm] at hv
  obtain ⟨t, ⟨lo, hi⟩, ht⟩ := exists_ray_eq_Ico (s-3) hv
  obtain rfl : v = z + ray t := by rw [ht, add_sub_cancel]
  let S : Set ℝ := Icc (s - |t-s|) (s + |t-s|)
  have hs : s ∈ S := by constructor <;> linarith [abs_nonneg (t-s)]
  have ht' : t ∈ S := by constructor <;> linarith [le_abs_self (t-s), neg_le_abs (t-s)]
  refine ⟨(fun u => z + ray u) '' S, isPreconnected_Icc.image _ (by fun_prop),
    mem_image_of_mem _ hs, mem_image_of_mem _ ht', ?_⟩
  rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
  refine ⟨dist_add_ray' _ _, ?_⟩
  have ht3 : |t-s| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu3 : |u-s| ≤ |t-s| := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [dist_add_left, dist_add_left, ← not_lt, dist_ray_lt_iff ht3 (hu3.trans ht3)]
  exact not_lt.mpr hu3

private def centers (H : Cover) (c : Color) (p : Palette) (U : Set ℂ) : Set ℂ :=
  {z | z ∈ interior (H c) ∧ ∀ v ∈ U, dist v z = 1 → H.M v ⊆ p}

private lemma center_of (d : H.EdgeCut x c p q) {r : ℝ}
    (hsafe : ∀ w ∈ Metric.ball x r, Safe H x w)
    {z : ℂ} (hz : z ∈ interior (H c)) (hd : dist y z = 1)
    (hy : y ∈ Metric.ball x (r/3)) (hy' : y ∈ H.branchRegion p) :
    z ∈ centers H c p (Metric.ball x (r/3)) := by
  refine ⟨hz, fun v hv hd' => ?_⟩
  obtain ⟨K, hc, hyK, hvK, hK⟩ := short_arc hd hd'
  refine stays d hc ?_ ⟨y, hyK, hy'⟩ v hvK
  intro w hw
  obtain ⟨hdw, hle⟩ := hK w hw
  rw [dist_comm] at hdw
  refine ⟨hsafe w ?_, fun ha => H.interior_dist_ne hz (H.mem_M.mp ha) hdw⟩
  rw [Metric.mem_ball] at hy hv ⊢
  linarith [dist_triangle w y x, dist_triangle_right v y x]

private def CenterLim (H : Cover) (x : ℂ) (c : Color) (p : Palette) (y : ℂ) : Prop :=
  dist x y = 1 ∧ ∃ U, IsOpen U ∧ x ∈ U ∧ y ∈ closure (centers H c p U)

private lemma exists_lim [H.Good] (d : H.EdgeCut x c p q) :
    ∃ y, CenterLim H x c p y := by
  obtain ⟨a, ha⟩ := d.left
  obtain ⟨b, hb⟩ := d.right
  obtain ⟨V, hV, hdust⟩ := cross_dust d
  have hs := H.stroke d.mem (d.sub ha)
    ⟨V, hV, hdust.mono fun _ h => ⟨h.1, ⟨a, ha, h.2 (d.sub ha)⟩, b, hb, h.2 (d.symm.sub hb)⟩⟩
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (safe_nhds H x)
  let U := Metric.ball x (r/3)
  have hx : x ∈ U := Metric.mem_ball_self (by positivity)
  suffices ∃ y, dist x y = 1 ∧ y ∈ closure (centers H c p U) from
    this.imp fun _ h => ⟨h.1, U, Metric.isOpen_ball, hx, h.2⟩
  by_contra hn
  obtain ⟨w, ⟨hwa, z, hz, hd⟩, hw, hfree⟩ := (hs.and_eventually
    ((Metric.isOpen_ball.eventually_mem hx).and (eventually_unit_free isClosed_closure hn))).exists
  exact hfree z (subset_closure (center_of d (fun _ hw => hr' hw) hz hd hw
    ⟨a, ha, H.mem_M.mpr (interior_subset hwa)⟩)) hd

private lemma to_arc (hcx : c ∈ H.M x) (h : CenterLim H x c p y) : H.ArcData x c p y := by
  obtain ⟨hd, U, oU, hx, hcl⟩ := h
  have hf := mem_closure_iff_frequently.mp hcl
  refine ⟨hd, H.mem_M.mpr (closure_minimal (fun _ hz => interior_subset hz.1)
    (H.closed c) hcl), ?_, ?_⟩
  · filter_upwards [oU.eventually_mem hx] with v hv hvd
    have ht : Tendsto (fun z => v - y + z) (𝓝 y) (𝓝 v) := by
      simpa only [sub_add_cancel, id_eq] using
        (tendsto_const_nhds (x := v-y)).add (tendsto_id (x := 𝓝 y))
    obtain ⟨z, hz, hv', hsub⟩ := (hf.and_eventually (ht.eventually
      ((oU.eventually_mem hv).and (H.eventually_M_subset v)))).exists
    have hd' : dist (v - y + z) z = 1 := by
      rw [dist_eq_norm, add_sub_cancel_right, ← dist_eq_norm, hvd]
    obtain ⟨a, ha⟩ := H.M_nonempty (v - y + z)
    exact ⟨a, hz.2 _ hv' hd' ha, hsub ha⟩
  · -- Foot on the stroke, using displacement parameter δ → 0.
    let δ (z : ℂ) := 1 - (dist z x)⁻¹
    rw [dist_comm] at hd
    have ht : Tendsto (fun z => dist z x) (𝓝 y) (𝓝 1) :=
      hd ▸ (tendsto_id.dist tendsto_const_nhds)
    have hδ : Tendsto δ (𝓝 y) (𝓝 0) := by
      simpa only [inv_one, sub_self] using
        (tendsto_const_nhds (x := 1)).sub (ht.inv₀ one_ne_zero)
    have hs : Tendsto (fun z => z-x) (𝓝 y) (𝓝 (y-x)) := tendsto_id.sub_const x
    have hv : Tendsto (fun z => x + δ z • (z-x)) (𝓝 y) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add (hδ.smul hs)
    intro hn
    obtain ⟨z, hz, hvU, hp, hbad⟩ := (hf.and_eventually ((hv.eventually (oU.eventually_mem hx)).and
      ((ht.eventually_const_lt zero_lt_one).and ((hδ.prodMk_nhds hs).eventually hn)))).exists
    have hdz : dist z (x + δ z • (z-x)) = 1 := by
      rw [dist_eq_norm, ← sub_sub]
      dsimp only [δ]
      rw [sub_smul, one_smul, sub_sub_cancel, norm_smul, ← dist_eq_norm,
        Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
    obtain ⟨a, ha⟩ := H.M_nonempty (x + δ z • (z-x))
    refine hbad ⟨?_, a, hz.2 _ hvU (by rwa [dist_comm]) ha, ha⟩
    intro he
    change δ z = 0 at he
    exact H.interior_dist_ne hz.1 (H.mem_M.mp hcx) (by simpa only [he, zero_smul, add_zero] using hdz)

private lemma no_cross (d : H.EdgeCut x c p q)
    {z : ℂ} (hy : H.ArcData x c p y) (hz : CenterLim H x c q z) (ht : y + ray t = x) :
    z = x + ray t := by
  have htend : Tendsto (fun s => y + ray s) (𝓝 t) (𝓝 x) :=
    ht ▸ (continuous_const.add continuous_ray).continuousAt
  have hne : z ≠ y := by
    intro eq
    subst y
    -- Otherwise an arc would lie in the cross dust.
    obtain ⟨V, hV, hdust⟩ := cross_dust d
    have he : ∀ᶠ s in 𝓝 t, z + ray s ∈ V ∩ (H.branchRegion p ∩ H.branchRegion q) := by
      filter_upwards [htend hV, htend.eventually hy.covered,
        htend.eventually (to_arc d.mem hz).covered] with s hs hp hq
      exact ⟨hs, hp (dist_add_ray' ..), hq (dist_add_ray' ..)⟩
    obtain ⟨_, hco, hc, hnt, hK, -⟩ := unit_arc_continuum he
    exact (not_subsingleton_iff.mpr hnt) (hdust hK hco hc)
  obtain ⟨hd, U, oU, hx, hcl⟩ := hz
  by_contra hn
  -- If not antipodal, approximating strokes intersect the limiting arc.

  have he : ∀ᶠ s in 𝓝 t, y + ray s ∈ U ∩ H.branchRegion p := by
    filter_upwards [htend (oU.mem_nhds hx), htend.eventually hy.covered] with s hs hp
    exact ⟨hs, hp (dist_add_ray' ..)⟩
  obtain ⟨K, -, hc, -, hK, hk⟩ := unit_arc_continuum he
  obtain ⟨hf, hg⟩ := @arc_straddles y z 1 t one_ne_zero (by rwa [one_smul, ht])
    (by simpa) (by rwa [add_smul, one_smul, ← add_assoc, ht])
  simp only [one_smul] at hf hg
  obtain ⟨u, hu, huK⟩ := (hf.and_eventually hk).exists
  obtain ⟨v, hv, hvK⟩ := (hg.and_eventually hk).exists
  have hu' : ∀ᶠ z' in 𝓝 z, dist (y + ray u) z' < 1 :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds hu
  have hv' : ∀ᶠ z' in 𝓝 z, 1 < dist (y + ray v) z' :=
    (isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds hv
  obtain ⟨z', hz', hz'u, hz'v⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually
    (hu'.and hv')).exists
  obtain ⟨w, hw, hdw⟩ := hc.intermediate_value huK hvK (f := fun w => dist w z') (by fun_prop)
    ⟨hz'u.le, hz'v.le⟩
  obtain ⟨hwU, a, ha, hwa⟩ := hK hw
  exact Finset.disjoint_left.mp d.disj ha (hz'.2 w hwU hdw hwa)

lemma arcs [H.Good] (d : H.EdgeCut x c p q) :
    ∃ t, H.ArcData x c p (x - ray t) ∧ H.ArcData x c q (x + ray t) := by
  obtain ⟨y, hy⟩ := exists_lim d
  obtain ⟨z, hz⟩ := exists_lim d.symm
  obtain ⟨t, ht⟩ := exists_add_ray_eq (show dist y x = 1 by rw [dist_comm]; exact hy.1)
  obtain rfl := no_cross d (to_arc d.mem hy) hz ht
  obtain rfl : y = x - ray t := eq_sub_of_add_eq ht
  exact ⟨t, to_arc d.mem hy, to_arc d.mem hz⟩

end EdgeCut

end OAI.Geometry.PlaneColoring.Cover
