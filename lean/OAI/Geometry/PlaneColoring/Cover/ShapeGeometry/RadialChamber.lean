module

public import OAI.Geometry.PlaneColoring.Cover.ShapeGeometry.RadialRegions

/-!
# Radial chambers

Construct pods without invoking a Jordan theorem. We have a "frame": a base circle
and two leg circles, with a closed XOR region on prescribed sides of all three.
We are given a short arc on the base circle in this region. The two leg arcs
(in this file, treated via the union of both) connect its tips in the region
along leg circles. Define K to consist of the portion of the XOR region projecting
to this base arc; we show its boundary is precisely the arcs and it has connected
dense interior relative to K (that is, the ordinary interior is connected and
dense in K). We include the "chamber full" properties.
-/

@[expose] public section
noncomputable section

open Set Filter _root_.Topology

namespace OAI.Geometry.PlaneColoring.Cover.ShapeGeometry

/-- An abstract frame with base arc and the union of legs, denoted roof.
`span` is the latter minus its tips (technically, it suffices to have a dense
subset there). -/
structure Chamber extends Frame where
  i : Bool
  a : ShortArc
  roof : Set ℂ
  span : Set ℂ
  base_region : a.trace x ⊆ toFrame.region i
  tips (b) : a.tip x b ∈ roof
  roof_region : roof ⊆ toFrame.region i
  roof_leg {z} : z ∈ roof → toFrame.OnLeg z
  compact_roof : IsCompact roof
  span_away {z} : z ∈ span → dist z x ≠ 1
  span_conn : IsConnected span
  span_closure : closure span = roof

/-- Connected subset of arc with both tips is the whole arc. -/
lemma arc_whole (a : ShortArc) {x : ℂ} {L : Set ℂ}
    (h : IsPreconnected L) (hL : L ⊆ a.trace x) (tips : ∀ b, a.tip x b ∈ L) :
    a.trace x ⊆ L := by
  rintro _ ⟨t,⟨tl,tr⟩,rfl⟩
  let f := fun t => x + ray t
  have cl (p q) : IsClosed (f '' Icc p q) :=
    (isCompact_Icc.image (continuous_const.add continuous_ray)).isClosed
  have sub : L ⊆ f '' Icc a.start t ∪ f '' Icc t a.stop := by
    intro z hz
    obtain ⟨s,⟨sl,sr⟩,rfl⟩ := hL hz
    rcases le_total s t with st|ts
    · exact .inl ⟨s,⟨sl,st⟩,rfl⟩
    · exact .inr ⟨s,⟨ts,sr⟩,rfl⟩
  obtain ⟨_,hz,⟨p,⟨pl,pt⟩,rfl⟩,q,⟨tq,qr⟩,eq⟩ :=
    isPreconnected_closed_iff.mp h _ _ (cl ..) (cl ..) sub
      ⟨_,tips false,a.start,⟨le_rfl,tl⟩,rfl⟩ ⟨_,tips true,a.stop,⟨tr,le_rfl⟩,rfl⟩
  obtain rfl := a.injOn_ray x ⟨tl.trans tq,qr⟩ ⟨pl,pt.trans tr⟩ eq
  exact pt.antisymm tq ▸ hz

namespace Chamber

variable (C : Chamber) {y z : ℂ}

def K : Set ℂ :=
  {z | z ∈ C.region C.i ∧ C.baseProj z ∈ C.a.trace C.x}

lemma base_sphere (hz : z ∈ C.a.trace C.x) : dist z C.x = 1 :=
  (dist_comm _ _).trans (C.a.dist_mem hz)

lemma base_K : C.a.trace C.x ⊆ C.K := fun _ hz =>
  ⟨C.base_region hz, by rw [C.fix_proj (C.base_sphere hz)]; exact hz⟩

/-- On the base circle, an interior angle between admissible angles less than
1 apart cannot also be on a leg circle. -/
private lemma no_leg {p q t : ℝ} (hp : C.x + ray p ∈ C.region C.i)
    (hq : C.x + ray q ∈ C.region C.i) (hl : p < t) (hr : t < q) (len : q - p < 1) :
    ¬ C.OnLeg (C.x + ray t) := by
  rintro ⟨b,h⟩
  exact side_ne (cap_side (C.ne b) (C.lt b).le (hp.2 b) (hq.2 b) hl hr len) h

private lemma angle_interval {t : ℝ} (tl : C.a.stop - 1 < t) (tr : t < C.a.start + 1)
    (h : C.x + ray t ∈ C.region C.i) : t ∈ Icc C.a.start C.a.stop := by
  have hl : C.x + ray C.a.start ∈ C.region C.i := C.roof_region (C.tips false)
  have hr : C.x + ray C.a.stop ∈ C.region C.i := C.roof_region (C.tips true)
  exact ⟨le_of_not_gt fun g => C.no_leg h hr g C.a.lt (by linarith only [tl])
      (C.roof_leg (C.tips false)),
    le_of_not_gt fun g => C.no_leg hl h C.a.lt g (by linarith only [tr])
      (C.roof_leg (C.tips true))⟩

private def allowed : Set ℂ :=
  C.region C.i ∩ {z | dist z C.x = 1}

private lemma proj_allowed (hz : z ∈ C.region C.i) : C.baseProj z ∈ C.allowed :=
  ⟨C.proj_region hz,C.dist_proj hz⟩

private lemma local_allowed (hz : z ∈ C.a.trace C.x) :
    ∀ᶠ y in 𝓝 z, y ∈ C.allowed → y ∈ C.a.trace C.x := by
  obtain ⟨t,⟨tl,tr⟩,rfl⟩ := hz
  have ht : ∀ᶠ s in 𝓝 t, C.x + ray s ∈ C.region C.i → C.x + ray s ∈ C.a.trace C.x := by
    have len : C.a.stop < C.a.start + 1 := by
      unfold ShortArc.stop; linarith only [C.a.short]
    have hm : t ∈ Ioo (C.a.stop - 1) (C.a.start + 1) :=
      ⟨by linarith only [tl,len], tr.trans_lt len⟩
    exact (isOpen_Ioo.eventually_mem hm).mono
      fun s hs h => ⟨s,C.angle_interval hs.1 hs.2 h,rfl⟩
  have g : ∀ᶠ u in 𝓝 (ray t), ‖u‖ = 1 →
      C.x + u ∈ C.region C.i → C.x + u ∈ C.a.trace C.x := by
    change ∀ᶠ u in 𝓝 (ray t), u ∈ {z : ℂ | ‖z‖ = 1} → _
    rw [← eventually_nhdsWithin_iff, ← map_ray_nhds]
    exact ht
  have m : Tendsto (fun y => y - C.x) (𝓝 (C.x + ray t)) (𝓝 (ray t)) := by
    simpa using (tendsto_id (α := ℂ) (x := 𝓝 (C.x + ray t))).sub_const C.x
  filter_upwards [m.eventually g] with y h hy
  rw [add_sub_cancel] at h
  exact h (by rw [← dist_eq_norm]; exact hy.2) hy.1

private lemma fill_allowed {L : Set ℂ} (hl : IsPreconnected L) (hs : L ⊆ C.allowed)
    (hn : (L ∩ C.a.trace C.x).Nonempty) : L ⊆ C.a.trace C.x :=
  propagate hl hn (C.a.isCompact_trace _).isClosed fun _ _ hz =>
    (C.local_allowed hz).mono fun _ h hy => h (hs hy)

lemma local_region (hz : z ∈ C.K) : ∀ᶠ y in 𝓝 z, y ∈ C.region C.i → y ∈ C.K :=
  ((C.continuous_proj hz.1).eventually (C.local_allowed hz.2)).mono
    fun _ h hy => ⟨hy,h (C.proj_allowed hy)⟩

lemma interior_iff (hz : z ∈ C.K) : z ∈ interior C.K ↔ z ∈ C.core C.i := by
  rw [← C.interior_region]
  refine ⟨fun h => interior_mono (fun _ h => h.1 : C.K ⊆ C.region C.i) h, ?_⟩
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds]
  exact fun h => (eventually_mem_set.mpr h).mp (C.local_region hz)

lemma connected_roof : IsConnected C.roof := C.span_closure ▸ C.span_conn.closure

lemma roof_proj : C.baseProj '' C.roof = C.a.trace C.x := by
  have hc : IsPreconnected (C.baseProj '' C.roof) :=
    C.connected_roof.2.image _
      fun _ hz => (C.continuous_proj (C.roof_region hz)).continuousWithinAt
  have tips (b) : C.a.tip C.x b ∈ C.baseProj '' C.roof :=
    ⟨_, C.tips b, C.fix_proj (C.base_sphere (C.a.tip_mem ..))⟩
  have hs : C.baseProj '' C.roof ⊆ C.allowed :=
    image_subset_iff.mpr fun _ hz => C.proj_allowed (C.roof_region hz)
  have g := C.fill_allowed hc hs ⟨_,tips false,C.a.tip_mem _ _⟩
  exact Set.Subset.antisymm g (arc_whole _ hc g tips)

lemma roof_K (hz : z ∈ C.roof) : z ∈ C.K :=
  ⟨C.roof_region hz,C.roof_proj ▸ mem_image_of_mem _ hz⟩

lemma from_roof (hz : z ∈ C.K) : ∃ y ∈ C.roof, z ∈ segment ℝ y (C.baseProj y) := by
  obtain ⟨y,hy,e⟩ := (C.roof_proj.symm ▸ hz.2 : C.baseProj z ∈ C.baseProj '' C.roof)
  exact ⟨y,hy,C.leg_segment (C.roof_region hy) (C.roof_leg hy) hz.1 e.symm⟩

lemma drag_K (hz : z ∈ C.K) (hy : y ∈ segment ℝ z (C.baseProj z)) : y ∈ C.K := by
  obtain ⟨m,e,_⟩ := C.drag hz.1 hy
  exact ⟨m, e.symm ▸ hz.2⟩

open AffineMap

private def sweep (p : ℂ × ℝ) : ℂ := lineMap p.1 (C.baseProj p.1) p.2

private lemma continuous_sweep : ContinuousOn C.sweep (C.roof ×ˢ Icc 0 1) := by
  intro p hp
  have h : ContinuousAt (fun a : ℂ × ℝ => C.baseProj a.1) p :=
    (C.continuous_proj (C.roof_region hp.1)).comp continuousAt_fst
  apply ContinuousAt.continuousWithinAt
  unfold sweep
  simp only [lineMap_apply_module]
  exact ((continuousAt_const.sub continuousAt_snd).smul continuousAt_fst).add
    (continuousAt_snd.smul h)

private lemma image_sweep : C.sweep '' (C.roof ×ˢ Icc 0 1) = C.K := by
  ext z
  constructor
  · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
    refine C.drag_K (C.roof_K (z:=y) hy) ?_
    rw [segment_eq_image_lineMap]
    exact ⟨t,ht,rfl⟩
  · intro hz
    obtain ⟨y,hy,m⟩ := C.from_roof hz
    rw [segment_eq_image_lineMap] at m
    obtain ⟨t,ht,e⟩ := m
    exact ⟨(y,t),⟨hy,ht⟩,e⟩

lemma compact_K : IsCompact C.K := by
  rw [← C.image_sweep]
  exact (C.compact_roof.prod isCompact_Icc).image_of_continuousOn C.continuous_sweep

private lemma inside : ∃ A, IsConnected A ∧ A ⊆ interior C.K ∧ C.K ⊆ closure A := by
  have sub : C.span ⊆ C.roof := C.span_closure ▸ subset_closure
  let D := C.span ×ˢ Ioo (0:ℝ) 1
  have cl : closure D = C.roof ×ˢ Icc 0 1 := by
    unfold D
    rw [closure_prod_eq, C.span_closure, closure_Ioo zero_ne_one]
  have f : ContinuousOn C.sweep (closure D) := cl.symm ▸ C.continuous_sweep
  refine ⟨C.sweep '' D, (C.span_conn.prod (isConnected_Ioo zero_lt_one)).image _
    (f.mono subset_closure), ?_, ?_⟩
  · rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
    have zk : z ∈ C.K := C.roof_K (sub hz)
    have ne : z ≠ C.baseProj z := by
      intro e
      exact C.span_away hz (by rw [e]; exact C.dist_proj zk.1)
    have m : C.sweep (z,t) ∈ openSegment ℝ z (C.baseProj z) := by
      rw [openSegment_eq_image_lineMap]; exact ⟨t,ht,rfl⟩
    exact (C.interior_iff (C.drag_K zk (openSegment_subset_segment _ _ _ m))).mpr
      (C.drag_open zk.1 ne m)
  · rw [← C.image_sweep, ← cl]
    exact f.image_closure

lemma connected_interior : IsConnected (interior C.K) := by
  obtain ⟨_,c,s,d⟩ := C.inside
  exact c.subset_closure s (interior_subset.trans d)

lemma regular : closure (interior C.K) = C.K := by
  obtain ⟨_,_,s,d⟩ := C.inside
  exact Set.Subset.antisymm (closure_minimal interior_subset C.compact_K.isClosed)
    (d.trans (closure_mono s))

lemma tight_base (hz : z ∈ C.K) (d : dist z C.x = 1) : z ∈ C.a.trace C.x := by
  have := hz.2
  rwa [C.fix_proj d] at this

lemma tight_leg (hz : z ∈ C.K) (d : C.OnLeg z) : z ∈ C.roof := by
  obtain ⟨y,hy,m⟩ := C.from_roof hz
  exact (C.end_of_leg (C.roof_region hy) m d).symm ▸ hy

lemma frontier_K : frontier C.K = C.a.trace C.x ∪ C.roof := by
  ext z
  constructor
  · intro f
    have hz := C.compact_K.isClosed.frontier_subset f
    by_cases b : dist z C.x = 1
    · exact .inl (C.tight_base hz b)
    by_cases l : C.OnLeg z
    · exact .inr (C.tight_leg hz l)
    have core : z ∈ C.core C.i := C.mem_core.mpr ⟨side_iff.mpr ⟨hz.1.1, b⟩,
      fun t => side_iff.mpr ⟨hz.1.2 t, fun d => l ⟨t,d⟩⟩⟩
    exact (f.2 ((C.interior_iff hz).mpr core)).elim
  · intro h
    have hz := h.elim (fun g => C.base_K g) C.roof_K
    refine ⟨subset_closure hz, fun g => ?_⟩
    obtain ⟨b,l⟩ := C.mem_core.mp ((C.interior_iff hz).mp g)
    rcases h with h|h
    · exact side_ne b (C.base_sphere h)
    · obtain ⟨t,d⟩ := C.roof_leg h
      exact side_ne (l t) d

lemma connected_frontier : IsConnected (frontier C.K) := by
  rw [C.frontier_K]
  exact IsConnected.union ⟨_,C.a.tip_mem C.x false,C.tips false⟩
    (C.a.isConnected_trace _) C.connected_roof

/-! If type-I pattern exists, all allowed base directions are on the base arc.
For type II we cut the angular coordinate at a forbidden direction obtained by
projecting a type-I point. -/

private lemma allowed_true (hi : C.i = true) : C.allowed ⊆ C.a.trace C.x := by
  intro z hz
  refine cap_tips (K := C.region C.i) (fun b => ?_) hz.1 hz.2
  have s := C.tips b
  obtain ⟨t,d⟩ := C.roof_leg s
  exact ⟨C.roof_region s, C.base_sphere (C.a.tip_mem ..),
    C.u t,C.ne t,fun _ h => (by rw [hi] at h; exact h.2 t),d⟩

private lemma allowed_false (hi : C.i = false) (hne : (C.core true).Nonempty) :
    C.allowed ⊆ C.a.trace C.x := by
  obtain ⟨w,hw⟩ := hne
  have m := C.core_region hw
  have hd := C.dist_proj m
  have ne : C.baseProj w ≠ w :=
    fun e => side_ne (C.mem_core.mp hw).1 (by rw [e] at hd; exact hd)
  obtain ⟨p,ep⟩ := exists_add_ray_eq ((dist_comm _ _).trans hd)
  have pole (b) : dist (C.x + ray p) (C.u b) < 1 := by
    rw [ep]
    exact (C.drag m (right_mem_segment ..)).2.2 ne b
  have far {z} (hz : z ∈ C.allowed) (b) : 1 ≤ dist z (C.u b) := by
    have := hz.1.2 b
    rw [hi] at this
    exact this
  let f := fun q => C.x + ray q
  let D := Ioo p (p+6) ∩ f ⁻¹' C.allowed
  have eq : f '' D = C.allowed := by
    refine Set.Subset.antisymm (image_subset_iff.mpr inter_subset_right) ?_
    intro z hz
    obtain ⟨q,⟨ql,qr⟩,e⟩ := exists_ray_eq_Ico p ((dist_eq_norm z C.x).symm.trans hz.2)
    have eq : C.x + ray q = z := by rw [e, add_sub_cancel]
    have : p < q := ql.lt_of_ne (by
      rintro rfl
      exact (pole false).not_ge (eq.symm ▸ far hz false))
    subst z
    exact ⟨q, ⟨⟨this,qr⟩,hz⟩,rfl⟩
  have ord : D.OrdConnected := by
    rw [ordConnected_iff]
    intro q hq r hr _ t ht
    rcases ht.1.eq_or_lt with rfl|qt
    · exact hq
    rcases ht.2.eq_or_lt with rfl|tr
    · exact hr
    refine ⟨⟨hq.1.1.trans qt,tr.trans hr.1.2⟩, ?_⟩
    change C.x + ray t ∈ C.allowed
    refine ⟨⟨side_eq (dist_add_ray' ..), fun b => ?_⟩, dist_add_ray' ..⟩
    rw [hi]
    change 1 ≤ dist _ _
    by_contra! g
    by_cases short : t - p ≤ 3
    · have h := middle_mk C.x hq.1.1 qt short
      exact (h.disk (C.ne b) (pole b).le g.le).not_ge (far hq.2 b)
    · have h := middle_mk C.x tr hr.1.2 (by linarith only [short])
      rw [ray_add_six] at h
      exact (h.disk (C.ne b) g.le (pole b).le).not_ge (far hr.2 b)
  have hc : IsPreconnected C.allowed :=
    eq ▸ ord.isPreconnected.image _ (continuous_const.add continuous_ray).continuousOn
  obtain ⟨z,hz⟩ := (C.a.isConnected_trace C.x).nonempty
  exact C.fill_allowed hc Subset.rfl ⟨z,⟨C.base_region hz,C.base_sphere hz⟩,hz⟩

lemma full (h : (C.core true).Nonempty) : C.core C.i ⊆ interior C.K := by
  intro z hz
  have sub : C.allowed ⊆ C.a.trace C.x := by
    cases hi : C.i
    · exact C.allowed_false hi h
    · exact C.allowed_true hi
  have m := C.core_region hz
  exact (C.interior_iff ⟨m,sub (C.proj_allowed m)⟩).mpr hz

end Chamber
end OAI.Geometry.PlaneColoring.Cover.ShapeGeometry
