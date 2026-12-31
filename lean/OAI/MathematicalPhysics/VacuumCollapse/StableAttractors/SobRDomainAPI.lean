module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRHGeom

/-!
# Inward cones: elementary geometry

See also `Domains` (examples, unique differentiation, measure of the frontier).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s t : Set E} {x v : E} {s' : Set F} {x' v' : F} {δ ε : ℝ}

namespace InwardAt

theorem mono (h : InwardAt s x v δ) (hle : ε ≤ δ) : InwardAt s x v ε :=
  fun _ hy hyx _ hw _ ht => h _ hy (hyx.trans hle) _ (hw.trans hle) _ ⟨ht.1, ht.2.trans hle⟩

theorem move (h : InwardAt s x v δ) {x₁ v₁ : E}
    (hx : ε + dist x₁ x ≤ δ) (hv : ε + dist v₁ v ≤ δ) :
    InwardAt s x₁ v₁ ε :=
  fun _ hy hyx _ hw _ ht => h _ hy
    ((dist_triangle ..).trans ((add_le_add_left hyx _).trans hx)) _
    ((dist_triangle ..).trans ((add_le_add_left hw _).trans hv)) _
    ⟨ht.1, ht.2.trans ((le_add_of_nonneg_right dist_nonneg).trans hx)⟩

theorem inward (h : InwardAt s x v δ) (hδ : 0 < δ) : Inward s x v :=
  ⟨δ, hδ, h⟩

/-- To check the closed-to-open condition, it suffices to stay within the set,
with any strictly larger parameters. -/
theorem of_mem (hle : ε < δ)
    (h : ∀ y ∈ s, dist y x < δ → ∀ w, dist w v < δ →
      ∀ a ∈ Ioo (0 : ℝ) δ, y + a • w ∈ s) :
    InwardAt s x v ε := by
  intro y hy hyx w hw a ha
  let V (z p : E) := a⁻¹ • (p - z)
  have hh : ∀ᶠ z in 𝓝 y, dist z x < δ ∧ dist (V z (y+a • w)) v < δ := by
    refine (Metric.isOpen_ball.eventually_mem (hyx.trans_lt hle)).and ?_
    have hc : Continuous (fun z => V z (y + a • w)) :=
      continuous_const.smul (continuous_const.sub continuous_id)
    refine hc.continuousAt.eventually (Metric.isOpen_ball.eventually_mem ?_)
    simpa [V, inv_smul_smul₀ ha.1.ne'] using hw.trans_lt hle
  obtain ⟨z, ⟨hzx, hz⟩, hzs⟩ := mem_closure_iff_nhds.mp hy _ hh
  have hc : Continuous (V z) := continuous_const.smul (continuous_id.sub continuous_const)
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hc.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hz)] with p hp
  simpa [V, smul_inv_smul₀ ha.1.ne'] using
    h z hzs hzx (V z p) hp a ⟨ha.1, ha.2.trans_lt hle⟩

theorem sandwich (h : InwardAt s x v δ) (hi : interior s ⊆ t) (ht : t ⊆ closure s) :
    InwardAt t x v δ :=
  fun y hy hyx w hw a ha => interior_maximal hi isOpen_interior
    (h y (closure_minimal ht isClosed_closure hy) hyx w hw a ha)

theorem inter (h : InwardAt s x v δ) (ht : InwardAt t x v δ) :
    InwardAt (s ∩ t) x v δ := by
  intro y hy hyx w hw a ha
  rw [interior_inter]
  exact ⟨h y (closure_mono inter_subset_left hy) hyx w hw a ha,
    ht y (closure_mono inter_subset_right hy) hyx w hw a ha⟩

theorem union (h : InwardAt s x v δ) (ht : InwardAt t x v δ) :
    InwardAt (s ∪ t) x v δ := by
  intro y hy hyx w hw a ha
  rw [closure_union] at hy
  exact hy.elim
    (fun hs => interior_mono subset_union_left (h y hs hyx w hw a ha))
    (fun hs => interior_mono subset_union_right (ht y hs hyx w hw a ha))

theorem prod (h : InwardAt s x v δ) (h' : InwardAt s' x' v' δ) :
    InwardAt (s ×ˢ s') (x, x') (v, v') δ := by
  intro y hy hyx w hw a ha
  rw [closure_prod_eq] at hy
  rw [Prod.dist_eq, max_le_iff] at hyx hw
  rw [interior_prod_eq]
  exact ⟨h _ hy.1 hyx.1 _ hw.1 _ ha, h' _ hy.2 hyx.2 _ hw.2 _ ha⟩

theorem compl (h : InwardAt s x v δ)
    (hεδ : ε ≤ δ) (he : ε + ε * (ε + ‖v‖) ≤ δ) :
    InwardAt sᶜ x (-v) ε := by
  intro y hy hyx w hw a ha
  rw [interior_compl]
  intro ht
  rw [closure_compl] at hy
  have hn : ‖w‖ ≤ ε + ‖v‖ := by
    simpa using (dist_triangle w (-v) 0).trans (add_le_add_left hw _)
  have hd : dist (y + a • w) x ≤ δ := by
    refine (dist_triangle _ y _).trans ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1.le, add_comm]
    exact (add_le_add hyx (mul_le_mul ha.2 hn (norm_nonneg _) (ha.1.le.trans ha.2))).trans he
  have hw' : dist (-w) v ≤ δ := by simpa using (dist_neg_neg w (-v)).le.trans (hw.trans hεδ)
  apply hy
  simpa using h _ ht hd (-w) hw' a ⟨ha.1, ha.2.trans hεδ⟩

end InwardAt

/-- Qualitative cone condition in product neighborhoods, testing membership
rather than closure/interior. -/
theorem inward_iff_eventually :
    Inward s x v ↔
      ∀ᶠ p : E × E × ℝ in 𝓝 (x, v, 0), 0 < p.2.2 → p.1 ∈ s → p.1 + p.2.2 • p.2.1 ∈ s := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    filter_upwards [Metric.closedBall_mem_nhds (x, v, (0 : ℝ)) hδ] with ⟨y, w, a⟩ hp ha hy
    have hp' : dist y x ≤ δ ∧ dist w v ≤ δ ∧ a ≤ δ := by
      change 0 < a at ha
      simpa [Metric.mem_closedBall, Prod.dist_eq, abs_of_pos ha] using hp
    exact interior_subset (h y (subset_closure hy) hp'.1 w hp'.2.1 a ⟨ha, hp'.2.2⟩)
  · intro he
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp he
    refine ⟨δ/2, half_pos hδ, InwardAt.of_mem (half_lt_self hδ) ?_⟩
    intro y hy hyx w hw a ha
    exact h (a := (y, w, a)) (by
      simpa [Metric.mem_ball, Prod.dist_eq, abs_of_pos ha.1, hyx, hw] using ha.2) ha.1 hy

private theorem shift_lim (x v : E) :
    Tendsto (fun p : E × E × ℝ => p.1 + p.2.2 • p.2.1) (𝓝 (x, v, 0)) (𝓝 x) := by
  have h : Continuous (fun p : E × E × ℝ => p.1 + p.2.2 • p.2.1) :=
    continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)
  simpa using h.tendsto (x, v, 0)

namespace Inward

theorem eventually (h : Inward s x v) :
    ∀ᶠ p in 𝓝 (x, v), Inward s p.1 p.2 := by
  obtain ⟨δ, hδ, h⟩ := h
  filter_upwards [Metric.closedBall_mem_nhds (x, v) (half_pos hδ)] with p hp
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hp
  exact ⟨δ/2, half_pos hδ, h.move
    ((add_le_add_right hp.1 _).trans (add_halves δ).le)
    ((add_le_add_right hp.2 _).trans (add_halves δ).le)⟩

theorem congr (h : Inward s x v) (he : ∀ᶠ y in 𝓝 x, y ∈ s ↔ y ∈ t) :
    Inward t x v := by
  rw [inward_iff_eventually] at h ⊢
  have hf : Tendsto Prod.fst (𝓝 (x, v, (0 : ℝ))) (𝓝 x) := continuous_fst.continuousAt
  filter_upwards [h, hf.eventually he, (shift_lim x v).eventually he] with _ hs h1 h2 ha hy
  exact h2.mp (hs ha (h1.mpr hy))

theorem sandwich (h : Inward s x v) (hi : interior s ⊆ t) (ht : t ⊆ closure s) :
    Inward t x v := h.elim fun _ ⟨hp, h⟩ => ⟨_, hp, h.sandwich hi ht⟩

theorem inter (h : Inward s x v) (h' : Inward t x v) :
    Inward (s ∩ t) x v := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨ε, hε, h'⟩ := h'
  exact ⟨_, lt_min hδ hε, (h.mono (min_le_left ..)).inter (h'.mono (min_le_right ..))⟩

theorem union (h : Inward s x v) (h' : Inward t x v) :
    Inward (s ∪ t) x v := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨ε, hε, h'⟩ := h'
  exact ⟨_, lt_min hδ hε, (h.mono (min_le_left ..)).union (h'.mono (min_le_right ..))⟩

theorem prod (h : Inward s x v) (h' : Inward s' x' v') :
    Inward (s ×ˢ s') (x, x') (v, v') := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨ε, hε, h'⟩ := h'
  exact ⟨_, lt_min hδ hε, (h.mono (min_le_left ..)).prod (h'.mono (min_le_right ..))⟩

theorem compl (h : Inward s x v) : Inward sᶜ x (-v) := by
  rw [inward_iff_eventually] at h ⊢
  have hm : Tendsto (fun p : E × E × ℝ => (p.1 + p.2.2 • p.2.1, -p.2.1, p.2.2))
      (𝓝 (x, -v, 0)) (𝓝 (x, v, 0)) := by
    have hc : Continuous (fun p : E × E × ℝ => (-p.2.1, p.2.2)) :=
      continuous_snd.fst.neg.prodMk continuous_snd.snd
    simpa using (shift_lim x (-v)).prodMk_nhds (hc.tendsto _)
  filter_upwards [hm.eventually h] with p hp ha hy ht
  exact hy (by simpa using hp ha ht)

theorem of_mem_interior (hx : x ∈ interior s) : Inward s x v :=
  inward_iff_eventually.mpr (((shift_lim x v).eventually
    (mem_interior_iff_mem_nhds.mp hx)).mono fun _ h _ _ => h)

theorem of_notMem_closure (hx : x ∉ closure s) : Inward s x v := by
  have hx' : x ∈ interior sᶜ := by rwa [interior_compl]
  simpa using (of_mem_interior (v := -v) hx').compl

theorem of_notMem_frontier (hx : x ∉ frontier s) : Inward s x v :=
  (em _).elim of_mem_interior (fun h => of_notMem_closure (fun hc => hx ⟨hc, h⟩))

theorem smul (h : Inward s x v) {r : ℝ} (hr : 0 < r) : Inward s x (r • v) := by
  rw [inward_iff_eventually] at h ⊢
  have hm : Tendsto (fun p : E × E × ℝ => (p.1, r⁻¹ • p.2.1, p.2.2 * r))
      (𝓝 (x, r • v, 0)) (𝓝 (x, v, 0)) := by
    have hc : Continuous (fun p : E × E × ℝ => (p.1, r⁻¹ • p.2.1, p.2.2 * r)) :=
      continuous_fst.prodMk ((continuous_const.smul continuous_snd.fst).prodMk
        (continuous_snd.snd.mul continuous_const))
    simpa only [inv_smul_smul₀ hr.ne', zero_mul] using hc.tendsto (x, r • v, 0)
  filter_upwards [hm.eventually h] with p hp ha hy
  simpa only [mul_smul, smul_inv_smul₀ hr.ne'] using hp (mul_pos ha hr) hy

theorem add (h : Inward s x v) {w : E} (hw : Inward s x w) :
    Inward s x (v+w) := by
  rw [inward_iff_eventually] at h hw ⊢
  let l := 𝓝 (x, v+w, (0 : ℝ))
  have h1 : Tendsto (fun p => (p.1, v, p.2.2)) l (𝓝 (x, v, 0)) :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd)).tendsto _
  have h2 : Tendsto (fun p => (p.1 + p.2.2 • v, -v + p.2.1, p.2.2)) l (𝓝 (x, w, 0)) := by
    have hc : Continuous (fun p : E × E × ℝ => (p.1 + p.2.2 • v, -v + p.2.1, p.2.2)) :=
      (continuous_fst.add (continuous_snd.snd.smul continuous_const)).prodMk
        ((continuous_const.add continuous_snd.fst).prodMk continuous_snd.snd)
    simpa using hc.tendsto (x, v+w, 0)
  filter_upwards [h1.eventually h, h2.eventually hw] with p hp hp' ha hy
  simpa [smul_add, add_assoc] using hp' ha (hp ha hy)

theorem ray (h : Inward s x v) (hx : x ∈ closure s) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), x + a • v ∈ interior s := by
  obtain ⟨δ, hδ, h⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hδ] with a ha
  exact h x hx (by simpa using hδ.le) v (by simpa using hδ.le) a ha

end Inward

namespace LipDomain

theorem of_frontier (h : ∀ x ∈ frontier s, ∃ v, Inward s x v) : LipDomain s := by
  intro x _
  by_cases hx : x ∈ frontier s
  · exact h x hx
  exact ⟨0, .of_notMem_frontier hx⟩

theorem exists_inward (h : LipDomain s) (x) : ∃ v, ‖v‖ ≤ 1 ∧ Inward s x v := by
  by_cases hx : x ∈ closure s
  · obtain ⟨v, hv⟩ := h x hx
    have hp : 0 < 1 + ‖v‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
    refine ⟨_, ?_, hv.smul (inv_pos.mpr hp)⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_le_iff₀ hp, mul_one]
    exact le_add_of_nonneg_left zero_le_one
  exact ⟨0, by simp, .of_notMem_closure hx⟩

theorem closure_interior (h : LipDomain s) : closure (interior s) = closure s := by
  refine Subset.antisymm (closure_mono interior_subset) fun x hx => ?_
  obtain ⟨v, hv⟩ := h x hx
  have hc : Continuous (fun a : ℝ => x + a • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun a : ℝ => x + a • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact mem_closure_of_tendsto ht (hv.ray hx)

theorem compl (h : LipDomain s) : LipDomain sᶜ := by
  intro x _
  obtain ⟨v, _, hv⟩ := h.exists_inward x
  exact ⟨_, hv.compl⟩

theorem interior_closure (h : LipDomain s) : interior (closure s) = interior s := by
  simpa only [interior_compl, closure_compl, compl_compl] using
    congrArg (fun t : Set E => tᶜ) h.compl.closure_interior

theorem prod (h : LipDomain s) (h' : LipDomain s') : LipDomain (s ×ˢ s') := by
  rintro ⟨x, x'⟩ _
  obtain ⟨v, _, hv⟩ := h.exists_inward x
  obtain ⟨v', _, hv'⟩ := h'.exists_inward x'
  exact ⟨_, hv.prod hv'⟩

theorem sandwich (h : LipDomain s) (hi : interior s ⊆ t) (ht : t ⊆ closure s) :
    LipDomain t := by
  intro x _
  obtain ⟨v, _, hv⟩ := h.exists_inward x
  exact ⟨_, hv.sandwich hi ht⟩

theorem interior_domain (h : LipDomain s) : LipDomain (interior s) :=
  h.sandwich Subset.rfl (interior_subset.trans subset_closure)

theorem closure_domain (h : LipDomain s) : LipDomain (closure s) :=
  h.sandwich (interior_subset.trans subset_closure) Subset.rfl

end LipDomain

namespace CommonCones

variable {S T : Set (Set E)}

theorem mono (h : CommonCones S δ) (hle : ε ≤ δ) : CommonCones S ε := by
  intro x
  obtain ⟨v, hn, hv⟩ := h x
  exact ⟨v, hn, fun s hs => (hv s hs).mono hle⟩

theorem subset (h : CommonCones S δ) (ht : T ⊆ S) : CommonCones T δ := by
  intro x
  obtain ⟨v, hn, hv⟩ := h x
  exact ⟨v, hn, fun s hs => hv s (ht hs)⟩

theorem lipDomain (h : CommonCones S δ) (hδ : 0 < δ) (hs : s ∈ S) : LipDomain s := by
  intro x _
  obtain ⟨v, _, hv⟩ := h x
  exact ⟨v, δ, hδ, hv s hs⟩

theorem sandwich (h : CommonCones S δ)
    (ht : ∀ t ∈ T, ∃ s ∈ S, interior s ⊆ t ∧ t ⊆ closure s) : CommonCones T δ := by
  intro x
  obtain ⟨v, hn, hv⟩ := h x
  refine ⟨v, hn, fun t ht' => ?_⟩
  obtain ⟨s, hs, hi, hc⟩ := ht t ht'
  exact (hv s hs).sandwich hi hc

theorem compl (h : CommonCones S δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    CommonCones ((·ᶜ) '' S) (δ/3) := by
  intro x
  obtain ⟨v, hn, hv⟩ := h x
  refine ⟨-v, by simpa using hn, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have he : δ/3 ≤ δ := by linarith only [hδ]
  apply (hv s hs).compl he
  have hb : δ/3 + ‖v‖ ≤ 2 := by linarith only [he.trans hδ', hn]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ δ/3 from by positivity)]

theorem prod {S' : Set (Set F)}
    (h : CommonCones S δ) (h' : CommonCones S' δ) :
    CommonCones (image2 Set.prod S S') δ := by
  rintro ⟨x, x'⟩
  obtain ⟨v, hn, hv⟩ := h x
  obtain ⟨v', hn', hv'⟩ := h' x'
  refine ⟨(v, v'), max_le hn hn', ?_⟩
  rintro _ ⟨s, hs, s', hs', rfl⟩
  exact (hv s hs).prod (hv' s' hs')

/-- Local-to-global criterion for families near a filter. All members under
consideration are contained in a fixed compact. -/
theorem exists_near {A : Type*} (l : Filter A) (s : A → Set E)
    {K : Set E} (hk : IsCompact K) (hb : ∀ᶠ i in l, s i ⊆ K)
    (h : ∀ x ∈ K, ∃ δ > (0 : ℝ), ∃ v, ‖v‖ ≤ 1 ∧ ∀ᶠ i in l, InwardAt (s i) x v δ) :
    ∃ ε > (0 : ℝ), ∃ u ∈ l, CommonCones (s '' u) ε := by
  have h' : ∀ x ∈ K, ∃ δ : ℝ, ∃ v, 0 < δ ∧ ‖v‖ ≤ 1 ∧ ∀ᶠ i in l, InwardAt (s i) x v δ := by
    intro x hx
    obtain ⟨δ, hδ, v, hv⟩ := h x hx
    exact ⟨δ, v, hδ, hv⟩
  choose! δ v hd hv he using h'
  obtain ⟨t, ht, hcover⟩ := hk.elim_nhds_subcover
    (fun x => Metric.ball x (δ x / 2)) (fun x hx => Metric.ball_mem_nhds _ (half_pos (hd x hx)))
  have hu : ∀ᶠ i in l, ∀ x ∈ t, InwardAt (s i) x (v x) (δ x) :=
    t.finite_toSet.eventually_all.mpr fun x hx => he x (ht x hx)
  have hs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ t, ε ≤ δ x / 4 :=
    t.finite_toSet.eventually_all.mpr fun x hx =>
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (div_pos (hd x (ht x hx)) (by norm_num)))
  obtain ⟨ε, hε, hsmall⟩ := ((eventually_mem_nhdsWithin).and hs).exists
  change 0 < ε at hε
  refine ⟨ε, hε, _, (hb.and hu), fun x => ?_⟩
  by_cases hx : ∃ y ∈ K, dist y x ≤ ε
  · obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
    change dist y z < δ z / 2 at hyz
    refine ⟨v z, hv z (ht z hz), ?_⟩
    rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
    apply (hi z hz).move
    · linarith only [dist_triangle x y z, dist_comm x y, hyx, hyz, hsmall z hz]
    · rw [dist_self]
      linarith only [hsmall z hz, hε]
  · refine ⟨0, by simp, ?_⟩
    rintro _ ⟨i, ⟨hi, _⟩, rfl⟩ y hy hyx
    exact (hx ⟨y, closure_minimal hi hk.isClosed hy, hyx⟩).elim

theorem exists_of_isCompact {K : Set E} (hk : IsCompact K) (hb : ∀ s ∈ S, s ⊆ K)
    (h : ∀ x ∈ K, ∃ δ > (0 : ℝ), ∃ v, ‖v‖ ≤ 1 ∧ ∀ s ∈ S, InwardAt s x v δ) :
    ∃ δ > (0 : ℝ), CommonCones S δ := by
  obtain ⟨δ, hδ, u, hu, hc⟩ := exists_near (𝓟 S) id hk hb h
  exact ⟨δ, hδ, hc.subset (fun s hs => ⟨s, hu hs, rfl⟩)⟩

end CommonCones

theorem LipDomain.commonCones_of_compact (h : LipDomain s)
    (hc : IsCompact (closure s)) : ∃ δ > (0 : ℝ), CommonCones {s} δ := by
  apply CommonCones.exists_of_isCompact hc (by simpa using (subset_closure (s := s)))
  intro x _
  obtain ⟨v, hn, δ, hδ, hv⟩ := h.exists_inward x
  exact ⟨δ, hδ, v, hn, by simpa using hv⟩

theorem LipDomain.commonCones [ProperSpace E] (h : LipDomain s)
    (hb : Bornology.IsBounded s) : ∃ δ > (0 : ℝ), CommonCones {s} δ :=
  h.commonCones_of_compact hb.isCompact_closure

namespace HGeom

variable {L : ℝ}

theorem pos (h : HGeom s L) : 0 < L := zero_lt_one.trans_le h.one_le

theorem lipDomain (h : HGeom s L) : LipDomain s :=
  h.cones.lipDomain (inv_pos.mpr h.pos) rfl

theorem isBounded (h : HGeom s L) : Bornology.IsBounded s :=
  isBounded_iff_forall_norm_le.mpr ⟨_, h.small⟩

theorem mono (h : HGeom s L) {L' : ℝ} (hle : L ≤ L') : HGeom s L' :=
  ⟨h.one_le.trans hle, fun x hx => (h.small x hx).trans hle,
    h.cones.mono (inv_anti₀ h.pos hle)⟩

theorem cones_at (h : HGeom s L) (x : E) :
    ∃ v, ‖v‖ ≤ 1 ∧ InwardAt s x v L⁻¹ := by
  simpa using h.cones x

theorem mk' (hL : 1 ≤ L) (hs : ∀ x ∈ s, ‖x‖ ≤ L)
    (hc : ∀ x, ∃ v, ‖v‖ ≤ 1 ∧ InwardAt s x v L⁻¹) : HGeom s L :=
  ⟨hL, hs, fun x => by simpa using hc x⟩

theorem sandwich (h : HGeom s L) (hi : interior s ⊆ t) (ht : t ⊆ closure s) :
    HGeom t L := by
  refine mk' h.one_le ?_ ?_
  · exact fun x hx => (isClosed_le continuous_norm continuous_const).closure_subset
      (closure_mono h.small (ht hx))
  · intro x
    obtain ⟨v, hn, hv⟩ := h.cones_at x
    exact ⟨v, hn, hv.sandwich hi ht⟩

theorem interior_domain (h : HGeom s L) : HGeom (interior s) L :=
  h.sandwich Subset.rfl (interior_subset.trans subset_closure)

theorem closure_domain (h : HGeom s L) : HGeom (closure s) L :=
  h.sandwich (interior_subset.trans subset_closure) Subset.rfl

theorem prod (h : HGeom s L) (h' : HGeom s' L) : HGeom (s ×ˢ s') L := by
  refine mk' h.one_le (fun _ hx => max_le (h.small _ hx.1) (h'.small _ hx.2)) ?_
  rintro ⟨x, x'⟩
  obtain ⟨v, hn, hv⟩ := h.cones_at x
  obtain ⟨v', hn', hv'⟩ := h'.cones_at x'
  exact ⟨(v, v'), max_le hn hn', hv.prod hv'⟩

end HGeom

theorem CommonCones.hGeom {S : Set (Set E)} (h : CommonCones S δ) (hδ : 0 < δ)
    (hs : s ∈ S) {L : ℝ} (hL : 1 ≤ L) (hδ' : δ⁻¹ ≤ L)
    (hb : ∀ x ∈ s, ‖x‖ ≤ L) : HGeom s L :=
  ⟨hL, hb, (h.subset (singleton_subset_iff.mpr hs)).mono
    (by simpa using inv_anti₀ (inv_pos.mpr hδ) hδ')⟩

theorem LipDomain.hGeom [ProperSpace E] (h : LipDomain s) (hb : Bornology.IsBounded s) :
    ∃ L, HGeom s L := by
  obtain ⟨δ, hδ, hc⟩ := h.commonCones hb
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hb
  exact ⟨max (max 1 δ⁻¹) r, hc.hGeom hδ rfl (le_max_of_le_left (le_max_left ..))
    (le_max_of_le_left (le_max_right ..)) (fun x hx => le_max_of_le_right (hr x hx))⟩

variable {L : ℝ}

theorem mem_hScaled : x ∈ hScaled s L ↔ L • x ∈ s := Iff.rfl

theorem interior_hScaled (s : Set E) (hL : L ≠ 0) :
    interior (hScaled s L) = hScaled (interior s) L :=
  ((isOpenMap_smul₀ hL).preimage_interior_eq_interior_preimage
    (continuous_const.smul continuous_id) s).symm

theorem closure_hScaled (s : Set E) (hL : L ≠ 0) :
    closure (hScaled s L) = hScaled (closure s) L :=
  ((isOpenMap_smul₀ hL).preimage_closure_eq_closure_preimage
    (continuous_const.smul continuous_id) s).symm

theorem InwardAt.toScaled (hL : 0 < L) (hle : ε ≤ δ) (hLe : L*ε ≤ δ)
    (h : InwardAt s (L • x) v δ) : InwardAt (hScaled s L) x v ε := by
  intro y hy hyx w hw t ht
  rw [closure_hScaled _ hL.ne', mem_hScaled] at hy
  rw [interior_hScaled _ hL.ne', mem_hScaled, smul_add, smul_smul]
  refine h _ hy ?_ w (hw.trans hle) _
    ⟨mul_pos hL ht.1, (mul_le_mul_of_nonneg_left ht.2 hL.le).trans hLe⟩
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hL.le, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hyx hL.le).trans hLe

theorem HGeom.scaled_small (h : HGeom s L) (x) (hx : x ∈ hScaled s L) : ‖x‖ ≤ 1 := by
  apply le_of_mul_le_mul_left _ h.pos
  simpa [norm_smul, abs_of_pos h.pos] using h.small _ (mem_hScaled.mp hx)

theorem HGeom.scaled (h : HGeom s L) : HGeom (hScaled s L) (L^2) := by
  have hl : 1 ≤ L^2 := one_le_pow₀ h.one_le
  refine HGeom.mk' hl (fun _ hx => (h.scaled_small _ hx).trans hl) ?_
  intro x
  obtain ⟨v, hn, hv⟩ := h.cones_at (L • x)
  have he : L * (L^2)⁻¹ = L⁻¹ := by
    rw [pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ h.pos.ne', one_mul]
  have hp := h.pos
  exact ⟨v, hn, hv.toScaled hp
    ((le_mul_of_one_le_left (by positivity) h.one_le).trans he.le) he.le⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
