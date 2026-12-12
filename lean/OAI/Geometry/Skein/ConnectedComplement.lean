import OAI.Geometry.Skein.Diagram

/-!
Deleting the support of a framed codimension-two submanifold or an enclosed ball preserves
preconnectedness under the stated neighborhood hypotheses.
-/

/-!
## Connected complement of a skein's essential support

This step in making a sphere evaluation independent of enclosing port uses no 4-dimensional
general position theorem.
-/

namespace OAI.Geometry.Skein

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Function Set Filter Manifold.PartialDiffeomorph Metric
noncomputable section

universe u
variable {X : Type u} [TopologicalSpace X]

lemma disjoint_near {A U V : Set X} {x : X} (hoU : IsOpen U) (hoV : IsOpen V)
    (hc : A ⊆ U ∪ V) (ha : A ∩ (U ∩ V) = ∅)
    (hNear : x ∉ A → x ∈ closure A → ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ A)) :
    x ∈ closure (A ∩ U) → x ∉ closure (A ∩ V) := by
  intro hx hy
  have hu := mem_closure_iff_nhds.mp hx
  have hv := mem_closure_iff_nhds.mp hy
  have impossible {a} (hh : a ∈ A) (hz : a ∈ U) (hy : a ∈ V) : False :=
    (ha ▸ (show a ∈ A ∩ (U ∩ V) from ⟨hh, hz, hy⟩) : a ∈ ∅)
  by_cases hh : x ∈ A
  · rcases hc hh with h|h
    · obtain ⟨a, he, h1, h2⟩ := hv _ (hoU.mem_nhds h)
      exact impossible h1 he h2
    · obtain ⟨a, he, h1, h2⟩ := hu _ (hoV.mem_nhds h)
      exact impossible h1 h2 he
  obtain ⟨W, hW, hconn⟩ := hNear hh (closure_mono inter_subset_left hx)
  obtain ⟨a, hw, h1, h2⟩ := hu W hW
  obtain ⟨b, hz, h3, h4⟩ := hv W hW
  obtain ⟨z, ⟨_, hp⟩, hk, hv'⟩ := hconn U V hoU hoV (inter_subset_right.trans hc)
    ⟨a, ⟨hw, h1⟩, h2⟩ ⟨b, ⟨hz, h3⟩, h4⟩
  exact impossible hp hk hv'

-- Points of W not in A are added back as a block K, contiguous through rim.

lemma isPreconnected_diff_of_isConnected_frontier {W K F : Set X} (hc : IsPreconnected W)
    (hK : IsClosed K) (hsub : K ⊆ W)
    (fK : F ⊆ K) (hf : IsConnected F)
    (hInt : K \ F ⊆ interior K)
    (hAccum : F ⊆ closure (W \ K))
    (hNear : ∀ x ∈ F, ∃ L ∈ 𝓝 x, IsPreconnected (L ∩ (W \ K))) :
    IsPreconnected (W \ K) := by
  let A := W \ K
  intro U V hu hv hcover h₁ h₂
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  let C := closure (A ∩ U)
  let D := closure (A ∩ V)
  have cov : closure A ⊆ C ∪ D := closure_minimal (fun x hx => by
    rcases hcover hx with h|h
    · exact Or.inl (subset_closure ⟨hx, h⟩)
    · exact Or.inr (subset_closure ⟨hx, h⟩)) (isClosed_closure.union isClosed_closure)
  have apart : W ∩ (C ∩ D) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro x ⟨hx, hz, hr⟩
    apply disjoint_near hu hv hcover hn _ hz hr
    intro ha hh
    refine hNear x ?_
    have hk : x ∈ K := by_contra fun h => ha ⟨hx, h⟩
    by_contra h
    have hm := mem_interior_iff_mem_nhds.mp (hInt ⟨hk, h⟩)
    obtain ⟨y, hy, _hq, hj⟩ := mem_closure_iff_nhds.mp hh K hm
    exact hj hy

  have hF := isPreconnected_iff_subset_of_disjoint_closed.mp hf.isPreconnected C D
    isClosed_closure isClosed_closure (hAccum.trans cov)
    (subset_empty_iff.mp (by rw [← apart]; exact inter_subset_inter (fK.trans hsub) Subset.rfl))

  have contra (U V C D : Set X) (hc1 : C = closure (A ∩ U)) (hc2 : D = closure (A ∩ V))
      (cov : closure A ⊆ C ∪ D) (apart : W ∩ (C ∩ D) = ∅)
      (hn1 : (A ∩ U).Nonempty) (hn2 : (A ∩ V).Nonempty) (hs : F ⊆ C) : False := by
    obtain ⟨x, hx⟩ := hn1; obtain ⟨y, hy⟩ := hn2
    obtain ⟨z, hz, h, j⟩ := isPreconnected_closed_iff.mp hc (C ∪ K) D
      ((hc1 ▸ isClosed_closure).union hK) (hc2 ▸ isClosed_closure)
      (fun u hu => by
        by_cases hh : u ∈ K
        · exact Or.inl (Or.inr hh)
        rcases cov (subset_closure (show u ∈ A from ⟨hu,hh⟩)) with h|h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h)
      ⟨x, hx.1.1, Or.inl (hc1 ▸ subset_closure hx)⟩ ⟨y, hy.1.1, hc2 ▸ subset_closure hy⟩
    have impossible : z ∉ C := fun hh =>
      (apart ▸ (show z ∈ W ∩ (C ∩ D) from ⟨hz, hh, j⟩) : z ∈ ∅)
    have hd := hInt (show z ∈ K \ F from ⟨h.resolve_left impossible, fun hh => impossible (hs hh)⟩)
    obtain ⟨k, hk, ⟨_, hk'⟩, _⟩ := mem_closure_iff_nhds.mp (hc2 ▸ j : z ∈ closure (A ∩ V)) K
      (mem_interior_iff_mem_nhds.mp hd)
    exact hk' hk
  rcases hF with h|h
  · exact contra U V C D rfl rfl cov apart h₁ h₂ h
  exact contra V U D C rfl rfl (by rwa [union_comm]) (by rwa [inter_comm D C]) h₂ h₁ h

section
variable {M : Type u} [TopologicalSpace M] [ChartedSpace AmbientSpace M] [T2Space M]
  {o : Manifold.ChartOrientation AmbientSpace M} (B : EmbeddedBall o)
open RadialCoordinates
namespace EmbeddedBall

omit [T2Space M] in
lemma boundary_connected : IsConnected B.boundary :=
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [AmbientSpace, Euclidean])) _
      zero_le_one).image _
    ((continuousOn B.chart).mono (Metric.sphere_subset_closedBall.trans B.disk_subset_source))

-- Product time/coordinate chart around (0,z) in the radial cylinder.
private def cylinderChart (z : ThreeSphere) :
    Manifold.SmoothPartialEquiv CylinderModel CylinderModel CylinderModel SphereCylinder :=
  (ofChartAt CylinderModel SphereCylinder (0, z)).symm

omit [T2Space M] in
lemma boundary_near {W : Set M} (hsub : B.body ⊆ W) (hW : IsOpen W)
    {x} (hx : x ∈ B.boundary) :
    x ∈ closure (W \ B.body) ∧ ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ (W \ B.body)) := by
  obtain ⟨v, hv, rfl⟩ := hx
  let x := B.chart v
  let z : ThreeSphere := ⟨v, hv⟩
  let b := cylinderChart z
  let p : CylinderModel := b.symm (0, z)
  have hp : (0, z) ∈ b.target := mem_ofChartAt_source _ _ (0, z)
  let F := (b.trans radial).trans B.chart
  have h0 : F p = x := by
    change B.chart (radial (b (b.symm _))) = _; rw [b.apply_symm_apply hp]; simp [x, z]
  have hi : p ∈ F.source := ⟨⟨b.mem_source hp, by trivial⟩, by
    change RadialCoordinates.radial (b p) ∈ B.chart.source
    rw [show b p = (0, z) from b.apply_symm_apply hp]
    simpa [z] using B.disk_subset_source (sphere_subset_closedBall hv)⟩
  have he : F.source ∩ F ⁻¹' W ∈ 𝓝 p :=
    (F.isOpen_preimage_inter hW).mem_nhds
      ⟨hi, (show F p ∈ W by rw [h0]; exact hsub (B.boundary_sub ⟨v, hv, rfl⟩))⟩
  obtain ⟨T, hT, J, hJ, hTJ⟩ := mem_nhds_prod_iff.mp he
  change T ∈ 𝓝 (0 : ℝ) at hT
  obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨j, hj, hj'⟩ := Metric.mem_nhds_iff.mp hJ
  let L := ball (0 : ℝ) t ×ˢ ball p.2 j
  have hL : IsOpen L := isOpen_ball.prod isOpen_ball
  have hy : p ∈ L := ⟨mem_ball_self ht, mem_ball_self hj⟩
  have hLF : L ⊆ F.source ∩ F ⁻¹' W := (prod_mono ht' hj').trans hTJ
  let A := (ball (0 : ℝ) t ∩ Ioi 0) ×ˢ ball p.2 j
  have hTime : ∀ q ∈ L, F q ∈ W \ B.body ↔ 0 < (q : CylinderModel).1 := by
    intro q hq
    have hv' := (b q).2.prop
    have hn : ‖((b q).2 : AmbientSpace)‖ = 1 := by simp
    have hf : radial (b q) ∈ B.chart.source := (hLF hq).1.2
    have hh : B.chart (radial (b q)) ∈ B.body ↔ radial (b q) ∈ closedDisk 4 := by
      constructor
      · rintro ⟨w, hw, hee⟩
        rwa [← B.chart.injOn_source (B.disk_subset_source hw) hf hee]
      · exact fun h => ⟨_, h, rfl⟩
    have ha : radial (b q) = Real.exp q.1 • ((b q).2 : AmbientSpace) := rfl
    change (_ ∈ W ∧ B.chart (radial (b q)) ∉ B.body) ↔ _
    rw [(show F q ∈ W ↔ True from iff_true_intro (hLF hq).2), true_and, not_congr hh, ha]
    simp [closedDisk, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have heq : F '' L ∩ (W \ B.body) = F '' A := by
    ext k; constructor
    · rintro ⟨⟨q, hq, rfl⟩, hh⟩
      exact ⟨q, ⟨⟨hq.1, (hTime _ hq).1 hh⟩, hq.2⟩, rfl⟩
    rintro ⟨q, ⟨⟨hl, h⟩, hp⟩, rfl⟩
    exact ⟨⟨q, ⟨hl, hp⟩, rfl⟩, (hTime _ ⟨hl, hp⟩).mpr h⟩
  have ho := F.isOpen_image hL (hLF.trans inter_subset_left)
  have hn := ho.mem_nhds (show F p ∈ F '' L from ⟨_, hy, rfl⟩)
  constructor
  · rw [mem_closure_iff_nhds]
    intro U hU
    have hpre : F ⁻¹' U ∩ L ∈ 𝓝 p := inter_mem
      (F.continuousAt hi (h0 ▸ hU)) (hL.mem_nhds hy)
    obtain ⟨D, hD, Q, hQ, hK⟩ := mem_nhds_prod_iff.mp hpre
    change D ∈ 𝓝 (0 : ℝ) at hD
    have : Ioi (0 : ℝ) ∩ D ∈ 𝓝[>] (0 : ℝ) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hD)
    obtain ⟨a, ha, h'a⟩ := Filter.nonempty_of_mem this
    obtain ⟨hc1, hc2⟩ :=
      hK (show ((a, p.2) : CylinderModel) ∈ D ×ˢ Q from ⟨h'a, mem_of_mem_nhds hQ⟩)
    exact ⟨_, hc1, (hTime _ hc2).mpr ha⟩
  refine ⟨F '' L, (show F '' L ∈ 𝓝 x by rwa [h0] at hn), ?_⟩
  rw [heq]; apply IsPreconnected.image
  · exact (IsPreconnected.prod (((convex_ball _ _).inter (convex_Ioi _)).isPreconnected)
        isPreconnected_ball)
  · exact (continuousOn F).mono ((show A ⊆ L from prod_mono inter_subset_left Subset.rfl).trans
      (hLF.trans inter_subset_left))

lemma isPreconnected_diff_ball {W : Set M} (hsub : B.body ⊆ W) (hW : IsOpen W)
    (hw : IsPreconnected W) :
    IsPreconnected (W \ B.body) :=
  isPreconnected_diff_of_isConnected_frontier hw B.body_closed hsub B.boundary_sub
    B.boundary_connected
    (fun _ h => interior_maximal B.inside_sub B.inside_open
      ((show _ ∈ B.inside ∪ B.boundary from B.body_eq ▸ h.1).resolve_right h.2))
    (fun _ h => (B.boundary_near hsub hW h).1) (fun _ h => (B.boundary_near hsub hW h).2)

end EmbeddedBall
end

-- Dense relative complement case for a sheet.
lemma preconnected_deletion_dense {W A : Set X} (hc : IsPreconnected W) (hA : A ⊆ W)
    (hD : W ⊆ closure A) (hNear : ∀ x ∈ W \ A, ∃ U ∈ 𝓝 x, IsPreconnected (U ∩ A)) :
    IsPreconnected A := by
  intro U V hu hv hcover hn hm
  by_contra hr
  rw [not_nonempty_iff_eq_empty] at hr
  have hz : W ⊆ closure (A ∩ U) ∪ closure (A ∩ V) :=
    hD.trans (closure_minimal (fun x hx => (hcover hx).elim
      (fun h => Or.inl (subset_closure ⟨hx, h⟩)) (fun h => Or.inr (subset_closure ⟨hx, h⟩)))
      (isClosed_closure.union isClosed_closure))
  obtain ⟨x, hx, h1⟩ := hn; obtain ⟨y, hy, h2⟩ := hm
  obtain ⟨z, ha, hb, he⟩ := isPreconnected_closed_iff.mp hc _ _ isClosed_closure isClosed_closure hz
    ⟨x, hA hx, subset_closure ⟨hx, h1⟩⟩ ⟨y, hA hy, subset_closure ⟨hy, h2⟩⟩
  exact disjoint_near hu hv hcover hr (fun hs _ => hNear _ ⟨ha, hs⟩) hb he

lemma isPreconnected_punctured_normal_ball (r : ℝ) (_hr : 0 < r) :
    IsPreconnected (ball (0 : Euclidean 2) r \ {0}) := by
  -- Image of (sphere, interval).
  let A := Ioo (0 : ℝ) r ×ˢ sphere (0 : Euclidean 2) 1
  let f := fun p : ℝ × Euclidean 2 => p.1 • p.2
  have he : ball (0 : Euclidean 2) r \ {0} = f '' A := by
    ext x; constructor
    · intro ⟨hx, h⟩
      have hn : x ≠ 0 := h
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨norm_pos_iff.mpr hn, by simpa using hx⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hn]
      change ‖x‖ • ‖x‖⁻¹ • x = x
      simp [smul_smul, hn]
    rintro ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, hp⟩, rfl⟩
    have hn : ‖v‖ = 1 := by simpa using hp
    have he : ‖f (u,v)‖ = u := by simp [f,norm_smul, hn, Real.norm_eq_abs, abs_of_pos hu]
    exact ⟨by simpa [he] using hv, norm_pos_iff.mp (by rw [he]; exact hu)⟩
  rw [he]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
          (by simp [Euclidean])) _ _)).image _
    ((continuous_fst.smul continuous_snd).continuousOn)

namespace FramedSubmanifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace E M] {d : ℕ} (S : FramedSubmanifold E M d)

lemma isPreconnected_diff_support {W : Set M} (hW : IsOpen W) (h : IsPreconnected W) :
    IsPreconnected (W \ S.support) := by
  apply preconnected_deletion_dense h sdiff_subset
  · intro x hx
    rw [mem_closure_iff_nhds]
    intro U hu
    have he := mem_closure_iff_nhds.mp (S.dense_compl x) (U ∩ W) (inter_mem hu (hW.mem_nhds hx))
    obtain ⟨y, ⟨h, h2⟩, h3⟩ := he; exact ⟨_, h, h2, h3⟩
  · intro x hx
    have hg : x ∈ W := hx.1
    have hs : x ∈ S.support := by_contra fun hn => hx.2 ⟨hg, hn⟩
    obtain ⟨c, hc, hf⟩ := S.exists_flattening_chart x hs
    have hn : c.target ∩ c.symm ⁻¹' W ∈ 𝓝 (c x) := c.symm.isOpen_preimage_inter hW |>.mem_nhds
      ⟨c.mem_target hc, (show c.symm (c x) ∈ W by rw [c.symm_apply_apply hc]; exact hg)⟩
    obtain ⟨U, hU, V, hV, he⟩ := mem_nhds_prod_iff.mp hn
    change V ∈ 𝓝 (c x).2 at hV
    rw [(hf _ hc).1.mpr hs] at hV
    obtain ⟨u, hu, h'u⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨v, hv, h'v⟩ := Metric.mem_nhds_iff.mp hV
    let D := ball (c x).1 u ×ˢ ball (0 : Euclidean 2) v
    have hq : D ⊆ c.target ∩ c.symm ⁻¹' W := (prod_mono h'u h'v).trans he
    have ho :=
      c.symm.isOpen_image (show IsOpen D from isOpen_ball.prod isOpen_ball)
        (hq.trans inter_subset_left)
    have hh : c x ∈ D := ⟨mem_ball_self hu, by rw [(hf _ hc).1.mpr hs]; exact mem_ball_self hv⟩
    let A := ball (c x).1 u ×ˢ (ball (0 : Euclidean 2) v \ {0})
    have hA : A ⊆ D := prod_mono Subset.rfl sdiff_subset
    have heq : c.symm '' D ∩ (W \ S.support) = c.symm '' A := by
      ext y; constructor
      · rintro ⟨⟨z, hz, rfl⟩, _, hb⟩
        refine ⟨z, ⟨hz.1, hz.2, ?_⟩, rfl⟩
        intro (ha : z.2 = 0)
        apply hb ((hf _ (c.mem_source (hq hz).1)).1.mp ?_)
        rwa [c.apply_symm_apply (hq hz).1]
      rintro ⟨z, hz, rfl⟩
      have ht := (hq (hA hz)).1
      refine ⟨⟨_, hA hz, rfl⟩, (hq (hA hz)).2, fun he => hz.2.2 ?_⟩
      have hh := (hf _ (c.mem_source ht)).1.mpr he
      rwa [c.apply_symm_apply ht] at hh
    refine ⟨c.symm '' D, ho.mem_nhds ⟨_, hh, c.symm_apply_apply hc⟩, ?_⟩
    rw [heq]
    exact (isPreconnected_ball.prod (isPreconnected_punctured_normal_ball v hv)).image _
      ((continuousOn c.symm).mono (hA.trans (hq.trans inter_subset_left)))

end FramedSubmanifold

end

end OAI.Geometry.Skein
