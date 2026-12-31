module

public import OAI.AlgebraicGeometry.Langlands.Berk.Maximum

/-! # Push-forward by fiberwise supremum -/

@[expose] public section

noncomputable section
open Set Topology Filter

namespace OAI.AlgebraicGeometry.Langlands.Berk

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable {x : Berk A} {S : Set (Berk A)} {u v : (A →ₐ[K] K) → ℝ}

theorem WPSHOn.bounded (hu : WPSHOn S u) (hc : IsCompact S) :
    ∃ b, ∀ z, pt z ∈ S → |u z| ≤ b := by
  refine hc.induction_on (p := fun W => ∃ b, ∀ z, pt z ∈ W → |u z| ≤ b) ⟨0, by simp⟩ ?_ ?_ ?_
  · exact fun _ _ h => Exists.imp fun _ h' z hz => h' z (h hz)
  · rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨Max.max a b, fun z => Or.rec (fun h => le_max_of_le_left (ha z h))
      (fun h => le_max_of_le_right (hb z h))⟩
  intro x hx
  obtain ⟨b,hb⟩ := (hu x hx).bounded
  obtain ⟨W,hW,hw⟩ := mem_comap.mp hb
  exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, b, fun _ hz => hw hz⟩

variable [IsAlgClosed K] in
theorem WPSHOn.compare (hu : WPSHOn S u) (hc : IsCompact S) (hv : HarmOn S v)
    (hf : ∀ x ∈ frontier S, ∀ᶠ z in x.cn K, u z ≤ v z) :
    ∀ z, pt z ∈ S → u z ≤ v z := by
  have h : WPSHOn S (fun z => u z - v z) :=
    fun x hx => (hu x hx).add_harm (hv.neg x hx)
  intro z hz
  rw [← sub_nonpos]
  have he := (h _ hz).extend_pt
  rw [← he]
  refine h.maximum hc (fun x hx => ?_) _ hz
  exact (h x (hc.isClosed.frontier_subset hx)).extend_le
    ((hf x hx).mono fun _ => sub_nonpos.mpr)

theorem WPSHAt.of_compare (hx : Covered K x) (hs : S ∈ 𝓝 x)
    (hb : ∀ y ∈ S, ∃ b, ∀ᶠ z in y.cn K, |u z| ≤ b)
    (hu : ∀ z, pt z ∈ S → UpperSemicontinuousAt u z)
    (hc : ∀ W ⊆ S, IsCompact W → ∀ h, HarmOn W h →
      (∀ y ∈ frontier W, ∀ᶠ z in y.cn K, u z ≤ h z) →
      ∀ z, pt z ∈ W → u z ≤ h z) :
    WPSHAt x u := by
  obtain ⟨c,hx⟩ := hx
  refine ⟨c,hx,c.e.source ∩ (c.e ⁻¹' S),inter_mem
    (c.e.open_source.mem_nhds (c.e.map_target hx))
    ((c.e.continuousAt (c.e.map_target hx)).tendsto (by rwa [c.e.right_inv hx])),?_,?_,?_⟩
  · exact fun y hy => (hb _ hy.2).imp fun _ h => (c.tendsto_point hy.1).eventually h
  · intro a ha r hr
    exact (c.continuousAt_point ha.1).tendsto (hu _ (by rw [← c.map_pt ha.1]; exact ha.2) r hr)
  intro b hbs f hf hbd a ha
  have hw : IsCompact (c.e '' b.set) :=
    b.isCompact.image_of_continuousOn (c.e.continuousOn.mono fun _ h => (hbs h).1)
  have h := hc _ (image_subset_iff.mpr fun _ h => (hbs h).2) hw (f ∘ c.coord)
  rw [← c.coord_point (hbs ha).1]
  simp only [Function.comp_apply, c.point_coord (c.point_mem (hbs ha).1)]
  refine h ?_ ?_ _ ⟨_,ha,c.map_pt (hbs ha).1⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine (c.harm_iff (hbs hy).1).mpr ((hf y hy).congr ?_)
    filter_upwards [c.source_cn (hbs hy).1] with z hz
    simp [c.coord_point hz]
  intro y hy
  obtain ⟨y,hys,rfl⟩ := hw.isClosed.frontier_subset hy
  have h' : y ∈ (b.bd : Set _) := by
    rw [← b.frontier_set]
    exact ⟨subset_closure hys, fun hm => hy.2 (mem_interior_iff_mem_nhds.mpr
      (c.e.image_mem_nhds (hbs hys).1 (mem_interior_iff_mem_nhds.mp hm)))⟩
  rw [← c.map_point (hbs hys).1, eventually_map]
  filter_upwards [c.source_cn (hbs hys).1, hbd y h'] with z hz h
  simpa [c.coord_point hz]

variable {B : Type*} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
  [CompleteSpace B] [Affinoid K B]

/-- Push by fiberwise supremum. -/
def push (f : A →ₐ[K] B) (v : (B →ₐ[K] K) → ℝ) (z : A →ₐ[K] K) : ℝ :=
  sSup (v '' {w | w.comp f = z})

/-- Proper-surjective on classical points, in terms of Berk fibers. -/
structure FullFibers (f : A →ₐ[K] B) : Prop where
  surj : Function.Surjective (map f)
  classical_fiber {y : Berk B} {z : A →ₐ[K] K} : map f y = pt z →
    ∃ w, pt (K := K) w = y

namespace FullFibers

variable [IsAlgClosed K] {f : A →ₐ[K] B}
  {g : (B →ₐ[K] K) → ℝ} {z : A →ₐ[K] K}

omit [IsAlgClosed K] in
theorem eventually_fiber (f : A →ₐ[K] B) {P : Berk B → Prop}
    (h : ∀ y, map f y = x → ∀ᶠ y' in 𝓝 y, P y') :
    ∀ᶠ x' in 𝓝 x, ∀ y, map f y = x' → P y := by
  obtain ⟨U,hU,hU'⟩ := mem_comap.mp ((continuous_map f).isClosedMap.comap_nhds_le
    (mem_nhdsSet_iff_forall.mpr h))
  filter_upwards [hU] with _ hx y rfl using hU' hx

variable (hf : FullFibers f)
include hf

theorem exists_max_extend (h : WPSHOn (map f ⁻¹' {x}) g) :
    ∃ y, map f y = x ∧ ∀ y', map f y' = x → extend g y' ≤ extend g y := by
  have hc : IsCompact (map f ⁻¹' {x}) :=
    (isClosed_singleton.preimage (continuous_map f)).isCompact
  obtain ⟨y,hy,hm⟩ := UpperSemicontinuousOn.exists_isMaxOn (f := extend g)
    (hf.surj x) hc
    (fun y hy => (h y hy).upper.upperSemicontinuousWithinAt _)
  exact ⟨y,hy,fun _ h => hm h⟩

theorem push_spec (h : WPSHOn (map f ⁻¹' {pt z}) g) :
    (∃ w, w.comp f = z ∧ g w = push f g z) ∧
    ∀ y, map f y = pt z → extend g y ≤ push f g z := by
  obtain ⟨y,hy,hm⟩ := hf.exists_max_extend h
  obtain ⟨w,rfl⟩ := hf.classical_fiber hy
  have ew : w.comp f = z := pt_injective hy
  have e := (h _ hy).extend_pt
  have hm' : IsGreatest (g '' {w | w.comp f = z}) (g w) := by
    refine ⟨⟨w,ew,rfl⟩,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    have hv' : map f (pt v) = pt z := congrArg pt hv
    rw [← e, ← (h _ hv').extend_pt]
    exact hm _ hv'
  rw [push, hm'.csSup_eq]
  exact ⟨⟨w,ew,rfl⟩, e ▸ hm⟩

theorem le_push {w : B →ₐ[K] K} (h : WPSHOn (map f ⁻¹' {pt (w.comp f)}) g) :
    g w ≤ push f g (w.comp f) :=
  (h (pt w) rfl).extend_pt.ge.trans ((hf.push_spec h).2 _ rfl)

private theorem push_lt (h : WPSHOn (map f ⁻¹' {x}) g) {r : ℝ}
    (hr : ∀ y, map f y = x → extend g y < r) :
    ∀ᶠ z in x.cn K, push f g z < r := by
  have h' : ∀ᶠ x' in 𝓝 x, ∀ y, map f y = x' → WPSHAt y g ∧ extend g y < r :=
    eventually_fiber f fun y hy =>
      (h y hy).eventually.and ((h y hy).upper r (hr y hy))
  filter_upwards [(tendsto_pt_cn K x).eventually h'] with z hz
  obtain ⟨w,hw,e⟩ := (hf.push_spec (fun y hy => (hz y hy).1)).1
  have hw' := hz (pt w) (congrArg pt hw)
  rw [← e, ← hw'.1.extend_pt]
  exact hw'.2

theorem upper_push (h : WPSHOn (map f ⁻¹' {pt z}) g) :
    UpperSemicontinuousAt (push f g) z := by
  intro r hr
  rw [isEmbedding_pt.nhds_eq_comap]
  exact hf.push_lt h fun y hy => ((hf.push_spec h).2 y hy).trans_lt hr

omit hf [IsAlgClosed K] in
private theorem near (h : WPSHOn (map f ⁻¹' {x}) g) :
    ∀ᶠ x' in 𝓝 x, WPSHOn (map f ⁻¹' {x'}) g :=
  eventually_fiber f fun y hy => (h y hy).eventually

private theorem le_eventually {y : Berk B} (h : WPSHOn (map f ⁻¹' {map f y}) g) :
    ∀ᶠ w in y.cn K, g w ≤ push f g (w.comp f) :=
  (((continuous_map f).tendsto y).comp (tendsto_pt_cn K y)).eventually (near h) |>.mono
    fun _ hw => hf.le_push hw

theorem wpshAt_push (hx : Covered K x) (h : WPSHOn (map f ⁻¹' {x}) g) :
    WPSHAt x (push f g) := by
  refine .of_compare hx (near h) ?_ (fun _ hz => hf.upper_push hz) ?_
  · intro y hy
    obtain ⟨T,⟨hyT,hT⟩,hsub⟩ := (compact_basis_nhds y).mem_iff.mp (near hy)
    have ht : WPSHOn (map f ⁻¹' T) g := fun p hp => hsub hp p rfl
    obtain ⟨b,hb⟩ := ht.bounded (hT.isClosed.preimage (continuous_map f)).isCompact
    refine ⟨b, ?_⟩
    filter_upwards [(tendsto_pt_cn K y) hyT] with z hz
    obtain ⟨w,hw,e⟩ := (hf.push_spec (hsub hz)).1
    rw [← e]
    exact hb w (show pt (w.comp f) ∈ T from hw ▸ hz)
  intro W hw hc a ha hbd z hz
  obtain ⟨w,hwz,e⟩ := (hf.push_spec (hw hz)).1
  rw [← e, ← hwz]
  have hu : WPSHOn (map f ⁻¹' W) g := fun y hy => hw hy y rfl
  refine hu.compare (hc.isClosed.preimage (continuous_map f)).isCompact
    (ha.comp f (mapsTo_preimage ..)) ?_ w (show pt (w.comp f) ∈ W from hwz ▸ hz)
  intro y hy
  have hfy : map f y ∈ frontier W := (continuous_map f).frontier_preimage_subset W hy
  filter_upwards [hf.le_eventually (hw (hc.isClosed.frontier_subset hfy)),
    (tendsto_comp_cn f y).eventually (hbd _ hfy)] with z h1 h2 using h1.trans h2

theorem wpshOn_push (hx : ∀ x ∈ S, Covered K x) (h : WPSHOn (map f ⁻¹' S) g) :
    WPSHOn S (push f g) :=
  fun x hy => hf.wpshAt_push (hx x hy)
    (h.mono (preimage_mono (singleton_subset_iff.mpr hy)))


theorem extend_push (hx : Covered K x) (h : WPSHOn (map f ⁻¹' {x}) g) :
    IsGreatest ((extend g) '' (map f ⁻¹' {x})) (extend (push f g) x) := by
  obtain ⟨y,hy,hm⟩ := hf.exists_max_extend h
  have hp := hf.wpshAt_push hx h
  have e : extend (push f g) x = extend g y := by
    apply le_antisymm
    · exact le_of_forall_gt_imp_ge_of_dense fun r hr => hp.extend_le
        ((hf.push_lt h fun z hz => (hm z hz).trans_lt hr).mono fun _ h => h.le)
    · refine le_of_forall_gt_imp_ge_of_dense fun r hr => (h y hy).extend_le ?_
      subst x
      have evt : ∀ᶠ z in (map f y).cn K, push f g z ≤ r := by
        filter_upwards [(tendsto_pt_cn K _).eventually (hp.upper r hr),
          (tendsto_pt_cn K _).eventually hp.eventually] with z hz hpz
        rw [← hpz.extend_pt]
        exact hz.le
      filter_upwards [hf.le_eventually h, (tendsto_comp_cn f y).eventually evt]
        with z hz hh using hz.trans hh
  rw [e]
  exact ⟨⟨y,hy,rfl⟩,by rintro _ ⟨z,hz,rfl⟩; exact hm z hz⟩

end FullFibers

end OAI.AlgebraicGeometry.Langlands.Berk
