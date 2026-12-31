module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT

/-!
# Local convergence: linear models and manifold inverses

* `tendsMCAt_iff_tendsCAt` for Euclidean models.
* Stability of local inversion (including common neighborhoods).
* Persistence of injectivity near compact sets.

Doesn't assume atlas regularity beyond C¹.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

public section

open Set Filter
open scoped Topology ContDiff

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {m n : ℕ} {ι : Type*} {l : Filter ι} {k : ℕ∞ω}

section Linear

section Euclidean
open Extensions

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : ι → E → F} {f₀ : E → F} {x : E}

lemma tendsCAt_comp_cle_iff (e : E ≃L[ℝ] G) :
    TendsCAt k l (fun i => f i ∘ e.symm) (f₀ ∘ e.symm) (e x) ↔ TendsCAt k l f f₀ x := by
  constructor
  · intro h
    refine (e.contDiff.contDiffAt.tendsCAt.andThen h).congr ?_ ?_ <;>
      exact .of_forall fun _ => congrArg _ (e.symm_apply_apply _)
  · intro h
    have h' : TendsCAt k l f f₀ (e.symm (e x)) := by rwa [e.symm_apply_apply]
    exact e.symm.contDiff.contDiffAt.tendsCAt.andThen h'

lemma tendsCAt_cle_comp_iff (d : F ≃L[ℝ] G) :
    TendsCAt k l (fun i => d ∘ f i) (d ∘ f₀) x ↔ TendsCAt k l f f₀ x :=
  ⟨fun h => (h.post d.symm.contDiff.contDiffAt).congr
    (.of_forall fun _ => d.symm_apply_apply _) (.of_forall fun _ => d.symm_apply_apply _),
   fun h => h.post d.contDiff.contDiffAt⟩

end Euclidean

attribute [-instance] Mfd.top

variable (M : Mfd m) [NormedAddCommGroup M] [NormedSpace ℝ M] [LinearCharts (M := M)]
variable (N : Mfd n) [NormedAddCommGroup N] [NormedSpace ℝ N] [LinearCharts (M := N)]

variable {f : ι → M → N} {f₀ : M → N} {x : M}

lemma tendsMCAt_iff_tendsCAt :
    TendsMCAt M N k l f f₀ x ↔ TendsCAt k l f f₀ x := by
  rw [tendsMCAt_iff ((reg_linear M).isChart _) ((reg_linear N).isChart _) (M.mem _) (N.mem _),
    LinearCharts.source_eq, linChart_eq, linChart_eq, linChart_symm_eq,
    tendsCAt_cle_comp_iff, tendsCAt_comp_cle_iff]
  simp

lemma tendsMCOn_iff_tendsCOn {s : Set M} :
    TendsMCOn M N k l f f₀ s ↔ TendsCOn k l f f₀ s :=
  forall₂_congr fun _ _ => tendsMCAt_iff_tendsCAt M N

end Linear

variable {M N : Mfd m} {f : ι → M → N} {f₀ : M → N} {x : M}

private lemma invertible_vec_iff (L : V m →L[ℝ] V m) :
    L.IsInvertible ↔ ((matCL m m).symm L).det ≠ 0 := by
  have he : ((matCL m m).symm L).det = L.det := LinearMap.det_toMatrix' L.toLinearMap
  rw [he]
  exact ⟨by rintro ⟨e, rfl⟩; exact e.toLinearEquiv.isUnit_det'.ne_zero,
    fun h => ⟨L.toContinuousLinearEquivOfDetNeZero h, rfl⟩⟩

lemma CdAt.invertible_coords_iff
    {e : OpenPartialHomeomorph M (V m)} {d : OpenPartialHomeomorph N (V m)}
    (h : CdAt M N 1 f₀ x) (he : IsChart M 1 e) (hd : IsChart N 1 d)
    (hx : x ∈ e.source) (hy : f₀ x ∈ d.source) :
    (fderiv ℝ (d ∘ f₀ ∘ e.symm) (e x)).IsInvertible ↔ (jac M N f₀ x).det ≠ 0 := by
  have hc : CdAt M (flat m) 1 (d ∘ f₀) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact (hd.cdAt hy).comp _ h
  rw [invertible_vec_iff, ← jac_flat, ← Function.comp_assoc,
    jac_comp _ hc (he.symm_cdAt (e.map_source hx)), e.left_inv hx,
    jac_comp _ (hd.cdAt hy) h, he.jac_symm hx, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  simp [he.det_jac_ne hx, hd.det_jac_ne hy]

private lemma map_prod_symm {e : OpenPartialHomeomorph M (V m)} (hx : x ∈ e.source) :
    map (fun z => (z.1, e.symm z.2)) (l ×ˢ 𝓝 (e x)) = l ×ˢ 𝓝 x := by
  refine (prod_map_map_eq (m₁ := id) (m₂ := e.symm)).symm.trans ?_
  rw [map_id, e.symm.map_nhds_eq (e.map_source hx), e.left_inv hx]

namespace TendsMCAt

lemma map_eq (h : TendsMCAt M N k l f f₀ x) (hk : 1 ≤ k)
    (hd : (jac M N f₀ x).det ≠ 0) :
    map (fun z => (z.1, f z.1 z.2)) (l ×ˢ 𝓝 x) = l ×ˢ 𝓝 (f₀ x) := by
  let e := M.chart x
  let d := N.chart (f₀ x)
  have hx : x ∈ e.source := M.mem x
  have hy : f₀ x ∈ d.source := N.mem _
  have hi := ((h.cdAt.of_le hk).invertible_coords_iff (M.isChart _) (N.isChart _) hx hy).mpr hd
  have hc := (h.tendsCAt hx hy).map_eq hk hi
  have heq : (d ∘ f₀ ∘ e.symm) (e x) = d (f₀ x) := congrArg (d ∘ f₀) (e.left_inv hx)
  rw [heq] at hc
  rw [← map_prod_symm hx, ← map_prod_symm hy, ← hc, map_map, map_map]
  apply Filter.map_congr
  have ht := h.tendsto.comp (tendsto_id.prodMap (e.tendsto_symm hx))
  filter_upwards [ht.eventually (d.eventually_left_inverse hy)] with z hz
  exact Prod.ext rfl hz.symm

lemma eventually_injOn (h : TendsMCAt M N k l f f₀ x) (hk : 1 ≤ k)
    (hd : (jac M N f₀ x).det ≠ 0) :
    ∃ s ∈ 𝓝 x, ∀ᶠ i in l, InjOn (f i) s := by
  let e := M.chart x
  let d := N.chart (f₀ x)
  have hx : x ∈ e.source := M.mem x
  have hy : f₀ x ∈ d.source := N.mem _
  have hi := ((h.cdAt.of_le hk).invertible_coords_iff (M.isChart _) (N.isChart _) hx hy).mpr hd
  obtain ⟨s, hs, ht⟩ := (h.tendsCAt hx hy).eventually_injOn hk hi
  refine ⟨_, inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx hs), ?_⟩
  filter_upwards [ht] with i hi a ha b hb hab
  apply e.injOn ha.1 hb.1 (hi ha.2 hb.2 _)
  change d (f i (e.symm (e a))) = d (f i (e.symm (e b)))
  rw [e.left_inv ha.1, e.left_inv hb.1, hab]

lemma eventually_det_ne (h : TendsMCAt M N k l f f₀ x) (hk : 1 ≤ k)
    (hd : (jac M N f₀ x).det ≠ 0) :
    ∀ᶠ z in l ×ˢ 𝓝 x, (jac M N (f z.1) z.2).det ≠ 0 := by
  let e := M.chart x
  let d := N.chart (f₀ x)
  have hx : x ∈ e.source := M.mem x
  have hy : f₀ x ∈ d.source := N.mem _
  have he := M.isChart x
  have hd' := N.isChart (f₀ x)
  have hi := ((h.cdAt.of_le hk).invertible_coords_iff he hd' hx hy).mpr hd
  have hev := (h.tendsCAt hx hy).eventually_invertible hk hi
  filter_upwards [(tendsto_id.prodMap (e.continuousAt hx)).eventually hev,
    (h.of_le hk).eventually_cdAt M.reg_one N.reg_one (by simp),
    tendsto_snd.eventually (e.open_source.mem_nhds hx),
    h.tendsto.eventually (d.open_source.mem_nhds hy)]
    with z hz hc hzx hzy
  exact (hc.invertible_coords_iff he hd' hzx hzy).mp hz

lemma inverse {g : ι → N → M} {g₀ : N → M}
    (h : TendsMCAt M N k l f f₀ x) (hk : 1 ≤ k) (hd : (jac M N f₀ x).det ≠ 0)
    (hg : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2)
    (hg₀ : ∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) :
    TendsMCAt N M k l g g₀ (f₀ x) := by
  have heq := hg₀.self_of_nhds
  refine ⟨(h.cdAt.cdAt_left_inverse hk hd hg₀).continuousAt, ?_, ?_⟩
  · rw [← h.map_eq hk hd, heq, tendsto_map'_iff]
    exact tendsto_snd.congr' (hg.mono fun _ hz => hz.symm)
  intro b a hy hx
  rw [heq] at hx
  let e := M.chart a
  let d := N.chart b
  have hi := ((h.cdAt.of_le hk).invertible_coords_iff (M.isChart _) (N.isChart _) hx hy).mpr hd
  have heq : (d ∘ f₀ ∘ e.symm) (e x) = d (f₀ x) := congrArg (d ∘ f₀) (e.left_inv hx)
  have he := e.tendsto_symm hx
  have hr := e.symm.eventually_left_inverse (e.map_source hx)
  have hl := d.eventually_left_inverse hy
  rw [← heq]
  apply (h.tendsCAt hx hy).inverse hk hi
  · have ht := (tendsto_id (x := l)).prodMap he
    filter_upwards [(h.tendsto.comp ht).eventually hl, ht.eventually hg, tendsto_snd.eventually hr]
      with z hl hg hr
    exact (congrArg (e ∘ g z.1) hl).trans ((congrArg e hg).trans hr)
  · filter_upwards [(h.continuousAt.tendsto.comp he).eventually hl, he.eventually hg₀, hr]
      with w hl hg hr
    exact (congrArg (e ∘ g₀) hl).trans ((congrArg e hg).trans hr)

/-- Local inverses on common neighborhoods. -/
lemma exists_inverse (h : TendsMCAt M N k l f f₀ x) (hk : 1 ≤ k)
    (hd : (jac M N f₀ x).det ≠ 0) :
    ∃ g g₀, TendsMCAt N M k l g g₀ (f₀ x) ∧
      (∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2) ∧
      (∀ᶠ y in 𝓝 x, g₀ (f₀ y) = y) ∧
      (∀ᶠ z in l ×ˢ 𝓝 (f₀ x), f z.1 (g z.1 z.2) = z.2) ∧
      (∀ᶠ y in 𝓝 (f₀ x), f₀ (g₀ y) = y) := by
  obtain ⟨s, hs, hi⟩ := h.eventually_injOn hk hd
  have : Nonempty M := ⟨x⟩
  let g i := Function.invFunOn (f i) s
  have hg : ∀ᶠ z in l ×ˢ 𝓝 x, g z.1 (f z.1 z.2) = z.2 :=
    eventually_prod_iff.mpr ⟨_, hi, _, hs, fun {_} hi {_} hy => hi.leftInvOn_invFunOn hy⟩
  obtain ⟨e, he, rfl, -⟩ := h.cdAt.local_inverse' hk hd
  have hg₀ := e.eventually_left_inverse he
  refine ⟨g, _, h.inverse hk hd hg hg₀, hg, hg₀, ?_,
    e.symm.eventually_left_inverse (e.map_source he)⟩
  rw [← h.map_eq hk hd, eventually_map]
  exact hg.mono fun z hz => congrArg (f z.1) hz

end TendsMCAt

lemma eventually_injOn_of_locally {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {K : Set X} (hK : IsCompact K) {f : ι → X → Y} {f₀ : X → Y}
    (hi : InjOn f₀ K)
    (ht : ∀ x ∈ K, Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (f₀ x)))
    (hf : ∀ x ∈ K, ∃ s ∈ 𝓝 x, ∀ᶠ i in l, InjOn (f i) s) :
    ∃ s ∈ 𝓝ˢ K, ∀ᶠ i in l, InjOn (f i) s := by
  have H : ∀ᶠ z in l ×ˢ 𝓝ˢ (K ×ˢ K), f z.1 z.2.1 = f z.1 z.2.2 → z.2.1 = z.2.2 := by
    refine (hK.prod hK).mem_prod_nhdsSet_of_forall ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [nhds_prod_eq]
    rcases eq_or_ne x y with rfl | hxy
    · obtain ⟨s, hs, hf⟩ := hf x hx
      filter_upwards [prod_mem_prod hf (prod_mem_prod hs hs)] with z hz
      exact hz.1 hz.2.1 hz.2.2
    · have ho : {p : Y × Y | p.1 ≠ p.2} ∈ 𝓝 (f₀ x, f₀ y) :=
        (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (hi.ne hx hy hxy)
      filter_upwards [(((ht x hx).comp (tendsto_id.prodMap tendsto_fst)).prodMk_nhds
        ((ht y hy).comp (tendsto_id.prodMap tendsto_snd))) ho] with z hz
      exact fun he => (hz he).elim
  rw [hK.nhdsSet_prod_eq hK] at H
  obtain ⟨_, hl, _, hk, H⟩ := mem_prod_iff.mp H
  obtain ⟨s, hs, t, ht, hst⟩ := mem_prod_iff.mp hk
  refine ⟨s ∩ t, inter_mem hs ht, ?_⟩
  filter_upwards [hl] with i hi x hx y hy
  exact H (a := (i,x,y)) ⟨hi, hst ⟨hx.1, hy.2⟩⟩

namespace TendsMCOn

variable {K : Set M}

/-- Persistence of injectivity near compact sets. -/
lemma eventually_injOn (h : TendsMCOn M N k l f f₀ K) (hk : 1 ≤ k) (hK : IsCompact K)
    (hi : InjOn f₀ K) (hd : ∀ x ∈ K, (jac M N f₀ x).det ≠ 0) :
    ∃ s ∈ 𝓝ˢ K, ∀ᶠ i in l, InjOn (f i) s :=
  eventually_injOn_of_locally hK hi (fun x hx => (h x hx).tendsto)
    fun x hx => (h x hx).eventually_injOn hk (hd x hx)

lemma map_eq (h : TendsMCOn M N k l f f₀ K) (hk : 1 ≤ k) (hK : IsCompact K)
    (hd : ∀ x ∈ K, (jac M N f₀ x).det ≠ 0) :
    map (fun z => (z.1, f z.1 z.2)) (l ×ˢ 𝓝ˢ K) = l ×ˢ 𝓝ˢ (f₀ '' K) := by
  have hK' := hK.image_of_continuousOn h.cdOn.continuousOn
  rw [hK.prod_nhdsSet_eq_biSup, hK'.prod_nhdsSet_eq_biSup, iSup_image]
  simp only [map_iSup]
  exact iSup_congr fun x => iSup_congr fun hx => (h x hx).map_eq hk (hd x hx)

lemma exists_inverse [Nonempty M]
    (h : TendsMCOn M N k l f f₀ K) (hk : 1 ≤ k) (hK : IsCompact K)
    (hi : InjOn f₀ K) (hd : ∀ x ∈ K, (jac M N f₀ x).det ≠ 0) :
    ∃ g g₀, TendsMCOn N M k l g g₀ (f₀ '' K) ∧
      (∀ᶠ z in l ×ˢ 𝓝ˢ K, g z.1 (f z.1 z.2) = z.2) ∧
      (∀ᶠ y in 𝓝ˢ K, g₀ (f₀ y) = y) ∧
      (∀ᶠ z in l ×ˢ 𝓝ˢ (f₀ '' K), f z.1 (g z.1 z.2) = z.2) ∧
      (∀ᶠ y in 𝓝ˢ (f₀ '' K), f₀ (g₀ y) = y) := by
  have h₀ : TendsMCOn M N k (pure ()) (fun _ => f₀) f₀ K := fun x hx => (h x hx).cdAt.tendsMCAt
  obtain ⟨s, hs, hs'⟩ := h.eventually_injOn hk hK hi hd
  obtain ⟨t, ht, ht'⟩ := h₀.eventually_injOn hk hK hi hd
  let g i := Function.invFunOn (f i) s
  let g₀ := Function.invFunOn f₀ t
  have hg : ∀ᶠ z in l ×ˢ 𝓝ˢ K, g z.1 (f z.1 z.2) = z.2 :=
    eventually_prod_iff.mpr ⟨_, hs', _, hs, fun {_} hi {_} hy => hi.leftInvOn_invFunOn hy⟩
  have hg₀ : ∀ᶠ y in 𝓝ˢ K, g₀ (f₀ y) = y := by
    filter_upwards [ht] with y hy
    exact (show InjOn f₀ t from ht').leftInvOn_invFunOn hy
  refine ⟨g, g₀, ?_, hg, hg₀, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hn := nhds_le_nhdsSet hx
    exact (h x hx).inverse hk (hd x hx) (hg.filter_mono (prod_mono le_rfl hn)) (hg₀.filter_mono hn)
  · rw [← h.map_eq hk hK hd, eventually_map]
    exact hg.mono fun z hz => congrArg (f z.1) hz
  · refine mem_nhdsSet_iff_forall.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← (h x hx).cdAt.map_nhds_eq hk (hd x hx)]
    exact (hg₀.filter_mono (nhds_le_nhdsSet hx)).mono fun _ hy => congrArg f₀ hy

end TendsMCOn

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
