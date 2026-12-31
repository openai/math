module

public import OAI.NumberTheory.Langlands.TimeGroup.Open
public import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.LieTheory.Langlands.Prod
import OAI.LieTheory.Langlands.Bump
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Cylinder extensions and bumps
-/

@[expose] public section

open OAI.LieTheory.Langlands OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands

open Set Filter Topology

variable {K : Type*} [Group K] [TopologicalSpace K]

instance [IsCompactLie K] (H : OpenSubgroup K) : IsCompactLie H := by
  have : IsLie H := IsLie.of_injective H.toSubgroup.subtype continuous_subtype_val
    Subtype.val_injective
  exact IsLie.isCompactLie _

namespace LieQuotient

variable [IsTopologicalGroup K] (q : LieQuotient K) (H : OpenSubgroup K)

lemma isOpenMap_proj : IsOpenMap q.proj := by
  intro U hU
  apply q.isQuotientMap_proj.isOpen_preimage.mp
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hy, hxy⟩
  have hp : (fun z => y * x⁻¹ * z) ⁻¹' U ∈ 𝓝 x :=
    (continuous_const.mul continuous_id').continuousAt.preimage_mem_nhds
      (by simpa using hU.mem_nhds hy)
  exact mem_of_superset hp fun z hz => ⟨y * x⁻¹ * z, hz, by simp [hxy]⟩

/-- Image open subgroup. -/
def openImage : OpenSubgroup q.G where
  toSubgroup := H.toSubgroup.map q.proj.toMonoidHom
  isOpen' := q.isOpenMap_proj _ H.isOpen

lemma mem_openImage (x : q.G) :
    x ∈ q.openImage H ↔ ∃ y ∈ H, q.proj y = x := Iff.rfl

/-- Surjective restriction map to the image. -/
def projOpen : H →ₜ* q.openImage H :=
  (q.proj.comp H.subtypeₜ).codRestrict _ (fun x => ⟨x, x.2, rfl⟩)

@[simp] lemma projOpen_val (x : H) : (q.projOpen H x : q.G) = q.proj x := rfl

lemma projOpen_surjective : Function.Surjective (q.projOpen H) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

lemma proj_mem_openImage (h : q.kernel ≤ H.toSubgroup) (x : K) :
    q.proj x ∈ q.openImage H ↔ x ∈ H := by
  refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, he⟩
  have : x / y ∈ H := h ((q.proj_eq _ _).mp he.symm)
  simpa using H.mul_mem this hy

end LieQuotient
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LieQuotient

open Set Function Filter Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K]
variable (H : OpenSubgroup K)

/-- All sufficiently fine levels also see a prescribed Lie level on
the open subgroup. -/
theorem eventually_open (q : LieQuotient H) :
    ∀ᶠ r : LieQuotient K in atTop, r.kernel ≤ H.toSubgroup ∧
      ∃ p : r.openImage H →ₜ* q.G, ∀ x, p (r.projOpen H x) = q.proj x := by
  obtain ⟨V, hV, hd⟩ := q.nhds_detection
  have hVm : Subtype.val '' V ∈ 𝓝 (1 : K) :=
    H.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hV
  obtain ⟨r₀, h₀⟩ := exists_kernel_subset hVm
  filter_upwards [eventually_ge_atTop r₀] with r hr
  have hs : (r.kernel : Set K) ⊆ Subtype.val '' V :=
    fun _ hx => h₀ (le_iff.mp hr hx)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨y, -, rfl⟩ := hs hx
    exact y.2
  · refine q.proj.exists_factor_quotient _ ?_ ?_
    · exact (map_continuous _).isClosedMap.isQuotientMap (map_continuous _)
        (r.projOpen_surjective H)
    · rw [ker_proj]
      apply hd
      intro x hx
      have hxk : (x : K) ∈ r.kernel := (r.proj_eq_one _).mp
        (congrArg Subtype.val (show r.projOpen H x = 1 from hx))
      obtain ⟨y, hy, e⟩ := hs hxk
      exact Subtype.ext e ▸ hy

end OAI.NumberTheory.Langlands.LieQuotient

open Set Filter Topology Function
open scoped ContDiff

namespace OAI.NumberTheory.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isCAt_comp_openEmbedding_iff
    {G H : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    [Group H] [TopologicalSpace H] [IsMatrixLie H]
    (i : H →ₜ* G) (hi : IsOpenEmbedding i) {f : G → E} {x : H} {n} :
    IsCAt n (f ∘ i) x ↔ IsCAt n f (i x) := by
  refine ⟨fun h => ?_, fun h => h.comp_hom⟩
  let g (X : LieAlg G) := i x * LieAlg.exp X
  let p := invFun i ∘ g
  have e : i ∘ p =ᶠ[𝓝 0] g := by
    have hr : range i ∈ 𝓝 (i x) := hi.isOpen_range.mem_nhds (mem_range_self _)
    filter_upwards [tendsto_coord _ hr] with X hX
    exact invFun_eq hX
  have hp : PlotAt n p 0 :=
    (plotAt_comp_embedding_iff i hi.isEmbedding).mp ((plotAt_coord ..).congr_of_eventuallyEq e)
  have hx : p 0 = x := hi.injective (by simpa [g] using e.eq_of_nhds)
  rw [← hx] at h
  exact (h.comp_plotAt hp).congr_of_eventuallyEq (e.symm.fun_comp f)

namespace TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]

lemma smooth_extend [IsCompactLie K] (H : OpenSubgroup K) {f : TimeGroup H → E}
    (hf : Smooth f) : Smooth (extend H f) := by
  apply isC_iff_isCAt.mpr
  intro x
  by_cases hx : x ∈ range (incl H)
  · obtain ⟨x, rfl⟩ := hx
    apply (isCAt_comp_openEmbedding_iff (incl H) (isOpenEmbedding_incl H)).mp
    rw [show extend H f ∘ incl H = f from funext (extend_incl H f)]
    exact hf.isCAt x
  · apply (isCAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [(isClosedEmbedding_incl H).isClosed_range.isOpen_compl.mem_nhds hx]
      with y hy using extend_eq_zero H f (mt (mem_range_incl ..).mpr hy)

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K] {H : OpenSubgroup K}
variable {f : TimeGroup H → E}

lemma CylSmooth.extend (hf : CylSmooth f) : CylSmooth (extend H f) := by
  obtain ⟨q, g, hg, rfl⟩ := hf
  obtain ⟨r, hr, p, hp⟩ := (LieQuotient.eventually_open H q).exists
  refine ⟨r, _, smooth_extend (r.openImage H) (hg.comp_hom (map p)), ?_⟩
  funext x
  change TimeGroup.extend H (g ∘ _) x = TimeGroup.extend _ _ (map r.proj x)
  by_cases hx : x ∈ range (incl H)
  · obtain ⟨x, rfl⟩ := hx
    rw [show map r.proj (incl H x) =
          incl (r.openImage H) (map (r.projOpen H) x) from rfl,
        extend_incl, extend_incl]
    exact congrArg g (Prod.ext rfl (hp _).symm)
  · have hx' := mt (mem_range_incl H x).mpr hx
    exact (extend_eq_zero H _ hx').trans (extend_eq_zero _ _
      (mt (r.proj_mem_openImage H hr _).mp hx')).symm

lemma CylTest.extend (hf : CylTest f) : CylTest (extend H f) := by
  refine ⟨hf.cylSmooth.extend, .of_support_subset_isCompact
    (hf.hasCompactSupport.image (map_continuous (incl H))) ?_⟩
  intro x hx
  obtain ⟨x, rfl⟩ : x ∈ range (incl H) := (mem_range_incl H x).mpr
    (by_contra fun h => hx (extend_eq_zero H f h))
  exact ⟨x, subset_tsupport _ (by simpa using hx), rfl⟩

end TimeGroup
end OAI.NumberTheory.Langlands
/-! ## Pulling bumps from levels -/

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

lemma isOpenMap_proj (q : LieQuotient K) : IsOpenMap (map q.proj) :=
  IsOpenMap.id.prodMap q.isOpenMap_proj

lemma tsupport_proj {E : Type*} [Zero E] (q : LieQuotient K) (f : TimeGroup q.G → E) :
    tsupport (f ∘ map q.proj) = map q.proj ⁻¹' tsupport f :=
  ((isOpenMap_proj q).preimage_closure_eq_closure_preimage (map_continuous _) (support f)).symm

variable [CompactSpace K] [T2Space K]

/-- A tubular neighborhood of a compact set contains one seen from a Lie quotient. -/
lemma basis_nhdsSet {S U : Set (TimeGroup K)} (hS : IsCompact S) (hU : U ∈ 𝓝ˢ S) :
    ∃ (q : LieQuotient K) (V : Set (TimeGroup q.G)), IsOpen V ∧ map q.proj '' S ⊆ V ∧
      map q.proj ⁻¹' V ⊆ U := by
  let P (z : TimeGroup K × K) := z.1 * (1, z.2)
  have hs : S ×ˢ {(1 : K)} ⊆ P ⁻¹' interior U := by
    rintro ⟨z, k⟩ ⟨hz, rfl : k = 1⟩
    change z * 1 ∈ interior U
    simpa using mem_interior_iff_mem_nhds.mpr
      (mem_nhdsSet_iff_forall.mp hU z hz)
  obtain ⟨A, B, ho, hb, hSA, h1, h⟩ :=
    generalized_tube_lemma hS isCompact_singleton (isOpen_interior.preimage (by fun_prop)) hs
  obtain ⟨q, hq⟩ := LieQuotient.exists_kernel_subset (hb.mem_nhds (h1 rfl))
  refine ⟨q, map q.proj '' A, isOpenMap_proj q _ ho, image_mono hSA, ?_⟩
  rintro z ⟨x, hx, e⟩
  let k := x.2⁻¹ * z.2
  have he : q.proj x.2 = q.proj z.2 := congrArg Prod.snd e
  have hk : k ∈ B := hq ((q.proj_eq_one _).mp (by simp [k, he]))
  have hxz : P (x, k) = z := by
    ext
    · simpa [P] using congrArg Prod.fst e
    · simp [P, k]
  have hm : P (x, k) ∈ interior U := h (show (x, k) ∈ _ from ⟨hx, hk⟩)
  exact hxz ▸ interior_subset hm

lemma exists_cylTest_bump {S U : Set (TimeGroup K)} (hS : IsCompact S) (hU : U ∈ 𝓝ˢ S) :
    ∃ f : TimeGroup K → ℝ, CylTest f ∧ tsupport f ⊆ U ∧
      (∀ z, f z ∈ Icc 0 1) ∧ f =ᶠ[𝓝ˢ S] 1 := by
  obtain ⟨q, V, ho, hSV, hVU⟩ := basis_nhdsSet hS hU
  have hc := map_continuous (map q.proj)
  obtain ⟨f, hf, hc', hs, hi, he⟩ := exists_smooth_tsupport
    (hS.image hc) (ho.mem_nhdsSet.mpr hSV)
  refine ⟨_, cylTest_map ⟨hf, hc'⟩ q.proj, ?_, fun _ => hi _, ?_⟩
  · rw [tsupport_proj]
    exact (preimage_mono hs).trans hVU
  · exact (hc.tendsto_nhdsSet (mapsTo_image ..)).eventually he

end OAI.NumberTheory.Langlands.TimeGroup
