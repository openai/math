module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Arena.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ChargeBasic

/-! # Slices and strict tilings. The measurable fundamental sets `fund` and `fundK`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real


section
variable {R Γ : Type} [Group Γ] [MulAction Γ R]
  {s t : Set R}

/-- Orbit saturation. -/
def saturate (Γ : Type) [Group Γ] [MulAction Γ R] (s : Set R) : Set R :=
  {x | ∃ g : Γ, g • x ∈ s}

lemma subset_saturate : s ⊆ saturate Γ s :=
  fun x hx ↦ ⟨1, by simpa⟩

@[simp] lemma smul_mem_saturate (g : Γ) (x : R) :
    g • x ∈ saturate Γ s ↔ x ∈ saturate Γ s := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h*g, by simpa [mul_smul]⟩
  · rintro ⟨h,hh⟩
    exact ⟨h*g⁻¹, by simpa [mul_smul]⟩

lemma saturate_eq : saturate Γ s = ⋃ g : Γ, (g • ·) ⁻¹' s := by ext; simp [saturate]


lemma Tiles.slice (hs : Tiles Γ s) : Slice Γ s := by
  intro x hx g hg
  exact (hs x).unique hg (by simpa)

lemma Tiles.saturate_eq (hs : Tiles Γ s) : saturate Γ s = univ :=
  eq_univ_of_forall fun x ↦ (hs x).exists

namespace Slice

lemma unique (hs : Slice Γ s) {x : R} {g h : Γ}
    (hg : g • x ∈ s) (hh : h • x ∈ s) : g = h :=
  mul_inv_eq_one.mp (hs hh (g*h⁻¹) (by simpa [mul_smul]))

lemma tiles (hs : Slice Γ s) (h : ∀ x, x ∈ saturate Γ s) : Tiles Γ s := by
  intro x
  obtain ⟨g,hg⟩ := h x
  exact ⟨g,hg,fun _ hu ↦ hs.unique hu hg⟩

lemma subgroup (hs : Slice Γ s) (K : Subgroup Γ) : Slice K s :=
  fun _ hx g hg ↦ Subtype.ext (hs hx g hg)

lemma union (hs : Slice Γ s) (ht : Slice Γ t)
    (hd : Disjoint (saturate Γ s) t) : Slice Γ (s ∪ t) := by
  rintro x (hx|hx) g (hg|hg)
  · exact hs hx g hg
  · exact False.elim (disjoint_right.mp hd hg ((smul_mem_saturate ..).mpr (subset_saturate hx)))
  · exact False.elim (disjoint_right.mp hd hx ⟨g,hg⟩)
  · exact ht hx g hg

lemma pairwise (hs : Slice Γ s) :
    Pairwise (Function.onFun Disjoint (fun g : Γ ↦ (g • ·) ⁻¹' s)) :=
  fun _ _ ne ↦ disjoint_left.mpr fun _ hg hh ↦ ne (hs.unique hg hh)

end Slice

variable [MeasurableSpace R] [Countable Γ]


lemma measurable_saturate (hm : ∀ g : Γ, Measurable ((g • ·) : R → R))
    (hs : MeasurableSet s) : MeasurableSet (saturate Γ s) := by
  rw [saturate_eq]
  exact MeasurableSet.iUnion fun g ↦ hm g hs

lemma Slice.measure_inter_saturate {μ : Measure R} (ht : Slice Γ t) (hs : MeasurableSet s)
    (htm : MeasurableSet t) (hm : ∀ g : Γ, Measurable ((g • ·) : R → R)) :
    μ (s ∩ saturate Γ t) = ∑' g : Γ, μ (s ∩ (g • ·) ⁻¹' t) := by
  rw [saturate_eq, inter_iUnion]
  exact measure_iUnion (fun _ _ ne ↦ (ht.pairwise ne).mono inter_subset_right inter_subset_right)
    (fun g ↦ hs.inter (hm g htm))

lemma Slice.measure_swap {μ : Measure R} (hs : Slice Γ s) (ht : Slice Γ t)
    (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (h : ∀ g : Γ, MeasurePreserving (g • ·) μ μ) :
    μ (s ∩ saturate Γ t) = μ (t ∩ saturate Γ s) := by
  have hm := fun g ↦ (h g).measurable
  rw [ht.measure_inter_saturate hsm htm hm, hs.measure_inter_saturate htm hsm hm,
    ← (Equiv.inv Γ).tsum_eq]
  apply tsum_congr
  intro g
  rw [← (h g).measure_preimage (hsm.inter (hm _ htm)).nullMeasurableSet]
  congr 1
  ext
  simp [and_comm]

lemma Tiles.measure_inter_saturate {μ : Measure R} (hs : Tiles Γ s) (ht : Slice Γ t)
    (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (h : ∀ g : Γ, MeasurePreserving (g • ·) μ μ) :
    μ (s ∩ saturate Γ t) = μ t := by
  rw [hs.slice.measure_swap ht hsm htm h, hs.saturate_eq, inter_univ]

lemma Tiles.measure_eq {μ : Measure R} (hs : Tiles Γ s) (ht : Tiles Γ t)
    (hsm : MeasurableSet s) (htm : MeasurableSet t)
    (h : ∀ g : Γ, MeasurePreserving (g • ·) μ μ) :
    μ s = μ t := by
  simpa [ht.saturate_eq] using hs.measure_inter_saturate ht.slice hsm htm h


private lemma slices_finite {ι : Type*} (s : ι → Set R) (hs : ∀ i, Slice Γ (s i))
    (hsm : ∀ i, MeasurableSet (s i)) (hm : ∀ g : Γ, Measurable ((g • ·) : R → R))
    (t : Finset ι) :
    ∃ u ⊆ ⋃ i ∈ t, s i, MeasurableSet u ∧ Slice Γ u ∧
      (⋃ i ∈ t, s i) ⊆ saturate Γ u := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact ⟨∅,by simp,MeasurableSet.empty,fun _ hx ↦ hx.elim,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨u,hu,hum,hus,he⟩ := ih
    rw [Finset.set_biUnion_insert]
    refine ⟨u ∪ (s i \ saturate Γ u), union_subset (hu.trans subset_union_right)
      (sdiff_subset.trans subset_union_left), hum.union ((hsm i).diff (measurable_saturate hm hum)),
      hus.union ((hs i).mono sdiff_subset) disjoint_sdiff_right, ?_⟩
    intro x hx
    by_cases hx' : x ∈ saturate Γ u
    · obtain ⟨g,hg⟩ := hx'
      exact ⟨g,Or.inl hg⟩
    · exact subset_saturate (Or.inr ⟨hx.resolve_right (fun h ↦ hx' (he h)),hx'⟩)

end

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R] [T2Space R] [Countable Γ]
  (a : Arena R Γ)


include a in
private lemma compact_slice {s : Set R} (hs : IsCompact s) :
    ∃ u ⊆ s, MeasurableSet u ∧ Slice Γ u ∧ s ⊆ saturate Γ u := by
  choose t ht ht' using a.exists_slice
  obtain ⟨p,hp⟩ := hs.elim_finite_subcover (fun x ↦ interior (t x)) (fun _ ↦ isOpen_interior)
    (fun x _ ↦ mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (ht x)⟩)
  have hu : (⋃ x ∈ p, s ∩ interior (t x)) = s := by
    rw [← inter_iUnion₂, inter_eq_left.mpr hp]
  simpa only [hu] using slices_finite (fun x ↦ s ∩ interior (t x))
    (fun x ↦ (ht' x).mono (inter_subset_right.trans interior_subset))
    (fun _ ↦ hs.measurableSet.inter isOpen_interior.measurableSet) (fun g ↦ (a.emb g).measurable) p

omit [MeasurableSpace R] [BorelSpace R] [T2Space R] [Countable Γ] in
lemma ét_strip {h : ℝ} (hh : a.bottom ≤ h) (i : a.Cusp) :
    ÉtOn (a.tube i) (a.strip i h) :=
  (a.ét_tube i).mono fun _ hz ↦ hh.trans_lt hz.1

omit [T2Space R] [Countable Γ] in
lemma measurable_tube_strip {h : ℝ} (hh : a.bottom ≤ h) (i : a.Cusp) :
    MeasurableSet (a.tube i '' a.strip i h) :=
  (a.ét_strip hh i).measurable_image (a.measurable_strip i)


lemma law_fund : a.FundLaw a.fund := by
  apply Classical.epsilon_spec (p:=a.FundLaw)
  let b := a.bottom + 1
  have hb : a.bottom < b := by unfold b; linarith
  obtain ⟨s,hs,hcore⟩ := a.core hb
  obtain ⟨u,hu,hum,hus,he⟩ := a.compact_slice (hs.diff (a.open_tail hb.le))
  let v := ⋃ i, a.tube i '' a.strip i b
  have hv : v ⊆ a.tail b := by
    intro x hx
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    exact ⟨i,z,hz.1,1,(one_smul _ _).symm⟩
  have hv' : Slice Γ v := by
    intro x hx g hg
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨j,w,hw,h⟩ := mem_iUnion.mp hg
    exact (a.strip_eq hb.le hz hw h.symm).2.2
  have hd : Disjoint (saturate Γ u) v := by
    apply disjoint_left.mpr
    rintro x ⟨g,hg⟩ hx
    exact (hu hg).2 ((a.smul_mem_tail _).mpr (hv hx))

  refine ⟨u ∪ v, hum.union (.iUnion (a.measurable_tube_strip hb.le)),
    (hus.union hv' hd).tiles ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ a.tail b
    · obtain ⟨i,z,hz,g,rfl⟩ := a.tail_strip hb.le hx
      exact ⟨g⁻¹, Or.inr (by rw [inv_smul_smul]; exact mem_iUnion.mpr ⟨i,z,hz,rfl⟩)⟩
    obtain ⟨g,hg|⟨i,z,hz,h⟩⟩ := hcore x
    · obtain ⟨k,hk⟩ := he ⟨hg, by simpa⟩
      exact ⟨k*g,by rw [mul_smul]; exact Or.inl hk⟩
    · exact False.elim (hx ⟨i,z,hz,g⁻¹,by rw [← h,inv_smul_smul]⟩)

  · intro h hh
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp (hx.resolve_left (fun h ↦
        (hu h).2 (a.antitone_tail hh hx')))
      exact ⟨i,z,⟨(a.tube_mem_tail_iff (hb.le.trans hh) i (hb.trans hz.1)).mp hx',hz.2⟩,rfl⟩
    · rintro ⟨i,z,hz,rfl⟩
      exact ⟨Or.inr (mem_iUnion.mpr ⟨i,z,⟨hh.trans_lt hz.1,hz.2⟩,rfl⟩), i,z,hz.1,1,(one_smul _ _).symm⟩

  · intro h
    refine (hs.union (a.compact_block (h':=h) hb)).closure_of_subset ?_
    rintro x ⟨hx|hx,hx'⟩
    · exact Or.inl (hu hx).1
    · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
      have hi : z.im ≤ h := le_of_not_gt fun hi ↦ hx' ⟨i,z,hi,1,(one_smul _ _).symm⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,z,⟨⟨hz.2.1,hz.2.2.le⟩,hz.1.le,hi⟩,rfl⟩)

lemma measurable_fund : MeasurableSet a.fund := a.law_fund.measurable
lemma tiles_fund : Tiles Γ a.fund := a.law_fund.tiles

variable (K : Subgroup Γ)

lemma pairwise_fundK :
    Pairwise (Function.onFun Disjoint (fun q : Γ ⧸ K ↦ (q.out • ·) '' a.fund)) := by
  intro q p ne
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  beta_reduce at h
  have hqp : p.out = q.out := inv_mul_eq_one.mp
    (a.tiles_fund.slice hx (p.out⁻¹*q.out) (by rw [mul_smul,← h, inv_smul_smul]; exact hy))
  exact ne (by simpa using congrArg (QuotientGroup.mk (s:=K)) hqp.symm)

lemma measurable_fundK [K.FiniteIndex] : MeasurableSet (a.fundK K) :=
  MeasurableSet.iUnion fun _ ↦ (a.emb _).measurableSet_image' a.measurable_fund

lemma tiles_fundK [K.Normal] : Tiles K (a.fundK K) := by
  intro x
  obtain ⟨g,hg,huniq⟩ := a.tiles_fund x
  let q := (QuotientGroup.mk g⁻¹ : Γ ⧸ K)
  have hq : q.out * g ∈ K := by
    simpa using (QuotientGroup.eq_iff_div_mem (N:=K) (x:=q.out) (y:=g⁻¹)).mp (by simp [q])
  refine ⟨⟨_,hq⟩,mem_iUnion.mpr ⟨q,_,hg,(mul_smul ..).symm⟩,fun k hk ↦ ?_⟩
  obtain ⟨p,y,hy,h⟩ := mem_iUnion.mp hk
  change p.out • y = (k:Γ) • x at h
  have he := huniq (p.out⁻¹ * k) (by beta_reduce; rw [mul_smul, ← h, inv_smul_smul]; exact hy)
  have hk' : (k:Γ) = p.out * g := by rw [← he,mul_inv_cancel_left]
  have hp : p = q := by
    apply (show (QuotientGroup.mk p.out : Γ ⧸ K) = q → p = q by simp)
    rw [show q = QuotientGroup.mk g⁻¹ from rfl, QuotientGroup.eq_iff_div_mem,
      div_inv_eq_mul, ← hk']
    exact k.property
  exact Subtype.ext (hk'.trans (by rw [hp]))

variable [K.FiniteIndex]

lemma compact_fundK (h : ℝ) : IsCompact (closure (a.fundK K \ a.tail h)) := by
  apply (isCompact_iUnion (fun q : Γ ⧸ K ↦
    (a.law_fund.compact h).image (a.continuous_smul q.out))).closure_of_subset
  rintro x ⟨hx,hx'⟩
  obtain ⟨q,y,hy,rfl⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨q,y,subset_closure ⟨hy,by simpa using hx'⟩,rfl⟩

lemma measure_fundK (μ : Measure R) :
    μ (a.fundK K) = ∑' q : Γ ⧸ K, μ ((q.out • ·) '' a.fund) :=
  measure_iUnion (a.pairwise_fundK K) fun _ ↦ (a.emb _).measurableSet_image' a.measurable_fund

lemma measure_tail (μ : Measure R) {h : ℝ} (hh : a.bottom + 1 ≤ h) :
    μ (a.fundK K ∩ a.tail h) = ∑' q : Γ ⧸ K, ∑' i : a.Cusp,
      μ ((fun z ↦ q.out • a.tube i z) '' a.strip i h) := by
  have hh' : a.bottom ≤ h := by linarith
  rw [fundK, iUnion_inter, measure_iUnion
    (fun _ _ ne ↦ (a.pairwise_fundK K ne).mono inter_subset_left inter_subset_left)
    (fun q ↦ ((a.emb q.out).measurableSet_image' a.measurable_fund).inter
      (a.open_tail hh').measurableSet)]
  apply tsum_congr
  intro q
  rw [← image_inter_preimage, show ((q.out • ·) ⁻¹' a.tail h) = a.tail h by ext; simp,
    a.law_fund.high h hh, image_iUnion,
    measure_iUnion _ (fun i ↦ (a.emb _).measurableSet_image' (a.measurable_tube_strip hh' i))]
  · simp [image_image]
  · intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩ ⟨_,⟨w,hw,rfl⟩,e⟩
    exact ne (a.strip_eq hh' hz hw ((one_smul Γ _).trans ((a.emb _).injective e.symm))).1
end Arena

section
variable {R Γ : Type} [Group Γ] [MulAction Γ R] [MeasurableSpace R]
  {K L : Subgroup Γ} {μ : Measure R}

/-- Finite period measure. -/
def FinPeriodM (Γ : Type) [Group Γ] [MulAction Γ R] (μ : Measure R) : Prop :=
  ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsPeriodM K μ

lemma IsPeriodM.mono (hμ : IsPeriodM K μ) (h : L ≤ K) : IsPeriodM L μ :=
  fun g hg ↦ hμ g (h hg)

lemma IsPeriodM.finPeriod [K.FiniteIndex] (hμ : IsPeriodM K μ) : FinPeriodM Γ μ :=
  ⟨K.normalCore,inferInstance,inferInstance,hμ.mono K.normalCore_le⟩

@[simp] lemma isPeriodM_zero : IsPeriodM K (0 : Measure R) :=
  isPeriodM_iff.mpr fun _ _ ↦ ⟨aemeasurable_zero_measure, Measure.map_zero _⟩

@[simp] lemma finPeriodM_zero : FinPeriodM Γ (0 : Measure R) :=
  IsPeriodM.finPeriod (K:=⊤) isPeriodM_zero

lemma FinPeriodM.both {ν : Measure R} (hμ : FinPeriodM Γ μ) (hν : FinPeriodM Γ ν) :
    ∃ K : Subgroup Γ, K.Normal ∧ K.FiniteIndex ∧ IsPeriodM K μ ∧ IsPeriodM K ν := by
  obtain ⟨P,_,_,hP⟩ := hμ
  obtain ⟨Q,_,_,hQ⟩ := hν
  exact ⟨P ⊓ Q,inferInstance,inferInstance,hP.mono inf_le_left,hQ.mono inf_le_right⟩

end

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R]
  (a : Arena R Γ)
  {μ ν : Measure R} {K : Subgroup Γ}

include a

namespace IsPeriodM

lemma preserving (hμ : IsPeriodM K μ) (k : K) : MeasurePreserving (k • ·) μ μ :=
  ⟨(a.emb k).measurable, (isPeriodM_iff.mp hμ k k.property).2⟩

lemma image (hμ : IsPeriodM K μ) {g : Γ} (hg : g ∈ K) (s : Set R) :
    μ ((g • ·) '' s) = μ s := by
  conv_lhs =>
    rw [← (isPeriodM_iff.mp hμ g hg).2, (a.emb g).map_apply, preimage_image_eq _ (a.emb g).injective]

lemma image_eq [K.Normal] (hμ : IsPeriodM K μ) {g h : Γ}
    (he : (QuotientGroup.mk g : Γ ⧸ K) = QuotientGroup.mk h) (s : Set R) :
    μ ((g • ·) '' s) = μ ((h • ·) '' s) := by
  conv_rhs => rw [← hμ.image a (QuotientGroup.eq_iff_div_mem.mp he), image_image]
  simp [← mul_smul]

protected lemma add (hμ : IsPeriodM K μ) (hν : IsPeriodM K ν) : IsPeriodM K (μ + ν) := by
  rw [isPeriodM_iff] at hμ hν ⊢
  intro g hg
  refine ⟨(a.emb g).measurable.aemeasurable, ?_⟩
  rw [Measure.map_add _ _ (a.emb g).measurable, (hμ g hg).2, (hν g hg).2]

omit a [TopologicalSpace R] [Surface R] [BorelSpace R] in
protected lemma smul (hμ : IsPeriodM K μ) (c : ℝ≥0∞) : IsPeriodM K (c • μ) := by
  rw [isPeriodM_iff] at hμ ⊢
  intro g hg
  obtain ⟨hm, he⟩ := hμ g hg
  refine ⟨hm.smul_measure c, ?_⟩
  rw [Measure.map_smul c hm, he]

end IsPeriodM

protected lemma FinPeriodM.add (hμ : FinPeriodM Γ μ) (hν : FinPeriodM Γ ν) :
    FinPeriodM Γ (μ + ν) := by
  obtain ⟨_,_,_,h₁,h₂⟩ := hμ.both hν
  exact (h₁.add a h₂).finPeriod

omit a [TopologicalSpace R] [Surface R] [BorelSpace R] in
protected lemma FinPeriodM.smul (hμ : FinPeriodM Γ μ) (c : ℝ≥0∞) :
    FinPeriodM Γ (c • μ) := by
  obtain ⟨_,_,_,h⟩ := hμ
  exact (h.smul c).finPeriod

omit a [TopologicalSpace R] [Surface R] [BorelSpace R] in
lemma index_ne_zero (K : Subgroup Γ) [K.FiniteIndex] : (K.index : ℝ≥0∞) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

namespace Arena
variable [T2Space R] [Countable Γ] [K.Normal] [K.FiniteIndex]

private lemma measure_fundK_reindex (hμ : IsPeriodM K μ) (F : Γ ⧸ K → Γ)
    (e : Equiv.Perm (Γ ⧸ K)) (he : ∀ q, QuotientGroup.mk (F q) = e q) :
    ∑' q, μ ((F q • ·) '' a.fund) = μ (a.fundK K) := by
  conv_rhs => rw [a.measure_fundK, ← e.tsum_eq]
  exact tsum_congr fun q ↦ hμ.image_eq a (by simp [he]) _

omit a [Countable Γ] in
lemma tsum_quot_const (K : Subgroup Γ) [K.FiniteIndex] (x : ℝ≥0∞) :
    ∑' _ : Γ ⧸ K, x = K.index * x := by
  let := Fintype.ofFinite (Γ ⧸ K)
  simp [tsum_fintype, Subgroup.index, Nat.card_eq_fintype_card]

private lemma measure_consistent (hμ : IsPeriodM K μ)
    {L : Subgroup Γ} [L.Normal] [L.FiniteIndex] (hν : IsPeriodM L μ) :
    μ (a.fundK K) / K.index = μ (a.fundK L) / L.index := by
  rw [ENNReal.div_eq_div_iff (index_ne_zero L) (by simp) (index_ne_zero K) (by simp),
    ← tsum_quot_const, ← tsum_quot_const]
  calc
    _ = ∑' q : Γ ⧸ L, ∑' p : Γ ⧸ K, μ (((p.out*q.out) • ·) '' a.fund) :=
      tsum_congr fun q ↦ (a.measure_fundK_reindex hμ (fun p ↦ p.out*q.out)
        (Equiv.mulRight (QuotientGroup.mk q.out)) (by simp)).symm
    _ = _ := ENNReal.tsum_comm.trans (tsum_congr fun p ↦
      a.measure_fundK_reindex hν (fun q ↦ p.out*q.out)
        (Equiv.mulLeft (QuotientGroup.mk p.out)) (by simp))

lemma total_eq (hμ : IsPeriodM K μ) :
    a.total μ = μ (a.fundK K) / K.index := by
  have hex : ∃ m : ℝ≥0∞, ∀ L : Subgroup Γ, L.Normal → L.FiniteIndex → IsPeriodM L μ →
      m = μ (a.fundK L) / L.index :=
    ⟨_,fun L _ _ hν ↦ a.measure_consistent hμ hν⟩
  exact Classical.epsilon_spec hex K inferInstance inferInstance hμ

lemma total_mul_index (hμ : IsPeriodM K μ) :
    a.total μ * K.index = μ (a.fundK K) := by
  rw [a.total_eq hμ, ENNReal.div_mul_cancel (index_ne_zero K) (by simp)]

lemma total_lt_top (hμ : IsPeriodM K μ) :
    a.total μ < ∞ ↔ μ (a.fundK K) < ∞ := by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_⟩
  · rw [← a.total_mul_index hμ]
    exact ENNReal.mul_lt_top h (by simp)
  · rw [a.total_eq hμ]
    exact ENNReal.div_lt_top h.ne (index_ne_zero K)

lemma toReal_total (hμ : IsPeriodM K μ) :
    (a.total μ).toReal = μ.real (a.fundK K) / K.index := by
  rw [a.total_eq hμ, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rfl

lemma total_eq_fund (hμ : IsPeriodM (⊤ : Subgroup Γ) μ) :
    a.total μ = μ a.fund := by
  rw [a.total_eq hμ, measure_fundK,
    tsum_congr (fun q : Γ ⧸ (⊤ : Subgroup Γ) ↦ hμ.image a (g:=q.out) trivial a.fund), tsum_quot_const]
  simp

@[simp] lemma total_zero : a.total 0 = 0 := a.total_eq_fund isPeriodM_zero

lemma total_add (hμ : FinPeriodM Γ μ) (hν : FinPeriodM Γ ν) :
    a.total (μ + ν) = a.total μ + a.total ν := by
  obtain ⟨_,_,_,h₁,h₂⟩ := hμ.both hν
  rw [a.total_eq (h₁.add a h₂), a.total_eq h₁, a.total_eq h₂, Measure.add_apply, ENNReal.add_div]

lemma total_smul (hμ : FinPeriodM Γ μ) (c : ℝ≥0∞) :
    a.total (c • μ) = c * a.total μ := by
  obtain ⟨_,_,_,h⟩ := hμ
  rw [a.total_eq (h.smul c), a.total_eq h, Measure.smul_apply, smul_eq_mul]
  exact mul_assoc ..

lemma total_mono (hμ : FinPeriodM Γ μ) (hν : FinPeriodM Γ ν) (hle : μ ≤ ν) :
    a.total μ ≤ a.total ν := by
  obtain ⟨_,_,_,h₁,h₂⟩ := hμ.both hν
  rw [a.total_eq h₁, a.total_eq h₂]
  exact ENNReal.div_le_div_right (hle _) _

lemma slice_le (hμ : IsPeriodM K μ) {s : Set R} (hs : Slice K s) (hsm : MeasurableSet s) :
    μ s ≤ a.total μ * K.index := by
  rw [a.total_mul_index hμ, ← (a.tiles_fundK K).measure_inter_saturate hs
    (a.measurable_fundK K) hsm (hμ.preserving a)]
  exact measure_mono inter_subset_left

lemma compact_le_total {s : Set R} (hs : IsCompact s) :
    ∃ C : ℕ, ∀ K : Subgroup Γ, K.Normal → K.FiniteIndex →
      ∀ μ : Measure R, IsPeriodM K μ → μ s ≤ C * (a.total μ * K.index) := by
  choose t ht ht' using a.exists_slice
  obtain ⟨p,_,hp⟩ := hs.elim_nhds_subcover (fun x ↦ interior (t x)) fun x _ ↦
    interior_mem_nhds.mpr (ht x)
  refine ⟨p.card,fun K _ _ μ hμ ↦ (measure_mono hp).trans ((measure_biUnion_finset_le ..).trans ?_)⟩
  simpa using Finset.sum_le_sum (s:=p) fun i _ ↦ a.slice_le hμ
    (((ht' i).mono interior_subset).subgroup K) isOpen_interior.measurableSet

lemma total_zero_iff (hμ : FinPeriodM Γ μ) :
    a.total μ = 0 ↔ μ = 0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.symm ▸ a.total_zero⟩
  obtain ⟨K,_,_,h₁⟩ := hμ
  apply Measure.measure_univ_eq_zero.mp
  rw [← (a.tiles_fundK K).saturate_eq, saturate_eq]
  refine measure_iUnion_null fun k ↦ ?_
  rw [(h₁.preserving a k).measure_preimage (a.measurable_fundK K).nullMeasurableSet,
    ← a.total_mul_index h₁,h,zero_mul]

end Arena

lemma IsPeriodM.map_smul [hK : K.Normal] (hμ : IsPeriodM K μ) (g : Γ) :
    IsPeriodM K (Measure.map (g • ·) μ) := by
  rw [isPeriodM_iff] at hμ ⊢
  intro k hk
  refine ⟨(a.emb k).measurable.aemeasurable, ?_⟩
  rw [Measure.map_map (a.emb k).measurable (a.emb g).measurable]
  conv_rhs =>
    rw [← (hμ _ (hK.conj_mem _ hk g⁻¹)).2,
      Measure.map_map (a.emb _).measurable (a.emb _).measurable]
  simp +instances [Function.comp_def,mul_smul]

lemma Arena.total_map_smul [T2Space R] [Countable Γ] (hμ : FinPeriodM Γ μ) (g : Γ) :
    a.total (Measure.map (g • ·) μ) = a.total μ := by
  obtain ⟨K,_,_,h⟩ := hμ
  rw [a.total_eq (h.map_smul a g), a.total_eq h, a.measure_fundK K,
    ← a.measure_fundK_reindex h (fun p ↦ g⁻¹*p.out)
      (Equiv.mulLeft (QuotientGroup.mk g⁻¹)) (by simp)]
  congr 1
  apply tsum_congr
  intro p
  rw [(a.emb g).map_apply]
  congr 1
  ext x
  simp [mul_smul,inv_smul_eq_iff]


variable [SecondCountableTopology R]
  {M : Type*} [PseudoMetricSpace M] {f : R → M}

lemma Charge.pre_smul (c : Charge M) (f : R → M) (g : Γ) :
    c.mass (f ∘ (g • ·)) = Measure.map (g⁻¹ • ·) (c.mass f) := by
  ext s hs
  rw [← c.ét (fun x _ ↦ a.ét_smul g x) (a.emb g).injective.injOn _ hs, (a.emb g⁻¹).map_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; simpa
  · exact fun hx ↦ ⟨_,hx,smul_inv_smul ..⟩

lemma IsPeriod.mass (h : IsPeriod K f) (c : Charge M) :
    IsPeriodM K (c.mass f) := by
  rw [isPeriodM_iff]
  intro g hg
  refine ⟨(a.emb g).measurable.aemeasurable, ?_⟩
  simpa [show f ∘ (g⁻¹ • ·) = f from funext (h _ (K.inv_mem hg))]
    using (c.pre_smul a f g⁻¹).symm

lemma FinPeriod.mass (h : FinPeriod Γ f) (c : Charge M) :
    FinPeriodM Γ (c.mass f) := by
  obtain ⟨_,_,_,h⟩ := h
  exact (h.mass a c).finPeriod

namespace Arena

variable {X : Type*} [MetricSpace X] (c : Charge X) {f : R → X}

lemma energy_nonneg : 0 ≤ a.energy c f := ENNReal.toReal_nonneg

variable [T2Space R] [Countable Γ]

lemma energy_eq [K.Normal] [K.FiniteIndex] (h : IsPeriod K f) :
    a.energy c f = (c.mass f).real (a.fundK K) / K.index :=
  a.toReal_total (h.mass a c)

lemma energy_eq_fund (h : IsPeriod (⊤ : Subgroup Γ) f) :
    a.energy c f = (c.mass f).real a.fund := by
  rw [energy,a.total_eq_fund (h.mass a c)]
  rfl

lemma energy_pre_smul (h : FinPeriod Γ f) (g : Γ) :
    a.energy c (f ∘ (g • ·)) = a.energy c f := by
  rw [energy, c.pre_smul a, a.total_map_smul (h.mass a c)]
  rfl

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
