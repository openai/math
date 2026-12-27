module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageWindow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageCalc
public import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Partition of unity -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Set Function TopologicalSpace
open scoped Topology ContDiff

namespace BSD.Plate

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

namespace Stage

variable {M : Stage X} {N : Stage Y} {P : Stage Z} {Q : Stage W}
variable {x : X} {y : Y} {z : Z}

variable {ι : Type*}

structure Unity (M : Stage X) (r : ι → X → ℝ) : Prop where
  smooth : ∀ i, M.Smooth (Room ℝ) (r i)
  nonneg : ∀ i x, 0 ≤ r i x
  finite : LocallyFinite fun i => support (r i)
  sum : ∀ x, ∑ᶠ i, r i x = 1

namespace Unity

variable {r : ι → X → ℝ}

theorem le_one (h : M.Unity r) (i : ι) (x : X) : r i x ≤ 1 :=
  (single_le_finsum i (f := fun i => r i x) (h.finite.point_finite x)
    (fun i => h.nonneg i x)).trans (h.sum x).le

theorem pos (h : M.Unity r) (x : X) : ∃ i, 0 < r i x := by
  by_contra! hx
  have hr (i : ι) : r i x = 0 := (hx i).antisymm (h.nonneg i x)
  simpa [hr] using h.sum x

theorem closedFinite (h : M.Unity r) : LocallyFinite fun i => tsupport (r i) :=
  h.finite.closure

theorem sum_univ [Fintype ι] (h : M.Unity r) (x : X) : ∑ i, r i x = 1 := by
  simpa only [finsum_eq_sum_of_fintype] using h.sum x

theorem sum_of_active (h : M.Unity r) {s : Finset ι} (hs : ∀ i, r i x ≠ 0 → i ∈ s) :
    ∑ i ∈ s, r i x = 1 :=
  (finsum_eq_sum_of_support_subset _ (fun i hi => hs i hi)).symm.trans (h.sum x)

theorem pull (h : M.Unity r) {f : Y → X} (hf : N.Smooth M f) :
    N.Unity (fun i y => r i (f y)) :=
  ⟨fun i => hf.trans (h.smooth i), fun i y => h.nonneg i (f y),
   h.finite.preimage_continuous hf.continuous, fun y => h.sum (f y)⟩

end Unity

theorem SmoothAt.finsum {f : ι → X → E}
    (hf : ∀ i, M.SmoothAt (Room E) (f i) x)
    (lf : LocallyFinite fun i => support (f i)) :
    M.SmoothAt (Room E) (fun x => ∑ᶠ i, f i x) x := by
  obtain ⟨u,hu,hfin⟩ := lf x
  refine (SmoothAt.sum (s := hfin.toFinset) (fun i _ => hf i)).congr ?_
  filter_upwards [hu] with y hy
  exact (finsum_eq_sum_of_support_subset _
    (fun i hi => hfin.mem_toFinset.mpr ⟨y,hi,hy⟩)).symm

theorem Smooth.finsum {f : ι → X → E}
    (hf : ∀ i, M.Smooth (Room E) (f i))
    (lf : LocallyFinite fun i => support (f i)) :
    M.Smooth (Room E) (fun x => ∑ᶠ i, f i x) :=
  fun x => SmoothAt.finsum (fun i => hf i x) lf

theorem unity_normalize {f : ι → X → ℝ} (hf : ∀ i, M.Smooth (Room ℝ) (f i))
    (lf : LocallyFinite fun i => support (f i)) (hn : ∀ i x, 0 ≤ f i x)
    (hp : ∀ x, ∃ i, 0 < f i x) :
    ∃ r, M.Unity r ∧ ∀ i, tsupport (r i) = tsupport (f i) := by
  let s := fun x => ∑ᶠ i, f i x
  have hpos (x) : 0 < s x :=
    finsum_pos (fun i => hn i x) (hp x) (lf.point_finite x)
  let r := fun i x => f i x * (s x)⁻¹
  have e (i) : support (r i) = support (f i) := by
    ext x
    simp [r, (hpos x).ne']
  refine ⟨r, ⟨?_,?_,lf.subset (fun i => (e i).le),?_⟩,
    fun i => congrArg closure (e i)⟩
  · exact fun i => (hf i).mul ((Smooth.finsum hf lf).inv fun x => (hpos x).ne')
  · exact fun i x => mul_nonneg (hn i x) (inv_nonneg.mpr (hpos x).le)
  · intro x
    exact (finsum_mul _ _).symm.trans (mul_inv_cancel₀ (hpos x).ne')

variable (M)

private theorem bump_aux {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ r, M.Smooth (Room ℝ) r ∧ (∀ x, 0 ≤ r x) ∧ HasCompactSupport r ∧
      tsupport r ⊆ s ∧ r x = 1 := by
  let H := EuclideanSpace ℝ (Fin (M.dim x))
  obtain ⟨f,w,h0,hr⟩ := M.exists_window_of_dim (E := H) hs finrank_euclideanSpace_fin.symm
  let b : ContDiffBump (0 : H) := ⟨1,2,by norm_num,by norm_num⟩
  have hc := b.hasCompactSupport
  refine ⟨extend f b 0, w.smooth_extend (smooth_room_iff.mpr b.contDiff) hc,
    ?_, w.compact_extend hc, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ range f
    · obtain ⟨t,rfl⟩ := hy
      rw [w.inj.extend_apply]; exact b.nonneg
    · exact (extend_apply' _ (0 : X → ℝ) _ hy).ge
  · rw [w.tsupport_extend hc]
    exact (image_subset_range ..).trans hr
  · refine (congrArg _ h0.symm).trans ((w.inj.extend_apply b _ 0).trans ?_)
    exact b.one_of_mem_closedBall (by simp [b])

theorem partition_compact (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ (α : Type) (r : α → X → ℝ), M.Unity r ∧
      (∀ a, HasCompactSupport (r a)) ∧ ∀ a, ∃ i, tsupport (r a) ⊆ U i := by
  let p := fun (x : X) (f : X → ℝ) =>
    M.Smooth (Room ℝ) f ∧ (∀ y, 0 ≤ f y) ∧ HasCompactSupport f ∧
      x ∈ support f ∧ ∃ i, tsupport f ⊆ U i
  have basis (x) : (𝓝 x).HasBasis (p x) support := by
    refine ⟨fun s => ⟨fun hs => ?_,?_⟩⟩
    · obtain ⟨i,hx⟩ := hc x
      obtain ⟨f,hf,hn,hk,ht,h1⟩ := M.bump_aux (inter_mem hs ((ho i).mem_nhds hx))
      exact ⟨f, ⟨hf,hn,hk,by simp [h1],i,ht.trans inter_subset_right⟩,
        subset_closure.trans (ht.trans inter_subset_left)⟩
    · rintro ⟨f,hp,hs⟩
      exact mem_of_superset (hp.1.continuous.isOpen_support.mem_nhds hp.2.2.2.1) hs
  have := M.t2
  have := M.secondCountable
  have := M.locallyCompactSpace
  obtain ⟨α,c,f,hf,cover,lf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis basis
  have pos (x : X) : ∃ a, 0 < f a x := by
    obtain ⟨a,ha⟩ := iUnion_eq_univ_iff.mp cover x
    exact ⟨a, ((hf a).2.1 x).lt_of_ne (Ne.symm ha)⟩
  obtain ⟨r,hr,he⟩ := unity_normalize (fun a => (hf a).1) lf
    (fun a => (hf a).2.1) pos
  refine ⟨α,r,hr,fun a => ?_,fun a => ?_⟩
  · rw [HasCompactSupport,he]
    exact (hf a).2.2.1
  · simpa only [he] using (hf a).2.2.2.2

/-- Precise smooth partition of unity. -/
theorem partition (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ r, M.Unity r ∧ ∀ i, tsupport (r i) ⊆ U i := by
  obtain ⟨α,f,h,_,hf⟩ := M.partition_compact U ho hc
  choose g hg using hf
  let G := fun i => {a // g a = i}
  let s := fun i x => ∑ᶠ a : G i, f a.val x
  have lf (i) : LocallyFinite fun a : G i => support (f a.val) :=
    h.finite.comp_injective Subtype.val_injective
  have hs (i) : support (s i) ⊆ ⋃ a : G i, support (f a.val) := by
    intro x hx
    by_contra hy
    have hz (a : G i) : f a.val x = 0 := by
      by_contra h'
      exact hy (mem_iUnion.mpr ⟨a,h'⟩)
    exact hx (by simp [s,hz])
  have sl : LocallyFinite fun i => support (s i) := by
    intro x
    obtain ⟨v,hv,hfin⟩ := h.finite x
    refine ⟨v,hv,(hfin.image g).subset ?_⟩
    rintro i ⟨y,hy,hyv⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs i hy)
    exact ⟨a.val, ⟨y,ha,hyv⟩, a.property⟩
  have sn (i x) : 0 ≤ s i x := finsum_nonneg fun a => h.nonneg a.val x
  have sp (x) : ∃ i, 0 < s i x := by
    obtain ⟨a,ha⟩ := h.pos x
    exact ⟨g a, finsum_pos (fun b => h.nonneg b.val x) ⟨⟨a,rfl⟩,ha⟩
      ((lf _).point_finite x)⟩
  have ss (i) : M.Smooth (Room ℝ) (s i) :=
    Smooth.finsum (fun a => h.smooth a.val) (lf i)
  obtain ⟨r,hr,he⟩ := unity_normalize ss sl sn sp
  refine ⟨r,hr,fun i => ?_⟩
  rw [he]
  refine (closure_mono (hs i)).trans ?_
  rw [(lf i).closure_iUnion]
  exact iUnion_subset fun a => (hg a.val).trans (by rw [a.property])

theorem cutoff {s t : Set X} (hs : IsClosed s) (ht : ∀ x ∈ s, t ∈ 𝓝 x) :
    ∃ f, M.Smooth (Room ℝ) f ∧ (∀ x, f x ∈ Icc 0 1) ∧ tsupport f ⊆ t ∧
      ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = 1 := by
  let U : Bool → Set X := fun b => cond b (interior t) sᶜ
  have ho : ∀ i, IsOpen (U i) := by
    rintro (_|_)
    · exact hs.isOpen_compl
    · exact isOpen_interior
  have hc (x) : ∃ i, x ∈ U i := by
    by_cases hx : x ∈ s
    · exact ⟨true,mem_interior_iff_mem_nhds.mpr (ht x hx)⟩
    · exact ⟨false,hx⟩
  obtain ⟨r,h,hU⟩ := M.partition U ho hc
  refine ⟨r true,h.smooth _,fun x => ⟨h.nonneg _ x,h.le_one _ x⟩,
    (hU true).trans interior_subset, fun x hx => ?_⟩
  have h0 : x ∉ tsupport (r false) := fun hn => hU false hn hx
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h0] with y hy
  simpa only [Fintype.sum_bool,hy,Pi.zero_apply,add_zero] using h.sum_univ y

theorem cutoff_compact {s t : Set X} (hs : IsCompact s) (ht : ∀ x ∈ s, t ∈ 𝓝 x) :
    ∃ f, M.Smooth (Room ℝ) f ∧ (∀ x, f x ∈ Icc 0 1) ∧ HasCompactSupport f ∧
      tsupport f ⊆ t ∧ ∀ x ∈ s, ∀ᶠ y in 𝓝 x, f y = 1 := by
  have := M.t2
  have := M.locallyCompactSpace
  obtain ⟨k,hk,hsk⟩ := exists_compact_superset hs
  obtain ⟨f,hf,hb,hsupp,he⟩ := M.cutoff hs.isClosed fun x hx =>
    inter_mem (ht x hx) (mem_interior_iff_mem_nhds.mp (hsk hx))
  exact ⟨f,hf,hb,hk.of_isClosed_subset (isClosed_tsupport _) (hsupp.trans inter_subset_right),
    hsupp.trans inter_subset_left,he⟩

theorem bump {t : Set X} (ht : t ∈ 𝓝 x) :
    ∃ f, M.Smooth (Room ℝ) f ∧ (∀ x, f x ∈ Icc 0 1) ∧ HasCompactSupport f ∧
      tsupport f ⊆ t ∧ ∀ᶠ y in 𝓝 x, f y = 1 := by
  simpa only [mem_singleton_iff, forall_eq] using M.cutoff_compact
    (isCompact_singleton (x := x)) (t := t) (by simpa)

variable {M}

theorem Smooth.smul_tsupport {r : X → ℝ} (hr : M.Smooth (Room ℝ) r) {f : X → E}
    (hf : ∀ x ∈ tsupport r, M.SmoothAt (Room E) f x) :
    M.Smooth (Room E) (fun x => r x • f x) := by
  intro x
  by_cases hx : x ∈ tsupport r
  · exact (hr x).smul (hf x hx)
  · refine (M.smoothAt_const _ (c := 0)).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [hy,Pi.zero_apply,zero_smul]

theorem exists_smooth_compact {s t : Set X} (hs : IsCompact s)
    (ht : ∀ x ∈ s, t ∈ 𝓝 x) {f : X → E} (hf : ∀ x ∈ s, M.SmoothAt (Room E) f x) :
    ∃ g, M.Smooth (Room E) g ∧ HasCompactSupport g ∧ tsupport g ⊆ t ∧
      ∀ x ∈ s, f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,_,hc,hsupp,he⟩ := M.cutoff_compact hs (t := t ∩ {x | M.SmoothAt (Room E) f x})
    (fun x hx => inter_mem (ht x hx) (hf x hx).eventually)
  refine ⟨_, hr.smul_tsupport (f := f) (fun _ hx => (hsupp hx).2),
    hc.smul_right (f' := f),
    (tsupport_smul_subset_left _ _).trans (hsupp.trans inter_subset_left),
    fun x hx => ?_⟩
  filter_upwards [he x hx] with y hy
  rw [hy,one_smul]

theorem SmoothAt.exists_smooth_compact {f : X → E} (hf : M.SmoothAt (Room E) f x)
    {t : Set X} (ht : t ∈ 𝓝 x) :
    ∃ g, M.Smooth (Room E) g ∧ HasCompactSupport g ∧ tsupport g ⊆ t ∧ f =ᶠ[𝓝 x] g := by
  simpa using Stage.exists_smooth_compact (isCompact_singleton (x := x))
    (t := t) (by simpa) (M := M) (f := f) (by simpa)

/-- Every smooth germ between stages has a global representative.
The image may be confined to an arbitrary neighborhood. -/
theorem SmoothAt.exists_smooth {f : X → Y} (hf : M.SmoothAt N f x)
    {u : Set Y} (hu : u ∈ 𝓝 (f x)) :
    ∃ g, M.Smooth N g ∧ range g ⊆ u ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨c,w,h0,hru⟩ := N.exists_window hu
  have := hf.trans_of_eq (w.localIso 0).smooth_inv h0.symm
  obtain ⟨g,hg,_,_,he⟩ := this.exists_smooth_compact univ_mem
  refine ⟨_, hg.trans w.smooth, ?_, ?_⟩
  · rintro _ ⟨_,rfl⟩
    exact hru (mem_range_self _)
  have h := (w.localIso 0).right
  have hy : ∀ᶠ y in 𝓝 (f x), c (invFun c y) = y := by rw [h0] at h; exact h
  filter_upwards [he,hf.continuousAt.eventually hy] with y hy₁ hy₂
  rw [← hy₁,hy₂]

variable (M)

theorem select_convex {s : X → Set E} (hs : ∀ x, Convex ℝ (s x))
    (hl : ∀ x, ∃ f, M.SmoothAt (Room E) f x ∧ ∀ᶠ y in 𝓝 x, f y ∈ s y) :
    ∃ f, M.Smooth (Room E) f ∧ ∀ x, f x ∈ s x := by
  choose f hf hg using hl
  let U := fun x => interior {y | M.SmoothAt (Room E) (f x) y ∧ f x y ∈ s y}
  obtain ⟨r,h,hU⟩ := M.partition U (fun _ => isOpen_interior) (fun x =>
    ⟨x, mem_interior_iff_mem_nhds.mpr ((hf x).eventually.and (hg x))⟩)
  have sm (x) := (h.smooth x).smul_tsupport (f := f x)
    (fun y hy => (interior_subset (hU x hy)).1)
  have sub (x) : support (fun y => r x y • f x y) ⊆ support (r x) :=
    fun _ hy hz => hy (by simp [hz])
  refine ⟨_, Smooth.finsum sm (h.finite.subset sub), fun x => ?_⟩
  have fin := h.finite.point_finite x
  have ss (i) (hi : r i x ≠ 0) : i ∈ fin.toFinset := fin.mem_toFinset.mpr hi
  rw [finsum_eq_sum_of_support_subset _ (fun i hi => ss i (sub i hi))]
  refine (hs x).sum_mem (fun i _ => h.nonneg i x) (h.sum_of_active ss) (fun i hi => ?_)
  exact (interior_subset (hU i (subset_closure (fin.mem_toFinset.mp hi)))).2

end Stage
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
