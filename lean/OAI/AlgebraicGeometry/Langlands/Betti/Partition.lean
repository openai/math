module

public import OAI.AlgebraicGeometry.Langlands.Betti.Local
public import OAI.AlgebraicGeometry.Langlands.Betti.Smooth
public import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Compactness.Paracompact

/-!
Smooth cutoff and partitions of unity on complex manifolds.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Betti

open Filter Topology Set

variable {X : Type} [TopologicalSpace X] {ι : Type*}

/-- A locally finite family has only finitely many nonempty members
over a suitable neighborhood. -/
lemma finite_near {s : ι → Set X} (hs : LocallyFinite s) (x : X) :
    ∃ r : Finset ι, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ s i → i ∈ r := by
  obtain ⟨u,hu,h⟩ := hs x
  refine ⟨h.toFinset, ?_⟩
  filter_upwards [hu] with y hy i hi
  exact h.mem_toFinset.mpr ⟨y,hi,hy⟩

variable [PlotSpace X]

lemma PSmooth.finsum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → X → E} (hf : ∀ i, PSmooth (f i))
    (hl : LocallyFinite fun i => Function.support (f i)) :
    PSmooth (fun x => ∑ᶠ i, f i x) := by
  intro x
  obtain ⟨r,h⟩ := finite_near hl x
  refine (PSmooth.sum (s := r) (fun i _ => hf i) x).congr ?_
  filter_upwards [h] with y hy
  exact (finsum_eq_sum_of_support_subset _ hy).symm

variable {s u : Set X}

/-- A nonnegative bump within a patch. -/
lemma psmooth_bump [Nice X] {x : X} (hu : u ∈ 𝓝 x) :
    ∃ f : X → ℝ, PSmooth f ∧ (∀ y, 0 ≤ f y) ∧ tsupport f ⊆ u ∧ f x = 1 := by
  obtain ⟨n,e,hx⟩ := Nice.patch x
  have hz := e.map_target hx
  have h : e.source ∩ (e ⁻¹' u) ∈ 𝓝 (e.symm x) :=
    inter_mem (e.open_source.mem_nhds hz)
      ((e.plot hz).continuousAt (by rwa [e.right_inv hx]))
  obtain ⟨g,hg,hk,hcd,hn,hgx⟩ := exists_contDiff_tsupport_subset (n := ⊤) h
  classical
  let f := e.target.indicator (g ∘ e.symm)
  have he : Function.support f ⊆ e '' tsupport g := by
    intro y hy
    simp [f] at hy
    exact ⟨_, subset_closure hy.2, e.right_inv hy.1⟩
  have he' : tsupport f ⊆ e '' tsupport g :=
    closure_minimal he (hk.image_of_continuousOn
      (e.continuousOn.mono (fun _ h => (hg h).1))).isClosed
  refine ⟨f, ?_, indicator_nonneg (fun _ _ => (hn ⟨_,rfl⟩).1),
    he'.trans (image_subset_iff.mpr fun _ h => (hg h).2), by simp [f, hx, hgx]⟩
  intro y
  by_cases hy : y ∈ tsupport f
  · obtain ⟨z,hz,rfl⟩ := he' hy
    have hz' := e.map_source (hg hz).1
    apply ((psmooth_coord.mpr hcd _).comp (e.holoAt_symm hz')).congr
    filter_upwards [e.open_target.mem_nhds hz'] with w hw using (indicator_of_mem hw _).symm
  · exact (psmooth_const 0 y).congr (notMem_tsupport_iff_eventuallyEq.mp hy).symm

lemma psmooth_positive [Nice X] (hs : IsClosed s) (hu : IsOpen u) (hsu : s ⊆ u) :
    ∃ f : X → ℝ, PSmooth f ∧ (∀ y, 0 ≤ f y) ∧ tsupport f ⊆ u ∧
      (∀ x ∈ s, 0 < f x) := by
  have basis (x : X) (hx : x ∈ s) : (𝓝 x).HasBasis
      (fun f : X → ℝ => PSmooth f ∧ (∀ y, 0 ≤ f y) ∧ tsupport f ⊆ u ∧ f x = 1)
      Function.support := by
    constructor
    intro t
    constructor
    · intro ht
      obtain ⟨f,hf,h0,h,hx⟩ := psmooth_bump (inter_mem ht (hu.mem_nhds (hsu hx)))
      exact ⟨f, ⟨hf,h0,h.trans inter_subset_right,hx⟩,
        subset_closure.trans (h.trans inter_subset_left)⟩
    · rintro ⟨f,⟨hf,_,_,hx⟩,h⟩
      exact mem_of_superset (hf.continuous.isOpen_support.mem_nhds (by simp [hx])) h
  obtain ⟨α,c,f,h,hc,hl⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set hs basis
  have h0 i := (h i).2.2.1
  refine ⟨_, PSmooth.finsum (fun i => (h i).2.1) hl,
    fun _ => finsum_nonneg (fun i => h0 i _), ?_, ?_⟩
  · have sub : Function.support (fun x => ∑ᶠ i, f i x) ⊆ ⋃ i, Function.support (f i) := by
      intro x hx
      by_contra h
      simp at h
      exact hx (by simp [h])
    refine (closure_mono sub).trans ?_
    rw [hl.closure_iUnion]
    exact iUnion_subset fun i => (h i).2.2.2.1
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
    exact finsum_pos (fun i => h0 i x) ⟨i, lt_of_le_of_ne (h0 i x) (Ne.symm hi)⟩
      (hl.point_finite x)

/-- Smooth partition of unity. -/
structure IsPartition (f : ι → X → ℝ) : Prop where
  smooth (i) : PSmooth (f i)
  nonneg (i x) : 0 ≤ f i x
  finite : LocallyFinite fun i => tsupport (f i)
  sum (x) : ∑ᶠ i, f i x = 1

lemma IsPartition.finiteSupport {f : ι → X → ℝ} (hf : IsPartition f) (x : X) :
    Function.HasFiniteSupport (fun i => f i x) :=
  (hf.finite.point_finite x).subset (fun _ h => subset_closure h)

lemma IsPartition.le_one {f : ι → X → ℝ} (hf : IsPartition f) (i x) : f i x ≤ 1 := by
  rw [← hf.sum x]
  exact single_le_finsum i (hf.finiteSupport x) (fun j => hf.nonneg j x)

lemma IsPartition.sum_eq {f : ι → X → ℝ} (hf : IsPartition f) {s : Finset ι} (x)
    (hs : ∀ i, x ∈ tsupport (f i) → i ∈ s) :
    ∑ i ∈ s, f i x = 1 := by
  rw [← hf.sum x]
  exact (finsum_eq_sum_of_support_subset _ (fun i h => hs i (subset_closure h))).symm

lemma psmooth_partition [Nice X] (u : ι → Set X) (hu : ∀ i, IsOpen (u i))
    (hc : ⋃ i, u i = univ) :
    ∃ f : ι → X → ℝ, IsPartition f ∧ ∀ i, tsupport (f i) ⊆ u i := by
  obtain ⟨v,hv,hvc,hvl,hvu⟩ := precise_refinement u hu hc
  obtain ⟨s,hsc,hs,hsv⟩ := exists_iUnion_eq_closed_subset hv hvl.point_finite hvc
  choose g hg h0 ht hp using fun i => psmooth_positive (hs i) (hv i) (hsv i)
  have hl := hvl.subset (fun i => (subset_closure (s := Function.support (g i))).trans (ht i))
  let m := fun x => ∑ᶠ i, g i x
  have hm : PSmooth m := PSmooth.finsum hg hl
  have hm0 (x) : 0 < m x := by
    obtain ⟨i,hi⟩ := iUnion_eq_univ_iff.mp hsc x
    exact finsum_pos (fun j => h0 j x) ⟨i, hp i x hi⟩ (hl.point_finite x)
  let f := fun i x => g i x * (m x)⁻¹
  have hf (i) : tsupport (f i) ⊆ v i := by
    refine (closure_mono ?_).trans (ht i)
    intro x hx
    exact left_ne_zero_of_mul hx
  refine ⟨f, ⟨fun i => (hg i).mul ?_, fun i x => mul_nonneg (h0 i x)
    (inv_nonneg.mpr (hm0 x).le), hvl.subset hf, fun x => ?_⟩, fun i => (hf i).trans (hvu i)⟩
  · rintro _ _ _ _ rfl hp
    exact (hm.plot hp).inv (hm0 _).ne'
  · dsimp only [f]
    rw [← finsum_mul]
    exact mul_inv_cancel₀ (hm0 x).ne'

/-- A smooth cutoff equal to one near a closed set. -/
lemma psmooth_cutoff [Nice X] (hs : IsClosed s) (hu : IsOpen u) (hsu : s ⊆ u) :
    ∃ f : X → ℝ, PSmooth f ∧ (∀ y, f y ∈ Icc (0:ℝ) 1) ∧ tsupport f ⊆ u ∧
      ∀ x ∈ s, f =ᶠ[𝓝 x] fun _ => 1 := by
  let v : Bool → Set X := fun b => cond b u sᶜ
  have ho : ∀ i, IsOpen (v i) := by
    rintro (_|_)
    · exact hs.isOpen_compl
    · exact hu
  have hc : ⋃ i, v i = univ := by
    rw [iUnion_eq_univ_iff]
    intro x
    by_cases hx : x ∈ s
    · exact ⟨true, hsu hx⟩
    · exact ⟨false, hx⟩
  obtain ⟨f,hf,h⟩ := psmooth_partition v ho hc
  refine ⟨f true, hf.smooth true, fun y => ⟨hf.nonneg _ _, hf.le_one _ _⟩, h true, ?_⟩
  intro x hx
  have he : x ∉ tsupport (f false) := fun h' => h false h' hx
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp he] with y (hy : f false y = 0)
  simpa [finsum_eq_sum_of_fintype, hy] using hf.sum y

end OAI.AlgebraicGeometry.Langlands.Betti
