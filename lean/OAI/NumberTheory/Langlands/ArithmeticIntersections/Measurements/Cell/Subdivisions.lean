module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cells

/-! Operations on subdivisions.

The defining cover condition is volume-a.e.; equivalently, the closures cover the parent. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Cell
namespace Subdivision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {c d : Cell E} {z : E} {ι : Type*} {s : Finset ι} {f : ι → Cell E}

theorem unique (h : Subdivision s f c) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hzi : z ∈ f i) (hzj : z ∈ f j) : i = j := by
  by_contra hij
  exact disjoint_iff_notMem.mp (h.disjoint hi hj hij) hzi hzj

/-- The closures also cover the closure of the parent. -/
theorem cover_closure (h : Subdivision s f c) (hz : z ∈ closure (c : Set E)) :
    ∃ i ∈ s, z ∈ closure (f i : Set E) := by
  let U := ⋃ i ∈ s, closure (f i : Set E)
  have hu : IsClosed U := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hsub : (c : Set E) ⊆ U := by
    refine c.subset_closed hu ?_
    filter_upwards [h.cover] with x hx hxc
    obtain ⟨i, hi, hxi⟩ := hx hxc
    exact mem_iUnion₂.mpr ⟨i, hi, subset_closure hxi⟩
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (closure_minimal hsub hu hz)
  exact ⟨i, hi, hzi⟩

theorem exists_central (h : Subdivision s f c) (hc : c.IsCentral) :
    ∃ i ∈ s, (f i).IsCentral := by
  simpa only [zero_mem_closure_iff] using h.cover_closure (zero_mem_closure_iff.mpr hc)

theorem of_cover_closure (hle : ∀ i ∈ s, f i ≤ c)
    (hd : (s : Set ι).PairwiseDisjoint f)
    (hc : ∀ z ∈ c, ∃ i ∈ s, z ∈ closure (f i : Set E)) :
    Subdivision s f c := by
  refine ⟨hle, hd, ?_⟩
  have hf : ∀ᵐ z ∂volume, ∀ i ∈ s, z ∈ closure (f i : Set E) → z ∈ f i :=
    s.eventually_all.mpr (fun i _ => (f i).closure_ae_eq.le)
  filter_upwards [hf] with z hz hzc
  obtain ⟨i, hi, hzi⟩ := hc z hzc
  exact ⟨i, hi, hz i hi hzi⟩

theorem singleton (i : ι) (f : ι → Cell E) : Subdivision {i} f (f i) where
  le := by simp
  disjoint := by simp [Set.PairwiseDisjoint]
  cover := .of_forall fun _ hz => ⟨i, Finset.mem_singleton_self i, hz⟩

theorem empty (f : ι → Cell E) : Subdivision ∅ f ⊥ where
  le := by simp
  disjoint := by simp [Set.PairwiseDisjoint]
  cover := .of_forall fun z hz => (not_mem_bot z hz).elim

theorem inf (h : Subdivision s f c) (d : Cell E) :
    Subdivision s (fun i => f i ⊓ d) (c ⊓ d) where
  le i hi := inf_le_inf (h.le i hi) le_rfl
  disjoint _ hi _ hj hij := (h.disjoint hi hj hij).mono inf_le_left inf_le_left
  cover := by
    filter_upwards [h.cover] with z hz hzc
    obtain ⟨i, hi, hzi⟩ := hz hzc.1
    exact ⟨i, hi, hzi, hzc.2⟩

theorem restrict (h : Subdivision s f c) (hd : d ≤ c) :
    Subdivision s (fun i => f i ⊓ d) d := by simpa [inf_eq_right.mpr hd] using h.inf d

/-- The same holds at zero scalar with our convention, since 0 is covered exactly. -/
theorem dilate (h : Subdivision s f c) (x : ℝ) :
    Subdivision s (fun i => Cell.dilate x (f i)) (Cell.dilate x c) := by
  refine of_cover_closure (fun i hi => dilate_mono x (h.le i hi))
    (fun _ hi _ hj hij => disjoint_dilate x (h.disjoint hi hj hij)) ?_
  intro z hz
  rw [mem_dilate] at hz
  by_cases hx : x = 0
  · subst x
    rw [inv_zero, zero_smul] at hz
    obtain ⟨i, hi, hi'⟩ := h.exists_central hz
    refine ⟨i, hi, subset_closure (mem_dilate.mpr ?_)⟩
    rwa [inv_zero, zero_smul]
  · obtain ⟨i, hi, hzi⟩ := h.cover_closure (subset_closure hz)
    refine ⟨i, hi, ?_⟩
    have hm : MapsTo (fun w => x • w) (f i : Set E) (Cell.dilate x (f i)) :=
      fun _ => (smul_mem_dilate hx).mpr
    simpa only [smul_inv_smul₀ hx] using hm.closure (by fun_prop) hzi

/-- Selecting pieces lying in a subcell and discarding pieces disjoint from it. -/
theorem select (h : Subdivision s f c) (hd : d ≤ c)
    {t : Finset ι} (ht : t ⊆ s)
    (hin : ∀ i ∈ t, f i ≤ d)
    (hout : ∀ i ∈ s, i ∉ t → Disjoint (f i) d) :
    Subdivision t f d where
  le := hin
  disjoint _ hi _ hj hij := h.disjoint (ht hi) (ht hj) hij
  cover := by
    filter_upwards [h.cover] with z hz hzd
    obtain ⟨i, hi, hzi⟩ := hz (hd hzd)
    refine ⟨i, ?_, hzi⟩
    by_contra hnot
    exact disjoint_iff_notMem.mp (hout i hi hnot) hzi hzd

theorem filter (h : Subdivision s f c) (hd : d ≤ c)
    (hf : ∀ i ∈ s, f i ≤ d ∨ Disjoint (f i) d)
    [DecidablePred (fun i => f i ≤ d)] :
    Subdivision (s.filter (fun i => f i ≤ d)) f d := by
  refine h.select hd (Finset.filter_subset _ _) (fun _ hi => (Finset.mem_filter.mp hi).2)
    (fun i hi hnot => (hf i hi).resolve_left ?_)
  exact fun hle => hnot <| Finset.mem_filter.mpr ⟨hi, hle⟩

theorem filter_ne_bot (h : Subdivision s f c) [DecidablePred (fun i => f i ≠ ⊥)] :
    Subdivision (s.filter (fun i => f i ≠ ⊥)) f c := by
  refine h.select le_rfl (Finset.filter_subset _ _)
    (fun i hi => h.le i (Finset.mem_filter.mp hi).1) ?_
  intro i hi hnot
  simp [hi] at hnot
  simp [hnot]

/-- Reindexing by a surjection on the chosen finsets. -/
theorem reindex (h : Subdivision s f c)
    {κ : Type*} {t : Finset κ} {g : κ → Cell E} (r : ι → κ)
    (hr : ∀ i ∈ s, r i ∈ t)
    (hs : ∀ j ∈ t, ∃ i ∈ s, r i = j)
    (hg : ∀ i ∈ s, g (r i) = f i) :
    Subdivision t g c where
  le j hj := by
    obtain ⟨i, hi, rfl⟩ := hs j hj
    rw [hg i hi]
    exact h.le i hi
  disjoint := by
    intro a ha b hb hn
    obtain ⟨i, hi, rfl⟩ := hs a ha
    obtain ⟨j, hj, rfl⟩ := hs b hb
    change Disjoint (g (r i)) (g (r j))
    rw [hg i hi, hg j hj]
    exact h.disjoint hi hj (fun e => hn (congrArg r e))
  cover := by
    filter_upwards [h.cover] with z hz hzc
    obtain ⟨i, hi, hzi⟩ := hz hzc
    exact ⟨r i, hr i hi, by rwa [hg i hi]⟩

theorem congr (h : Subdivision s f c) {g : ι → Cell E} (hg : ∀ i ∈ s, g i = f i) :
    Subdivision s g c :=
  h.reindex id (fun _ => id) (fun j hj => ⟨j, hj, rfl⟩) hg

theorem image (h : Subdivision s f c) [DecidableEq (Cell E)] :
    IsSubdivision (s.image f) c :=
  h.reindex f (fun _ => Finset.mem_image_of_mem _)
    (fun _ => Finset.mem_image.mp) (fun _ _ => rfl)

/-- Subdividing the pieces. -/
theorem sigma (h : Subdivision s f c) {κ : ι → Type*} {t : ∀ i, Finset (κ i)}
    {g : ∀ i, κ i → Cell E} (ht : ∀ i ∈ s, Subdivision (t i) (g i) (f i)) :
    Subdivision (s.sigma t) (fun a => g a.1 a.2) c := by
  refine of_cover_closure ?_ ?_ ?_
  · rintro ⟨i, j⟩ ha
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp ha
    exact ((ht i hi).le j hj).trans (h.le i hi)
  · rintro ⟨i, j⟩ ha ⟨i', j'⟩ ha' hn
    obtain ⟨hi, hj⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hi', hj'⟩ := Finset.mem_sigma.mp ha'
    by_cases he : i = i'
    · subst i'
      exact (ht i hi).disjoint hj hj' (fun e => hn (congrArg (Sigma.mk i) e))
    · exact (h.disjoint hi hi' he).mono ((ht i hi).le j hj) ((ht i' hi').le j' hj')
  · intro z hz
    obtain ⟨i, hi, hz⟩ := h.cover_closure (subset_closure hz)
    obtain ⟨j, hj, hz⟩ := (ht i hi).cover_closure hz
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨hi, hj⟩, hz⟩

theorem biUnion (h : Subdivision s f c) [DecidableEq (Cell E)]
    {t : ι → Finset (Cell E)} (ht : ∀ i ∈ s, IsSubdivision (t i) (f i)) :
    IsSubdivision (s.biUnion t) c := by
  refine (h.sigma ht).reindex (fun a => a.2) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sigma.mp ha⟩
  · intro j hj
    obtain ⟨i, hi⟩ := Finset.mem_biUnion.mp hj
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr hi, rfl⟩

/-- Common refinement. -/
theorem product (h : Subdivision s f c)
    {κ : Type*} {t : Finset κ} {g : κ → Cell E} (hg : Subdivision t g c) :
    Subdivision (s ×ˢ t) (fun a => f a.1 ⊓ g a.2) c := by
  refine (h.sigma (fun i hi => hg.restrict (h.le i hi))).reindex
    (fun a => (a.1, a.2)) ?_ ?_ (fun _ _ => inf_comm _ _)
  · intro a ha
    exact Finset.mem_product.mpr <| Finset.mem_sigma.mp ha
  · rintro ⟨i, j⟩ ha
    exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr (Finset.mem_product.mp ha), rfl⟩

end Subdivision

namespace IsSubdivision

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {c d d' : Cell E} {s : Finset (Cell E)}

theorem le_of_mem (h : IsSubdivision s c) (hd : d ∈ s) : d ≤ c := h.le d hd

theorem disjoint_of_mem (h : IsSubdivision s c) (hd : d ∈ s) (hd' : d' ∈ s)
    (hne : d ≠ d') : Disjoint d d' :=
  h.disjoint hd hd' hne

theorem singleton (c : Cell E) : IsSubdivision {c} c := Subdivision.singleton c id

end IsSubdivision

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
