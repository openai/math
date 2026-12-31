module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellInduction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cell.CellBasis

/-! Existence of adapted subdivisions.

* `exists_isSubdivision_mem`: can include any given subcell.
* `exists_isSubdivision_decide`: can refine finitely many tests by cells.
* `exists_isSubdivision_cover`: subordinate to an open cover on a compact subset.
* `exists_isSubdivision_small`: arbitrarily small mesh there. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Cell

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {c d : Cell E}

/-- Joining two divisions on opposite cuts. -/
theorem IsSubdivision.cut_union [DecidableEq (Cell E)] {v : E} {b : ℝ}
    (h : c.CanCut v b)
    {s t : Finset (Cell E)} (hs : IsSubdivision s (c.cut v b h))
    (ht : IsSubdivision t (c.cut (-v) (-b) h.neg)) :
    IsSubdivision (s ∪ t) c := by
  have he : s ∪ t = Finset.univ.biUnion (fun i => cond i s t) := by
    ext; simp
  rw [he]
  exact (subdivision_cut h).biUnion (by rintro (_|_) _; exact ht; exact hs)

theorem exists_isSubdivision_mem (hle : d ≤ c) :
    ∃ s, IsSubdivision s c ∧ d ∈ s := by
  classical
  refine induction_from (P := fun a => ∃ s, IsSubdivision s a ∧ d ∈ s)
    hle ⟨_, IsSubdivision.singleton d, Finset.mem_singleton_self d⟩ ?_
  rintro a _ v b h _ ⟨s, hs, hds⟩
  exact ⟨_, IsSubdivision.cut_union h hs (IsSubdivision.singleton _),
    Finset.mem_union_left _ hds⟩

theorem exists_isSubdivision_decide (c : Cell E) (t : Finset (Cell E)) :
    ∃ s, IsSubdivision s c ∧
      ∀ a ∈ s, ∀ d ∈ t, a ≤ d ∨ Disjoint a d := by
  classical
  let Q (a : Cell E) := ∀ d ∈ t, a ≤ d ∨ Disjoint a d
  refine induction_decide (P := fun x => ∃ s, IsSubdivision s x ∧ ∀ a ∈ s, Q a)
    t ?_ ?_
  · intro a _ ha
    exact ⟨_, IsSubdivision.singleton a, by simpa using (show Q a from ha)⟩
  · rintro x _ v b h ⟨s, hs, hs'⟩ ⟨u, hu, hu'⟩
    exact ⟨_, IsSubdivision.cut_union h hs hu, fun a ha =>
      (Finset.mem_union.mp ha).elim (hs' a) (hu' a)⟩

open Topology

variable {K : Set E}

theorem exists_isSubdivision_cover (c : Cell E) (hK : IsCompact K)
    {ι : Type*} (s : ι → Set E) (hs : ∀ x ∈ K, ∃ i, s i ∈ 𝓝 x) :
    ∃ t, IsSubdivision t c ∧ ∀ a ∈ t,
      Disjoint (closure (a : Set E)) K ∨ ∃ i, closure (a : Set E) ⊆ s i := by
  classical
  let P (a : Cell E) := ∃ i, closure (a : Set E) ⊆ s i
  have hcover : K ⊆ ⋃ a : Subtype P, (a.val : Set E) := by
    intro x hx
    obtain ⟨i, hi⟩ := hs x hx
    obtain ⟨d, hd, hdi⟩ := exists_mem_closure_subset hi
    exact mem_iUnion.mpr ⟨⟨d, i, hdi⟩, hd⟩
  obtain ⟨u, hu⟩ := hK.elim_finite_subcover _ (fun a => a.val.isOpen) hcover
  obtain ⟨t, ht, ht'⟩ := exists_isSubdivision_decide c (u.image Subtype.val)
  refine ⟨t, ht, fun a ha => ?_⟩
  by_cases he : Disjoint (closure (a : Set E)) K
  · exact Or.inl he
  · right
    obtain ⟨x, hxa, hx⟩ := Set.not_disjoint_iff.mp he
    obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp (hu hx)
    have hle : a ≤ d.val := (ht' a ha _ (Finset.mem_image_of_mem _ hd)).resolve_right
      (fun h => Set.disjoint_left.mp (disjoint_closure h.symm) hxd hxa)
    obtain ⟨i, hi⟩ := d.prop
    exact ⟨i, (closure_mono hle).trans hi⟩

theorem exists_isSubdivision_small (c : Cell E) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t, IsSubdivision t c ∧ ∀ a ∈ t,
      Disjoint (closure (a : Set E)) K ∨
        ∀ x ∈ closure (a : Set E), ∀ y ∈ closure (a : Set E), dist x y < ε := by
  obtain ⟨t, ht, ht'⟩ := exists_isSubdivision_cover c hK
    (fun z => Metric.ball z (ε/2)) (fun x _ => ⟨x, Metric.ball_mem_nhds x (half_pos hε)⟩)
  refine ⟨t, ht, fun a ha => (ht' a ha).imp_right ?_⟩
  rintro ⟨z, hz⟩ x hx y hy
  exact (dist_triangle_right x y z).trans_lt
    ((add_lt_add (Metric.mem_ball.mp (hz hx)) (Metric.mem_ball.mp (hz hy))).trans_eq
      (add_halves ε))

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
