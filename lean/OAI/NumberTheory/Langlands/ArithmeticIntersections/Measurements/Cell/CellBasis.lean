module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Cells

/-! Cells form a basis of neighborhoods. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

namespace Cell
open Metric Topology TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}

/-- Distinct points are separated by a cell (even by a half-space whose threshold
does not go through zero). -/
theorem separates_points (h : x ≠ y) :
    ∃ c : Cell E, x ∈ c ∧ y ∉ closure (c : Set E) := by
  let v := y - x
  have hv : ⟪v, x⟫ < ⟪v, y⟫ := by
    rw [← sub_pos, ← inner_sub_right]
    exact real_inner_self_pos.mpr (sub_ne_zero.mpr h.symm)
  obtain ⟨b, h₀, h₁, h₂⟩ : ∃ b ≠ 0, ⟪v, x⟫ < b ∧ b < ⟪v, y⟫ := by
    obtain ⟨a, ha, ha'⟩ := exists_between hv
    by_cases h : a = 0
    · subst a
      obtain ⟨b, hb, hb'⟩ := exists_between ha'
      exact ⟨b, hb.ne', ha.trans hb, hb'⟩
    · exact ⟨a, h, ha, ha'⟩
  refine ⟨halfCell v b h₀, h₁, fun hy => h₂.not_ge ?_⟩
  have hsub : (halfCell v b h₀ : Set E) ⊆ {z | ⟪v, z⟫ ≤ b} :=
    fun _ hz => (mem_halfCell.mp hz).le
  exact closure_minimal hsub
    (isClosed_le (continuous_const.inner continuous_id) continuous_const) hy

variable [FiniteDimensional ℝ E] {s : Set E}

/-- Cells can be chosen inside any neighborhood, even with closure inside. -/
theorem exists_mem_closure_subset (hs : s ∈ 𝓝 x) :
    ∃ c : Cell E, x ∈ c ∧ closure (c : Set E) ⊆ s := by
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hs
  let U (c : {c : Cell E // x ∈ c}) := (closure (c.val : Set E))ᶜ
  have hU : sphere x r ⊆ ⋃ c, U c := by
    intro y hy
    have hne : x ≠ y := by
      rintro rfl
      rw [mem_sphere, dist_self] at hy
      exact hr.ne hy
    obtain ⟨c, hx, hy⟩ := separates_points hne
    exact mem_iUnion.mpr ⟨⟨c, hx⟩, hy⟩
  obtain ⟨t, ht⟩ := (isCompact_sphere x r).elim_finite_subcover U
    (fun _ => isClosed_closure.isOpen_compl) hU
  let c := t.inf Subtype.val
  have hx : x ∈ c := mem_Finset_inf.mpr (fun d _ => d.prop)
  refine ⟨c, hx, subset_trans (fun y hy => ?_) hr'⟩
  by_contra! h
  rw [mem_ball, not_lt] at h
  obtain ⟨z, hz, hz'⟩ := c.convex.closure.isPreconnected.intermediate_value
    (subset_closure hx) hy (f := fun w => dist w x)
    (continuous_id.dist continuous_const).continuousOn
    ⟨by simpa using hr.le, h⟩
  obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.mp (ht (mem_sphere.mpr hz'))
  have hle : c ≤ d.val := Finset.inf_le hd
  exact hzd (closure_mono hle hz)

theorem exists_mem_subset (hs : s ∈ 𝓝 x) :
    ∃ c : Cell E, x ∈ c ∧ (c : Set E) ⊆ s := by
  obtain ⟨c, hx, hc⟩ := exists_mem_closure_subset hs
  exact ⟨c, hx, subset_closure.trans hc⟩

theorem exists_mem_subset_noncentral (hx : x ≠ 0) (hs : s ∈ 𝓝 x) :
    ∃ c : Cell E, x ∈ c ∧ (c : Set E) ⊆ s ∧ ¬c.IsCentral := by
  obtain ⟨c, hx, hc⟩ := exists_mem_subset
    (inter_mem hs (isOpen_compl_singleton.mem_nhds hx))
  exact ⟨c, hx, hc.trans inter_subset_left, fun h => (hc h).2 rfl⟩

theorem isTopologicalBasis :
    IsTopologicalBasis (range fun c : Cell E => (c : Set E)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact c.isOpen
  · intro x u hx hu
    obtain ⟨c, hx, hc⟩ := exists_mem_subset (hu.mem_nhds hx)
    exact ⟨_, ⟨c, rfl⟩, hx, hc⟩

theorem nhds_basis (x : E) :
    (𝓝 x).HasBasis (fun c : Cell E => x ∈ c) (fun c => (c : Set E)) :=
  ⟨fun _ => ⟨exists_mem_subset, by
    rintro ⟨c, hx, hc⟩; exact mem_of_superset (c.isOpen.mem_nhds hx) hc⟩⟩

theorem exists_countable_basis :
    ∃ b : Set (Cell E), b.Countable ∧
      ∀ (x : E), ∀ s ∈ 𝓝 x, ∃ c ∈ b, x ∈ c ∧ (c : Set E) ⊆ s := by
  obtain ⟨t, ht, hc, h⟩ := (isTopologicalBasis (E := E)).exists_countable
  refine ⟨_, hc.preimage SetLike.coe_injective, fun x s hs => ?_⟩
  obtain ⟨u, hu, hx, hus⟩ := h.mem_nhds_iff.mp hs
  obtain ⟨c, rfl⟩ := ht hu
  exact ⟨c, hu, hx, hus⟩

end Cell
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
