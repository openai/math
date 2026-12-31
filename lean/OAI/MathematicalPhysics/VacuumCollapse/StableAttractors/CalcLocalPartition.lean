module
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCutoff -- internal
import Mathlib.Analysis.Calculus.ContDiff.Operations -- internal
import Mathlib.Analysis.Normed.Module.FiniteDimension

-- internal

/-!
# Smooth partition on a union of opens

We need globally smooth summands, but local finiteness **only on** the union
(it cannot generally extend to boundary points). We implement the elementary
telescoping trick for producing such a decomposition; cf. Mathlib
`BumpCovering.toPartitionOfUnity` for the usual global version.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology
open scoped ContDiff

/-- Partition the constant one on the union, with summands supported in
individual covering sets. No sign information needed here. -/
public theorem loc_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {α : Type*} {U : α → Set E}
    (hU : ∀ i, IsOpen (U i)) (hne : (⋃ i, U i).Nonempty) :
    ∃ (i : ℕ → α) (p : ℕ → E → ℝ),
      (∀ n, ContDiff ℝ ∞ (p n) ∧ tsupport (p n) ⊆ U (i n)) ∧
      ∀ x ∈ ⋃ j, U j, ∃ s : Finset ℕ, ∀ᶠ y in 𝓝 x,
        ∑ n ∈ s, p n y = 1 ∧ ∀ n ∉ s, p n y = 0 := /-impl-/ by
  -- One bump per point; then a countable subcover.
  let D := ⋃ i, U i
  have (x : D) : ∃ (i : α) (b : E → ℝ), ContDiff ℝ ∞ b ∧ tsupport b ⊆ U i ∧
      (x : E) ∈ interior {y | b y = 1} := by
    obtain ⟨i, hx⟩ := mem_iUnion.mp x.property
    obtain ⟨b, c, t, one, -⟩ :=
      cutoff_closed isClosed_singleton (hU i) (singleton_subset_iff.mpr hx)
    exact ⟨i, b, c, t, mem_interior_iff_mem_nhds.mpr (one x rfl)⟩
  choose i g c t one using this
  have : Nonempty D := hne.to_subtype
  obtain ⟨f, cover⟩ := (IsLindelof.of_coe (s := D)).indexed_countable_subcover
    (fun x => interior {y | g x y = 1}) (fun _ => isOpen_interior)
    fun x hx => mem_iUnion.mpr ⟨_, one ⟨x, hx⟩⟩

  -- Each bump contributes only what remains after predecessors.
  let b n := g (f n)
  let q n y := ∏ k ∈ Finset.range n, (1 - b k y)
  have hq n : ContDiff ℝ ∞ (q n) := contDiff_prod fun _ _ => contDiff_const.sub (c _)
  refine ⟨fun n => i (f n), fun n y => q n y * b n y,
    fun n => ⟨(hq n).mul (c _), tsupport_mul_subset_right.trans (t _)⟩, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := mem_iUnion.mp (cover hx)
  have e : ∀ᶠ y in 𝓝 x, b m y = 1 := mem_interior_iff_mem_nhds.mp hm
  refine ⟨Finset.range (m + 1), e.mono fun y hy => ?_⟩
  have z n (hn : m < n) : q n y = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp [hy])
  constructor
  · have r n : q n y * b n y = q n y - q (n+1) y := by
      simp only [q, Finset.prod_range_succ, mul_sub, mul_one, sub_sub_cancel]
    simp only [r]
    rw [Finset.sum_range_sub' (fun n => q n y), z _ (Nat.lt_succ_self _)]
    simp [q]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    simp [z n hn]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
