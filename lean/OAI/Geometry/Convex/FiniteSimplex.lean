module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Ring.Real

/-! The standard simplex as a subset of the coordinate space on a finite set. -/

@[expose] public section

namespace OAI

/-- The nonnegative real coordinates whose sum is one. -/
def finiteSimplex (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {f | (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1}

/-- The vertex whose only nonzero coordinate is at `i`. -/
def finiteSimplex.vertex {I : Type*} [Fintype I] [DecidableEq I] (i : I) : finiteSimplex I :=
  ⟨Pi.single i 1, by
    constructor
    · intro j
      by_cases h : j = i <;> simp [h]
    · simp⟩

instance {I : Type*} [Fintype I] [Nonempty I] : Nonempty (finiteSimplex I) := by
  classical
  exact ⟨finiteSimplex.vertex (Classical.arbitrary I)⟩

theorem convex_finiteSimplex (I : Type*) [Fintype I] : Convex ℝ (finiteSimplex I) := by
  intro f hf g hg a b ha hb hab
  change (∀ i, 0 ≤ a * f i + b * g i) ∧ ∑ i, (a * f i + b * g i) = 1
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hf.2, hg.2, mul_one, mul_one, hab]⟩

theorem isCompact_finiteSimplex (I : Type*) [Fintype I] : IsCompact (finiteSimplex I) := by
  have h := isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous
  rw [Convexity.StdSimplex.range_toFun_comp_weights] at h
  convert h using 1
  ext f
  simp only [finiteSimplex, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]

end OAI
