module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Algebra.Order.Module.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild

/-- Banach lattice for scalar depth arithmetic. The positive continuous linear functional
`cost` measures mean depth, and norms are the cost of absolute values. -/
class CostSpace (E : Type*) extends NormedAddCommGroup E, NormedSpace ℝ E, CompleteSpace E,
    DistribLattice E, IsOrderedAddMonoid E, HasSolidNorm E, PosSMulMono ℝ E where
  total : E →L[ℝ] ℝ
  norm_eq {x : E} : 0 ≤ x → ‖x‖ = total x

variable {E : Type*} [CostSpace E] {x y : E}

def cost : E →L[ℝ] ℝ := CostSpace.total

theorem norm_eq_cost (h : 0 ≤ x) : ‖x‖ = cost x := CostSpace.norm_eq h

theorem dist_eq_cost_sub (h : x ≤ y) : dist x y = cost y - cost x := by
  rw [dist_comm, dist_eq_norm, norm_eq_cost (sub_nonneg.mpr h), map_sub]

theorem cost_strictMono : StrictMono (cost (E := E)) := by
  intro x y h
  rw [← sub_pos, ← dist_eq_cost_sub h.le, dist_pos]
  exact ne_of_lt h

theorem cost_mono (h : x ≤ y) : cost x ≤ cost y := cost_strictMono.monotone h

theorem cost_nonneg (h : 0 ≤ x) : 0 ≤ cost x := by simpa using cost_mono h

theorem eq_of_cost (h : x ≤ y) (c : cost x = cost y) : x = y :=
  dist_eq_zero.mp (by rw [dist_eq_cost_sub h, c, sub_self])

open Filter Topology

theorem dist_eq_cost_dist (h : x ≤ y ∨ y ≤ x) : dist x y = dist (cost x) (cost y) := by
  have h' {x y : E} (h' : x ≤ y) : dist x y = dist (cost x) (cost y) := by
    rw [dist_eq_cost_sub h', dist_comm, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (cost_mono h'))]
  rcases h with h|h
  · exact h' h
  · rw [dist_comm, h' h, dist_comm]

theorem tendsto_of_cost {ι : Type*} {l : Filter ι} {f : ι → E}
    (h : ∀ᶠ i in l, f i ≤ x ∨ x ≤ f i)
    (c : Tendsto (fun i => cost (f i)) l (𝓝 (cost x))) :
    Tendsto f l (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero] at c ⊢
  apply c.congr'
  exact h.mono fun i hi => (dist_eq_cost_dist hi).symm

theorem cauchySeq_of_cost {ι : Type*} [Nonempty ι] [SemilatticeSup ι] {f : ι → E}
    (h : ∀ ⦃i j⦄, i ≤ j → f i ≤ f j ∨ f j ≤ f i)
    (c : CauchySeq fun i => cost (f i)) : CauchySeq f := by
  rw [Metric.cauchySeq_iff'] at c ⊢
  intro ε hε
  obtain ⟨i, hi⟩ := c ε hε
  exact ⟨i, fun j hj => by rw [dist_eq_cost_dist ((h hj).symm)]; exact hi j hj⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild
