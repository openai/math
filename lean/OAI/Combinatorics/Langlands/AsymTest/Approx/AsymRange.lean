module

public import OAI.Combinatorics.Langlands.AsymTest
public import OAI.NumberTheory.Langlands.RankHomLimit
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Test approximation in complete sublattice
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands


namespace AsymTest

open NumberTheory.Langlands

open Filter

variable {P Z L M : Type*}
  [Lattice L] [BoundedOrder L] [Ranked L] [MetricSpace L] [RankMetric L] [CompleteSpace L]
  [CompleteLattice M] [Ranked M] [MetricSpace M] [RankMetric M]
  {T : AsymTest P Z M} {x : M}

theorem Approx.mem_range (hx : T.Approx x) (F : RankHom L M) (h : F.scale = 1)
    (ht : ∀ p z, T.test p z ∈ Set.range F) : x ∈ Set.range F := by
  have hi : Isometry F := Isometry.of_dist_eq fun _ _ => by rw [F.dist_apply,h,one_mul]
  rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨_,_,hb⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨a,_,_,d⟩ := hb _ univ_mem
  have hm : T.meet a ∈ Set.range F := by
    choose q hq using fun i => ht (a.p i) (a.z i)
    refine ⟨Finset.univ.inf q, ?_⟩
    rw [map_finset_inf]
    simp only [Function.comp_apply,hq, Finset.inf_eq_iInf, Finset.mem_univ, iInf_true, meet]
  exact ⟨_,hm,by rw [dist_eq_rdist]; exact d.trans_lt (half_lt_self hε)⟩

end AsymTest
end OAI.Combinatorics.Langlands
