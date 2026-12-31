module

public import OAI.NumberTheory.Langlands.Jensen.Relay
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.BLine.Limits

/-! # Retaining a single joint Jensen test

Supplement to realization:persistence (last line of proof),
supplementing `Jensen.FlueTransfer`.
We isolate the analytic argument passing a single test from
common bounds, common disks of constancy, and pointwise convergence
of those test values. No other hypotheses (such as tameness) on
the families. E.g. both orientations of the gap. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open BLine Filter Jensen
open scoped Topology

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] [CompleteSpace K]
    {U : Set (BLine K)} {p : BLine K}

/-- The families can include a harmonic shift (after tensoring a list
of families): just verify `StableAlong`, as in `FlueTransfer.stable_shift`
and `FlueTransfer.stable_mul`. -/
theorem limit_test {J : Type*} {F : Filter J} [NeBot F]
    {X : J → Type*} [∀ j, Lattice (X j)] [∀ j, Ranked (X j)] [∀ j, Zero (X j)]
    {x : ∀ j, K → X j} {probe : ∀ j, X j → ℝ} {f : K → ℝ}
    (hU : U ∈ 𝓝 p)
    (hx : StableAlong F U x)
    (hp : ∀ j u v, dist (probe j u) (probe j v) ≤ rdist u v)
    (hw : ∀ᶠ j in F, WPSHOn U (fun z => probe j (x j z)))
    (hf : ∀ z, pt z ∈ U → Tendsto (fun j => probe j (x j z)) F (𝓝 (f z))) :
    WPSHAt p f := by
  refine wpshAt_of_tendsto hU hw ?_ ?_
  · obtain ⟨M, hM⟩ := hx.bound p (mem_of_mem_nhds hU)
    obtain ⟨S, hS, D, hD, h⟩ := mem_prod_iff.mp hM
    obtain ⟨z, hzD, hz⟩ := nonempty_of_mem (inter_mem hD ((tendsto_pt_cn p) hU))
    obtain ⟨N, hN⟩ := exists_gt |f z|
    refine ⟨M + M + N, ?_⟩
    filter_upwards [prod_mem_prod hS hD,
      tendsto_fst.eventually ((hf z hz).abs.eventually (ge_mem_nhds hN))]
        with a ha ha'
    rcases a with ⟨j,b⟩
    calc
      |probe j (x j b)| ≤ dist (probe j (x j b)) (probe j (x j z)) + |probe j (x j z)| := by
        simpa only [Real.dist_eq, sub_zero] using dist_triangle _ _ (0 : ℝ)
      _ ≤ M + M + N := by
        refine add_le_add ((hp ..).trans ?_) ha'
        exact (rdist_triangle _ 0 _).trans (add_le_add (h ha)
          ((rdist_comm ..).trans_le (h (a := (j,z)) ⟨ha.1, hzD⟩)))
  · intro z hz
    refine (tendsto_iff_of_dist ?_).mp ((hf z hz).comp tendsto_fst)
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => hp _ _ _) (hx.equi z hz)

variable {X : Type*} [Lattice X] [Ranked X]

theorem probe_pos (a u v : X) : dist (gap u a) (gap v a) ≤ rdist u v := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mpr (gap_triangle ..)).trans (gap_le_rdist ..)
  · rw [rdist_comm]
    exact (sub_le_iff_le_add.mpr (gap_triangle ..)).trans (gap_le_rdist ..)

theorem probe_neg (a u v : X) : dist (gap a u) (gap a v) ≤ rdist u v := by
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · rw [rdist_comm]
    exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_rdist ..)
  · exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_rdist ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
