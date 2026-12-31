module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Closed graph theorem for Baire to complete metrizable topological vector spaces
-/

open Set Filter Topology Metric

public section

namespace OAI.Analysis.Langlands

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [Module 𝕜 E] [ContinuousSMul 𝕜 E] [BaireSpace E]
  [AddCommGroup F] [Module 𝕜 F]

section Almost

variable [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
  (f : E →ₗ[𝕜] F)

/-- Almost continuity by Baire's theorem. -/
private lemma almost {U : Set F} (hU : U ∈ 𝓝 0) : closure (f ⁻¹' U) ∈ 𝓝 0 := by
  have ht : Tendsto (fun z : F × F => z.1 - z.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    rw [← nhds_prod_eq]
    simpa using! (continuous_fst.sub continuous_snd).tendsto ((0,0) : F × F)
  obtain ⟨W, hW, hs⟩ := mem_prod_same_iff.mp (ht hU)
  obtain ⟨c, hc, hc'⟩ := NormedField.exists_norm_lt 𝕜 zero_lt_one
  have tc : Tendsto (fun n : ℕ => c ^ n) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc')
  let V (n : ℕ) := {x : E | c ^ n • f x ∈ W}
  have cover : ⋃ n, closure (V n) = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    have : Tendsto (fun n : ℕ => c ^ n • f x) atTop (𝓝 0) := by
      simpa using tc.smul (tendsto_const_nhds (x := f x))
    obtain ⟨n, hn⟩ := (this.eventually_mem hW).exists
    exact mem_iUnion.mpr ⟨n, subset_closure hn⟩
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) cover
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff.mp (interior_subset hx₀) _ isOpen_interior hx₀
  have h : Tendsto (fun z : E => (c ^ n)⁻¹ • z + x) (𝓝 0) (𝓝 x) := by
    have t : Continuous (fun z : E => (c ^ n)⁻¹ • z + x) := by fun_prop
    simpa using t.tendsto 0
  filter_upwards [h.eventually_mem (mem_interior_iff_mem_nhds.mp hx)] with z hz
  have hn : c ^ n ≠ 0 := pow_ne_zero _ (norm_pos_iff.mp hc)
  rw [show z = c ^ n • ((c ^ n)⁻¹ • z + x - x) by simp [smul_inv_smul₀ hn]]
  refine map_mem_closure (f := fun y : E => c ^ n • (y - x))
    (by fun_prop) hz fun y hy => ?_
  change f (c ^ n • (y - x)) ∈ U
  rw [map_smul, map_sub, smul_sub]
  exact hs (a := (_, _)) ⟨hy, hx'⟩

end Almost

section Metric

variable [PseudoMetricSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  (f : E →ₗ[𝕜] F)

/-- If x is approximable by points with images near y, this can be refined
to an arbitrarily small radius about some such image. -/
private lemma refine_ball (x : E) {y : F} {r ε : ℝ} (hε : 0 < ε)
    (h : x ∈ closure (f ⁻¹' ball y r)) :
    ∃ y' ∈ ball y r, x ∈ closure (f ⁻¹' ball y' ε) := by
  have hu := Metric.dist_mem_uniformity (α := F) hε
  rw [uniformity_eq_comap_nhds_zero_swapped] at hu
  obtain ⟨U, hU, hs⟩ := mem_comap.mp hu
  have t : Tendsto (fun z => x - z) (𝓝 x) (𝓝 0) := by
    simpa using! (continuous_const (y := x) |>.sub continuous_id).tendsto x
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp h _ (t (almost f hU))
  refine ⟨f z, hz', ?_⟩
  rw [← sub_add_cancel x z]
  apply map_mem_closure (f := (· + z)) (by fun_prop) hz
  intro w hw
  apply hs (a := (f (w + z), f z))
  simpa using hw

private lemma closedGraph_metric [CompleteSpace F]
    (h : IsClosed {p : E × F | f p.1 = p.2}) : Continuous f := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let C := ε / 2
  let r (n : ℕ) := C / 2 / 2 ^ n
  have hr n : 0 < r n := by unfold r C; positivity
  filter_upwards [almost f (ball_mem_nhds _ (hr 0))] with x hx
  -- Refine approximability to arbitrarily small balls
  let P (n : ℕ) := { y : F // x ∈ closure (f ⁻¹' ball y (r n)) }
  have step n (y : P n) : ∃ y' : P (n+1), dist y.val y'.val ≤ r n := by
    obtain ⟨z, hz, hz'⟩ := refine_ball f x (hr (n+1)) y.property
    exact ⟨⟨z, hz'⟩, (mem_ball'.mp hz).le⟩
  choose next hn using step
  let a (n : ℕ) : P n := Nat.rec ⟨0, hx⟩ next n
  let u n := (a n).val
  have hu n : dist (u n) (u (n+1)) ≤ C / 2 / 2 ^ n := hn n (a n)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hu)
  -- The limit point must be on the graph
  have he : f x = y := by
    apply h.closure_subset (a := (x,y))
    apply mem_closure_iff_nhds.mpr
    intro S hS
    obtain ⟨V, hV, W, hW, hs⟩ := mem_nhds_prod_iff.mp hS
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hW
    have hr' : Tendsto r atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have ht : Tendsto (fun n => r n + dist (u n) y) atTop (𝓝 0) := by
      simpa using hr'.add (hy.dist (tendsto_const_nhds (x := y)))
    obtain ⟨n, hlt⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp (a n).property _ hV
    refine ⟨(z, f z), hs ⟨hz, hd ?_⟩, rfl⟩
    exact (dist_triangle _ (u n) _).trans_lt (lt_trans (by gcongr; exact hz') hlt)
  rw [he, dist_comm]
  exact (dist_le_of_le_geometric_two_of_tendsto₀ hu hy).trans_lt (half_lt_self hε)

end Metric

variable [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul 𝕜 F]
  [FirstCountableTopology F] [CompleteSpace F]

/-- Closed graph theorem from Baire into a complete first-countable TVS. -/
theorem closedGraph (f : E →ₗ[𝕜] F) (h : IsClosed {p : E × F | f p.1 = p.2}) :
    Continuous f := by
  have : (uniformity F).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    infer_instance
  let := UniformSpace.pseudoMetricSpace F
  exact closedGraph_metric f h

/-- Factor through a continuous linear injection if in its range pointwise. -/
theorem closedGraph_factor {Z : Type*} [AddCommGroup Z] [Module 𝕜 Z]
    [TopologicalSpace Z] [T2Space Z] (j : F →L[𝕜] Z) (hi : Function.Injective j)
    (L : E →L[𝕜] Z) (h : ∀ x, ∃ y, j y = L x) :
    ∃ T : E →L[𝕜] F, ∀ x, j (T x) = L x := by
  choose f hf using h
  let l : E →ₗ[𝕜] F :=
    { toFun := f
      map_add' := fun _ _ => hi (by rw [map_add, hf, hf, hf, map_add])
      map_smul' := fun _ _ => hi (by rw [map_smul, hf, hf, map_smul]; rfl) }
  refine ⟨⟨l, closedGraph l ?_⟩, hf⟩
  have e (p : E × F) : l p.1 = p.2 ↔ L p.1 = j p.2 := by rw [← hf]; exact hi.eq_iff.symm
  simp_rw [e]
  exact isClosed_eq (L.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)

end OAI.Analysis.Langlands
