module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Causal domains of dependence

To show vanishing at a point x using finite propagation in a compact region
K, it's enough to work on the intersection of K with the causal past of x
(relative to K). This corollary of the limit curve theorem is useful for
keeping fine track of wave supports.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

public section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter Topology
open scoped Matrix.Norms.Elementwise

variable {g : V 4 → Mat 4 4} {K B : Set (V 4)}

lemma PastStep.causal [Lor.PathCalc] {x : V 4} (h : PastStep g K x) (hx : x ∈ K)
    (hg : ContinuousWithinAt g K x) (hs : ∀ z ∈ K, Sliced (g z))
    {v : V 4} (hv : 0 < v 0) (hv' : bil (g x) v v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (Lor.ofSlice g).Causal K (x - t • v) x := by
  have hm := h v hv hv'
  have ht : Tendsto (fun t : ℝ => x - t • v) (𝓝[>] 0) (𝓝[K] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun t : ℝ => x - t • v) := by fun_prop
      simpa using! (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto, hm⟩
  have ht' : ∀ᶠ t in 𝓝[>] (0 : ℝ), bil (g (x - t • v)) v v < 0 :=
    (((hg.tendsto.comp ht).bil tendsto_const_nhds tendsto_const_nhds).eventually
      (gt_mem_nhds hv'))
  obtain ⟨δ, hδ, hu⟩ := (nhdsGT_basis _).eventually_iff.mp (hm.and ht')
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  let q := fun u : ℝ => x + u • v
  have hq (u) : HasDerivAt q v u :=
    HasDerivAt.const_add x (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  have hqc (u) (h : u ∈ Icc (-t) 0) : q u ∈ K ∧ bil (g (q u)) v v < 0 := by
    rcases h.2.eq_or_lt with rfl | h'
    · simpa [q] using And.intro hx hv'
    simpa [q] using hu (show -u ∈ Ioo 0 δ from
      ⟨neg_pos.mpr h', lt_of_le_of_lt (neg_le.mp h.1) ht.2⟩)
  suffices (Lor.ofSlice g).Causal K (q (-t)) (q 0) by
    simpa [q, sub_eq_add_neg]
  refine .of_deriv (neg_nonpos.mpr ht.1.le) (fun u _ => (hq u).differentiableAt)
    (fun u h => (hqc u h).1) ?_
  intro u hu
  rw [(hq u).deriv]
  exact (hs _ (hqc _ hu).1).causal_iff.mpr ⟨(hqc _ hu).2.le, hv.le⟩

lemma Depends.causal [Lor.LimitAPI] [Lor.PathCalc] (hk : IsCompact K) {x : V 4}
    (hg : ContinuousOn g K) (hs : ∀ y ∈ K, Sliced (g y))
    (h : ∀ y, (Lor.ofSlice g).Causal K y x → PastStep g K y ∨ y ∈ B) :
    Depends g {y | (Lor.ofSlice g).Causal K y x} B := by
  refine forward ?_ ?_
  · have hc := Lor.goodOn_ofSlice hs hg
    exact hk.of_isClosed_subset
      ((((Lor.temporalOn_ofSlice hs).stronglyCausal hc).isClosed_causal hc hk).preimage
        (continuous_id.prodMk continuous_const))
      (fun _ hy => Lor.Causal.left_mem hy)
  intro y (hy : (Lor.ofSlice g).Causal K y x)
  refine (h y hy).imp_left fun hy' v hv hv' => ?_
  exact (hy'.causal hy.left_mem (hg y hy.left_mem) hs hv hv').mono
    (fun _ h => h.trans hy)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE
