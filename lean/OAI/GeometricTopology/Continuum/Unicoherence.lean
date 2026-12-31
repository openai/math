module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import OAI.GeometricTopology.Continuum.ConnectedComponentIn
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UrysohnsLemma

/-!
# Unicoherence

When two closed connected sets cover a simply connected, locally path-connected,
normal space, their intersection is connected. One consequence is that a closed
connected set with connected complement has preconnected frontier.
-/

public section

namespace OAI.GeometricTopology.Continuum

open Set _root_.Topology

variable {X : Type*} [TopologicalSpace X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [NormalSpace X]

lemma unicoherent {s t : Set X} (hs : IsClosed s) (ht : IsClosed t) (h : s ∪ t = univ)
    (hsc : IsPreconnected s) (htc : IsPreconnected t) : IsPreconnected (s ∩ t) := by
  classical
  rw [isPreconnected_closed_iff]
  rintro A D hA hD hcov ⟨x, hx, hxA⟩ ⟨y, hy, hyD⟩
  by_contra hsep
  have hc := hs.inter ht
  obtain ⟨u, huA, huD, -⟩ := exists_continuous_zero_one_of_isClosed
    (hc.inter hA) (hc.inter hD)
    (disjoint_left.mpr fun z hz hz' => hsep ⟨z, hz.1, hz.2, hz'.2⟩)
  let p : ℝ → AddCircle (1 : ℝ) := (↑)
  have hp : IsCoveringMap p := AddCircle.isCoveringMap_coe _
  -- Glue u on s and zero on t, modulo 1.
  let f := fun z => if z ∈ s then p (u z) else p 0
  have hfs : EqOn f (p ∘ u) s := fun _ hz => ite_eq_left hz
  have hft : EqOn f (fun _ => p 0) t := by
    intro z hzt
    by_cases hzs : z ∈ s
    · rw [hfs hzs, Function.comp_apply]
      rcases hcov ⟨hzs, hzt⟩ with hz|hz
      · rw [huA ⟨⟨hzs, hzt⟩, hz⟩]; rfl
      · rw [huD ⟨⟨hzs, hzt⟩, hz⟩]
        exact (AddCircle.coe_period _).trans (AddCircle.coe_zero _).symm
    · exact ite_eq_right hzs
  have hf : Continuous f := by
    rw [← continuousOn_univ, ← h]
    exact ContinuousOn.union_of_isClosed
      ((hp.continuous.comp u.continuous).continuousOn.congr hfs)
      (continuousOn_const.congr hft) hs ht
  -- A global lift must agree with both local lifts.
  obtain ⟨g, ⟨hgx, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨f, hf⟩ x 0 (hft hx.2).symm
  have hgs : EqOn g u s := hp.eqOn_of_comp_eqOn hsc
    g.continuous.continuousOn u.continuous.continuousOn (by rw [hg]; exact hfs)
    hx.1 (hgx.trans (huA ⟨hx, hxA⟩).symm)
  have hgt : EqOn g (fun _ => 0) t := hp.eqOn_of_comp_eqOn htc
    g.continuous.continuousOn continuousOn_const (by rw [hg]; exact hft)
    hx.2 hgx
  exact zero_ne_one ((hgt hy.2).symm.trans ((hgs hy.1).trans (huD ⟨hy, hyD⟩)))

lemma full_boundary {K : Set X} (h : IsClosed K) (hc : IsPreconnected K)
    (hf : IsPreconnected Kᶜ) : IsPreconnected (frontier K) := by
  rw [frontier_eq_closure_inter_closure, h.closure_eq]
  refine unicoherent h isClosed_closure ?_ hc hf.closure
  exact eq_univ_of_forall fun x => (em (x ∈ K)).imp_right (fun hx => subset_closure hx)

lemma full_component {U : Set X} (ho : IsOpen U) (hc : IsPreconnected U) (x : X) :
    let B := connectedComponentIn Uᶜ x
    IsPreconnected Bᶜ ∧ frontier B ⊆ frontier U ∧ IsPreconnected (frontier B) := by
  intro B
  have hB : IsClosed B := component_closed ho.isClosed_compl
  have hf : frontier B ⊆ frontier U := (frontier_compl U) ▸ component_frontier
  suffices hv : IsPreconnected Bᶜ from
    ⟨hv, hf, full_boundary hB isPreconnected_connectedComponentIn hv⟩
  rcases B.eq_empty_or_nonempty with he|⟨b, hb⟩
  · rw [he, compl_empty]
    exact isPreconnected_univ
  -- Each component outside B meets U.
  let C := connectedComponentIn Bᶜ
  have meet y (hy : y ∈ Bᶜ) : (C y ∩ U).Nonempty := by
    have hy' := mem_connectedComponentIn hy
    by_contra h
    have hsub : closure (C y) ⊆ Uᶜ :=
      closure_minimal (fun z hz hzu => h ⟨z, hz, hzu⟩) ho.isClosed_compl
    have ne : C y ≠ univ := fun he =>
      connectedComponentIn_subset _ y (he.ge (mem_univ b)) hb
    obtain ⟨z, hz⟩ := nonempty_frontier_iff.mpr ⟨⟨y, hy'⟩, ne⟩
    have hzB := component_frontier hz
    rw [frontier_compl] at hzB
    apply hy
    unfold B
    rw [connectedComponentIn_eq (hB.frontier_subset hzB)]
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      hz.1 hsub (subset_closure hy')
  rcases (Bᶜ).eq_empty_or_nonempty with he|⟨y, hy⟩
  · rw [he]; exact isPreconnected_empty
  obtain ⟨w, -, hw⟩ := meet y hy
  apply isPreconnected_of_forall w
  intro z hz
  refine ⟨_, connectedComponentIn_subset Bᶜ z, ?_, mem_connectedComponentIn hz,
    isPreconnected_connectedComponentIn⟩
  obtain ⟨a, hac, ha⟩ := meet z hz
  rw [connectedComponentIn_eq hac]
  exact hc.subset_connectedComponentIn ha
    (fun _ hu hb => connectedComponentIn_subset Uᶜ x hb hu) hw

end OAI.GeometricTopology.Continuum
