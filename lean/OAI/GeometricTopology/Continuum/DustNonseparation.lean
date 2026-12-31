module

public import OAI.GeometricTopology.Continuum.BoundaryBumping
public import Mathlib.Analysis.Complex.Basic
import OAI.GeometricTopology.Continuum.Unicoherence
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Dust does not separate the plane

The complement of a closed planar set containing no nontrivial continuum is connected.
`Dust.isPreconnected_sdiff` gives a local form of this result.
-/

public section

namespace OAI.GeometricTopology.Continuum

open Set _root_.Topology

lemma dense_local_conn {X : Type*} [TopologicalSpace X] {s t : Set X}
    (ht : t ⊆ s) (hc : IsPreconnected s)
    (h : ∀ x ∈ s, ∀ U ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V ∩ t)) :
    IsPreconnected t := by
  rintro A B hA hB hcov ⟨x, hx⟩ ⟨y, hy⟩
  have hd : s ⊆ closure t := by
    intro z hz
    rw [mem_closure_iff]
    intro U hU hzU
    obtain ⟨_, -, -, hs, ⟨w, hw, hwt⟩, -⟩ := h z hz U (hU.mem_nhds hzU)
    exact ⟨w, hs hw, hwt⟩
  have hs : s ⊆ closure (t ∩ A) ∪ closure (t ∩ B) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hcov]; exact hd
  obtain ⟨z, hz, ha, hb⟩ := isPreconnected_closed_iff.mp hc _ _
    isClosed_closure isClosed_closure hs
    ⟨x, ht hx.1, subset_closure hx⟩ ⟨y, ht hy.1, subset_closure hy⟩
  obtain ⟨V, hV, hzV, -, -, hv⟩ := h z hz univ Filter.univ_mem
  have meet {S} (he : z ∈ closure (t ∩ S)) : ((V ∩ t) ∩ S).Nonempty := by
    rw [inter_assoc]; exact mem_closure_iff.mp he V hV hzV
  obtain ⟨p, hp, hp'⟩ := hv A B hA hB (inter_subset_right.trans hcov) (meet ha) (meet hb)
  exact ⟨p, hp.2, hp'⟩

lemma plane_minus_dust {t : Set ℂ} (ht : IsOpen t) (hd : Dust tᶜ) : IsConnected t := by
  have td := hd.isTotallyDisconnected_closed ht.isClosed_compl
  constructor
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [compl_empty] at td
    exact zero_ne_one (td _ subset_rfl isPreconnected_univ (mem_univ 0) (mem_univ 1))
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  refine ⟨_, connectedComponentIn_subset t x, mem_connectedComponentIn hx, ?_,
    isPreconnected_connectedComponentIn⟩
  let U := connectedComponentIn t x
  have hU : IsOpen U := ht.connectedComponentIn
  by_contra hyn
  -- A hypothetical other component lies beyond a connected frontier in the dust.
  let B := connectedComponentIn Uᶜ y
  have hyB : y ∈ B := mem_connectedComponentIn hyn
  have hxB : x ∈ Bᶜ := fun h => connectedComponentIn_subset _ y h (mem_connectedComponentIn hx)
  obtain ⟨-, hf, hc⟩ := full_component hU isPreconnected_connectedComponentIn y
  have hsub : frontier B ⊆ tᶜ := hf.trans ((component_frontier (s := t)).trans (by
    rw [ht.frontier_eq]; exact fun _ hz => hz.2))
  -- Such a frontier cannot separate.
  have rank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have conn := ((td _ hsub hc).countable.isConnected_compl_of_one_lt_rank rank).isPreconnected
  obtain ⟨z, hz, hzB⟩ := isPreconnected_closed_iff.mp conn _ _
    (isClosed_closure (s := B)) (isClosed_closure (s := Bᶜ))
    (fun w _ => (em (w ∈ B)).imp (fun h => subset_closure h) (fun h => subset_closure h))
    ⟨y, (fun h => hsub h hy), subset_closure hyB⟩
    ⟨x, (fun h => hsub h hx), subset_closure hxB⟩
  apply hz
  rw [frontier_eq_closure_inter_closure]
  exact hzB

lemma Dust.isPreconnected_sdiff {s D : Set ℂ} (hd : Dust (s ∩ D)) (hs : IsOpen (s \ D))
    (hs' : IsOpen s) (hc : IsPreconnected s) : IsPreconnected (s \ D) := by
  apply dense_local_conn sdiff_subset hc
  intro x hx U hU
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU (hs'.mem_nhds hx))
  let e : ℂ ≃ₜ Metric.ball x r := Homeomorph.unitBall.trans
    (OpenPartialHomeomorph.unitBallBall x r hr).toHomeomorphSourceTarget
  let f := Subtype.val ∘ e
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hi : Function.Injective f := Subtype.val_injective.comp e.injective
  have ran : range f = Metric.ball x r := by
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
  have hd' : Dust (f ⁻¹' (s \ D))ᶜ := by
    apply (hd.preimage hf hi).mono
    intro z hz
    have hm := (hb (e z).property).2
    exact ⟨hm, by_contra fun hn => hz ⟨hm, hn⟩⟩
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hr, hb.trans inter_subset_left, ?_⟩
  rw [← ran, inter_comm, ← image_preimage_eq_inter_range]
  exact (plane_minus_dust (hs.preimage hf) hd').image f hf.continuousOn

end OAI.GeometricTopology.Continuum
