module

public import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Topology.Sequences

/-!
# Relative, partial-domain similarities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Topology _root_.Filter

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

def relDom (R : X → Y → Prop) : Set X := {x | ∃ y, R x y}

def relImage (R : X → Y → Prop) (s : Set X) : Set Y := {y | ∃ x ∈ s, R x y}

structure SimGraph (c : ℝ) (R : X → Y → Prop) : Prop where
  pos : 0 < c
  dist_scale {x x' y y'} : R x y → R x' y' → dist y y' = c * dist x x'
  closed : IsClosed {p : X × Y | R p.1 p.2}

namespace SimGraph

variable {c : ℝ} {R : X → Y → Prop} (h : SimGraph c R)
include h

theorem eq_iff {x x' y y'} (p : R x y) (q : R x' y') : y = y' ↔ x = x' := by
  rw [← dist_eq_zero, h.dist_scale p q, mul_eq_zero, or_iff_right h.pos.ne', dist_eq_zero]

theorem flip : SimGraph c⁻¹ (fun y x => R x y) where
  pos := inv_pos.mpr h.pos
  dist_scale p q := by rw [h.dist_scale p q, inv_mul_cancel_left₀ h.pos.ne']
  closed := h.closed.preimage continuous_swap


theorem image_closed [CompleteSpace X] {s} (hs : IsClosed s) :
    IsClosed (relImage R s) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨y,mem,lim⟩ := mem_closure_iff_seq_limit.mp hz
  change ∀ n, ∃ x ∈ s, R x (y n) at mem
  choose x hx r using mem
  have cx : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq _ (mul_pos h.pos he)
    exact ⟨n,fun i hi j hj => (mul_lt_mul_iff_right₀ h.pos).mp
      (by rw [← h.dist_scale (r i) (r j)]; exact hn i hi j hj)⟩
  obtain ⟨a,t⟩ := cauchySeq_tendsto_of_complete cx
  exact ⟨a, hs.mem_of_tendsto t (Eventually.of_forall hx),
    h.closed.mem_of_tendsto (t.prodMk_nhds lim) (Eventually.of_forall r)⟩

theorem dom_closed [CompleteSpace Y] : IsClosed (relDom R) := by
  simpa [relImage, relDom] using h.flip.image_closed isClosed_univ

variable [CAT0 X] [CAT0 Y]

theorem interp_mem (dom : GeoConvex (relDom R))
    {x x' y y'} (p : R x y) (q : R x' y') {t} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R (interp x x' t) (interp y y' t) := by
  obtain ⟨z,r⟩ := dom (x := x) ⟨y,p⟩ (y := x') ⟨y',q⟩ ht ht'
  have : z = interp y y' t := by
    apply eq_interp ht ht'
    · rw [h.dist_scale r p, h.dist_scale p q, dist_interp_left _ _ ht ht', mul_left_comm]
    · rw [h.dist_scale r q, h.dist_scale p q, dist_interp_right _ _ ht ht', mul_left_comm]
  rwa [← this]

theorem image_convex (dom : GeoConvex (relDom R)) {s} (hs : GeoConvex s) :
    GeoConvex (relImage R s) := by
  rintro _ ⟨_,h1,p⟩ _ ⟨_,h2,q⟩ _ ht ht'
  exact ⟨_,hs h1 h2 ht ht',h.interp_mem dom p q ht ht'⟩

theorem ran_convex (dom : GeoConvex (relDom R)) :
    GeoConvex (relDom (fun y x => R x y)) := by
  rintro _ ⟨_,p⟩ _ ⟨_,q⟩ _ ht ht'
  exact ⟨_,h.interp_mem dom p q ht ht'⟩

end SimGraph
end OAI.NumberTheory.Langlands.BlochKato
