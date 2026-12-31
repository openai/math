module

import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Whitney -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoWhitneyRound -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.Convex.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Jet extension from parametrized sets

We extend a function and its derivatives from the image of a set
with densely many segments, losing one derivative in exchange for
uniform bounds through missing parts of the closure.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology Accelerate FastAdditive
open Whitney -- internal

set_option autoImplicit false

/-- A parameter set has densely many segments if every pair of points
can be approximated by endpoints of segments contained in the set. -/
@[expose] def DenseSegs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (x, y) ∈ closure {z : E × E | segment ℝ z.1 z.2 ⊆ s}

/-- From the image of a set with densely many segments, extend the jets
through order n of a function to the whole space. We require regularity
and bounds through n+1. The extension bound is independent of the diameter
of the set, given uniform bounds on the derivative of the parametrization
and on the inverse Lipschitz constant. -/
theorem extend_punct {d : ℕ} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (n : ℕ) (L : ℝ) :
    ∃ C : ℝ, ∀ (s : Set E), DenseSegs s →
      ∀ (p : E → X d),
        (∀ x ∈ s, ∀ y ∈ s, ‖x - y‖ ≤ L * ‖p x - p y‖) →
        (∀ x ∈ s, DifferentiableAt ℝ p x ∧ ‖fderiv ℝ p x‖ ≤ L) →
        ∀ f : X d → F, COn (n+1) f (p '' s) →
        ∀ B : ℝ, 0 ≤ B →
        (∀ x ∈ s, ∀ w : List (Fin d), w.length ≤ n+1 → ‖pds w f (p x)‖ ≤ B) →
          ∃ g : X d → F, ContDiff ℝ n g ∧
            (∀ x ∈ s, ∀ w, w.length ≤ n → pds w g (p x) = pds w f (p x)) ∧
            (∀ x, ∀ w, w.length ≤ n → ‖pds w g x‖ ≤ C * B) := /-impl-/ by
  obtain ⟨C, _, hext⟩ := extension (X d) F n
  refine ⟨C * fee (X d) (n+1) (L^2), ?_⟩
  intro s hd p hl hp f hf B hB hb
  simp only [← dist_eq_norm] at hl
  have hu : Uniform (p '' s) (tape n f) (fee (X d) (n+1) (L^2) * B) := by
    apply uniform_jets (sq_nonneg _) hB hf
    · rintro _ ⟨x, hx, rfl⟩
      exact hb x hx
    -- Arcs between densely many pairs.
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    let P : E × E → X d × X d := Prod.map p p
    have hc : ContinuousAt P (x, y) :=
      ((hp x hx).1.continuousAt.comp continuousAt_fst).prodMk
        ((hp y hy).1.continuousAt.comp continuousAt_snd)
    change P (x, y) ∈ closure _
    refine closure_mono ?_ (mem_closure_image hc (hd x hx y hy))
    rintro _ ⟨z, hz, rfl⟩
    -- The segment maps to an arc with speed controlled in terms of L.
    obtain ⟨a⟩ := seg_arc hz
    have hxy := hl _ (hz (left_mem_segment ..)) _ (hz (right_mem_segment ..))
    simpa only [one_mul, sq] using! a.map zero_le_one (mapsTo_image p s) hp hxy
  -- Pass to closure and extend.
  obtain ⟨J, hJ, he⟩ := hu.extend
  obtain ⟨g, hg, hge, hgb⟩ := hext _ _ isClosed_closure hJ.nice
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx w hw
    have hm := mem_image_of_mem p hx
    exact congrFun ((hge (subset_closure hm)).trans (he hm)) ⟨w, hw⟩
  · intro x w hw
    rw [mul_assoc]
    exact (norm_le_pi_norm (tape n g x) ⟨w, hw⟩).trans (hgb _ hJ.tame x)

/-- Segments in a convex set punctured along an affine subspace of codimension
at least two. -/
theorem dense_segs {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    (hc : Convex ℝ s) (hi : (interior s).Nonempty) {d : ℕ} (hd : 2 ≤ d)
    (A : E →L[ℝ] X d) (ha : Function.Surjective A) (b : X d) :
    DenseSegs (s \ {x | A x = b}) := /-impl-/ by
  rintro x ⟨hx, hx'⟩ y ⟨hy, _⟩
  change A x ≠ b at hx'
  -- Bad directions are contained in a proper subspace.
  let W := ℝ ∙ (b - A x)
  let H := W.comap A.toLinearMap
  have dense : Dense (H : Set E)ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
    intro hn
    have e : W = ⊤ := Submodule.comap_injective_of_surjective (f := A.toLinearMap) ha
      (by rw [Submodule.comap_top]; exact H.eq_top_of_nonempty_interior' hn)
    have h : Module.finrank ℝ W = 1 := finrank_span_singleton (sub_ne_zero.mpr hx'.symm)
    rw [e, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hyd : y ∈ closure (interior s ∩ {q | q-x ∉ H}) := by
    have hm : y ∈ closure (interior s) :=
      (hc.closure_interior_eq_closure_of_nonempty_interior hi).symm ▸ subset_closure hy
    exact closure_minimal (fun p hp => isOpen_interior.inter_closure
      ⟨hp, dense.preimage (isOpenMap_sub_right x) p⟩) isClosed_closure hm
  refine closure_mono ?_ (mem_closure_image
    (show ContinuousAt (Prod.mk x) y from continuousAt_const.prodMk continuousAt_id) hyd)
  rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
  change segment ℝ x q ⊆ _
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨hc.mapsTo_lineMap hx (interior_subset hq) ht, ?_⟩
  change A _ ≠ b
  by_cases h : t = 0
  · rwa [h, AffineMap.lineMap_apply_zero]
  rw [AffineMap.lineMap_apply_module', map_add, map_smul]
  exact fun he => hq' (show A (q-x) ∈ W from (W.smul_mem_iff h).mp
    (by rw [eq_sub_iff_add_eq.mpr he]; exact Submodule.mem_span_singleton_self _))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
