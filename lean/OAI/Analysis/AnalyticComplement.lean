module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV

/-!
# Complements of analytic subsets

In a chart, a cutoff of the square of a defining function across its
zero set is analytic and hence satisfies the identity theorem.
-/

public noncomputable section

namespace OAI.Analysis

open Set Filter _root_.Topology

/-- Removing a closed subset, locally cut out by holomorphic equations,
preserves connectedness or leaves the empty set. Local model hypothesis:
around each point a chart where, for each point not removed,
some analytic function vanishes on the removed part and not at that point.
-/
theorem isPreconnected_compl_of_local_analytic {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (A : Set T)
    (h : ∀ x, ∃ (I : Type) (_ : Fintype I) (U : Set (I → ℂ)),
      IsOpen U ∧ IsPreconnected U ∧
      ∃ e : U → T, IsOpenEmbedding e ∧ x ∈ range e ∧
        ∀ y : U, e y ∉ A →
          ∃ f : (I → ℂ) → ℂ, AnalyticOnNhd ℂ f U ∧ f y ≠ 0 ∧
            ∀ z : U, e z ∈ A → f z = 0) :
    IsPreconnected Aᶜ := by
  classical
  intro u v hu hv s ne ne'
  by_contra dis
  let D := Aᶜ ∩ u
  suffices ho : IsOpen (closure D) by
    have he : closure D = univ :=
      IsClopen.eq_univ ⟨isClosed_closure, ho⟩ ne.closure
    obtain ⟨w, _, hw⟩ := ne'
    obtain ⟨z, hz, hz', hz''⟩ := mem_closure_iff.mp (show w ∈ closure D by rw [he]; trivial)
      v hv hw
    exact dis ⟨z, hz', hz'', hz⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨I, _, U, hU, hC, e, he, hx', hloc⟩ := h x
  obtain ⟨-, ⟨y, rfl⟩, hy⟩ := mem_closure_iff.mp hx (range e) he.isOpen_range hx'
  obtain ⟨f, hf, hn, hz⟩ := hloc y hy.1
  -- Square cut off at D. Analytic since f vanishes along any cutting boundary.
  let r : Set (I → ℂ) := {z | ∃ hzU : z ∈ U, e ⟨z, hzU⟩ ∈ D}
  let g := r.indicator (fun z => f z * f z)
  have through (w : Set T) (hw : IsOpen w) (z : U) (hzw : e z ∈ w) :
      Subtype.val '' (e ⁻¹' w) ∈ 𝓝 (z : I → ℂ) :=
    (hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hw.preimage he.continuous)).mem_nhds
      ⟨z, hzw, rfl⟩
  have hg : AnalyticOnNhd ℂ g U := by
    rw [OAI.NumberTheory.Transcendence.Analytic.analyticOnNhd_iff hU]
    intro z hzU
    have hd := (hf z hzU).differentiableAt
    apply DifferentiableAt.differentiableWithinAt
    by_cases hfz : f z = 0
    · refine ⟨0, hasFDerivWithinAt_univ.mp ?_⟩
      rw [← union_compl_self r]
      have hsq : HasFDerivAt (fun z => f z * f z) (0 : _ →L[ℂ] _) z := by
        have hh := hd.hasFDerivAt.mul hd.hasFDerivAt
        rw [hfz] at hh
        apply hh.congr_fderiv
        ext
        simp
      have h0 : g z = 0 := by simp [g, indicator, hfz]
      apply HasFDerivWithinAt.union
      · exact hsq.hasFDerivWithinAt.congr (fun _ hx => indicator_of_mem hx _)
          (by simp only [h0, hfz, mul_zero])
      · exact (hasFDerivWithinAt_const _ _ _).congr
          (fun _ hx => indicator_of_notMem hx _) h0
    · let t : U := ⟨z, hzU⟩
      rcases s (show e t ∈ Aᶜ from fun h => hfz (hz t h)) with ht|ht
      · apply (hd.mul hd).congr_of_eventuallyEq
        filter_upwards [through u hu t ht, hd.continuousAt.eventually_ne hfz]
        rintro _ ⟨w, hw, rfl⟩ hnw
        exact indicator_of_mem (show w.val ∈ r from ⟨w.2, fun h => hnw (hz w h), hw⟩) _
      · apply (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq
        filter_upwards [through v hv t ht]
        rintro _ ⟨w, hw, rfl⟩
        refine indicator_of_notMem ?_ _
        rintro ⟨_, haw, huw⟩
        exact dis ⟨e w, haw, huw, hw⟩
  apply mem_of_superset (he.isOpen_range.mem_nhds hx')
  rintro _ ⟨t, rfl⟩
  by_contra ht
  have hn' : g y ≠ 0 := by
    simpa only [g, indicator_of_mem (show y.val ∈ r from ⟨y.2, hy⟩)] using mul_ne_zero hn hn
  apply hn'
  refine hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hC t.2 ?_ y.2
  filter_upwards [through _ isClosed_closure.isOpen_compl t ht]
  rintro _ ⟨w, hw, rfl⟩
  refine indicator_of_notMem ?_ _
  rintro ⟨_, hd⟩
  exact hw (subset_closure hd)

end OAI.Analysis
