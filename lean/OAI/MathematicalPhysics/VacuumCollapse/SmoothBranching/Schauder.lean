module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cubical

/-!
# Schauder fixed point

A consequence of cube crossing. To get an approximate fixed point of f,
take finitely many points zᵢ in the convex domain such that for each x
there is i with zᵢ close to f(x). Make a map p from a cube into that domain,
using coordinates as successive blending weights for the zᵢ.

Seek a point of the cube where each weight is zero unless zᵢ is close
to f(p), one if zᵢ is very close to f(p). Cube crossing gives such a point;
there p will be close to f(p) by convexity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Set Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem blend {ι : Type*} [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (z : ι → E) (x : E) (l : List ι) :
    ∃ p : (ι → ℝ) → E, Continuous p ∧
      ∀ w ∈ Icc (0 : ι → ℝ) 1, ∀ s : Set E, Convex ℝ s →
        (∀ i, w i = 0 ∨ z i ∈ s) → (x ∈ s ∨ ∃ i ∈ l, w i = 1) → p w ∈ s := by
  induction l with
  | nil =>
    refine ⟨fun _ => x, continuous_const, fun _ _ _ _ _ h => h.resolve_right ?_⟩
    rintro ⟨_, hi, _⟩
    cases hi
  | cons i l ih =>
    obtain ⟨p, hc, hp⟩ := ih
    refine ⟨fun w => (1 - w i) • p w + w i • z i,
      ((continuous_const.sub (continuous_apply i)).smul hc).add
        ((continuous_apply i).smul continuous_const), ?_⟩
    intro w hw s hs hz h
    dsimp only
    rcases eq_or_ne (w i) 1 with he | he
    · rw [he, sub_self, zero_smul, one_smul, zero_add]
      exact (hz i).resolve_left (he.symm ▸ one_ne_zero)
    have hps : p w ∈ s := by
      refine hp w hw s hs hz (h.imp_right ?_)
      rintro ⟨j, hj, hj'⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact (he hj').elim
      exact ⟨j, hj, hj'⟩
    rcases hz i with h0 | hi
    · rwa [h0, sub_zero, one_smul, zero_smul, add_zero]
    exact hs hps hi (sub_nonneg.mpr (hw.2 i)) (hw.1 i) (sub_add_cancel _ _)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
  {s : Set E}

private theorem schauder_aux
    (hs : s.Nonempty) (hc : Convex ℝ s) {f : E → E} (hf : ContinuousOn f s)
    {V W : Set E} (hv : Convex ℝ V) (hw : IsClosed W) (hsub : W ⊆ V)
    {ι : Type*} [Fintype ι] (z : ι → E) (hz : ∀ i, z i ∈ s)
    (h : ∀ x ∈ s, ∃ i, z i - f x ∈ interior W) :
    ∃ x ∈ s, x - f x ∈ V := by
  obtain ⟨y, hy⟩ := hs
  let K := Icc (0 : ι → ℝ) 1
  obtain ⟨p, hpc, hp⟩ := blend z y Finset.univ.toList
  have hm : MapsTo p K s :=
    fun w hK => hp w hK s hc (fun i => .inr (hz i)) (.inl hy)
  let g (i) (w) := z i - f (p w)
  have hg i : ContinuousOn (g i) K :=
    continuousOn_const.sub (hf.comp hpc.continuousOn hm)
  let L i := {w : ι → ℝ | w i = 0} ∪ (K ∩ g i ⁻¹' W)
  let R i := {w : ι → ℝ | w i = 1} ∪ (K ∩ g i ⁻¹' (interior W)ᶜ)
  have hL i : IsClosed (L i) :=
    (isClosed_eq (continuous_apply i) continuous_const).union
      ((hg i).preimage_isClosed_of_isClosed isClosed_Icc hw)
  have hR i : IsClosed (R i) :=
    (isClosed_eq (continuous_apply i) continuous_const).union
      ((hg i).preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
  have hor i : ∀ w ∈ K, w ∈ L i ∨ w ∈ R i := by
    intro w hw
    by_cases hi : g i w ∈ interior W
    · exact .inl (.inr ⟨hw, show g i w ∈ W from interior_subset hi⟩)
    · exact .inr (.inr ⟨hw, hi⟩)
  obtain ⟨w, hK, ha⟩ :=
    Cubical.crossing L R (fun _ _ _ => Or.inl) (fun _ _ _ => Or.inl) hor
  refine ⟨p w, hm hK, ?_⟩
  have hc' : Convex ℝ {x | x - f (p w) ∈ V} := by
    simp only [sub_eq_add_neg]
    exact hv.translate_preimage_left _
  refine hp w hK _ hc' (fun i => ?_) (.inr ?_)
  · have hw : w ∈ L i := (hL i).closure_subset (ha i).1
    exact hw.imp_right (fun ht => hsub ht.2)
  · obtain ⟨i, hi⟩ := h _ (hm hK)
    have hw : w ∈ R i := (hR i).closure_subset (ha i).2
    exact ⟨i, by simp, hw.resolve_right fun ht => ht.2 hi⟩

/-- Schauder fixed point theorem on a compact convex set. -/
public theorem schauder [LocallyConvexSpace ℝ E] [T2Space E]
    (hs : s.Nonempty) (hc : Convex ℝ s) (hk : IsCompact s)
    {f : E → E} (hf : ContinuousOn f s) (hm : MapsTo f s s) :
    ∃ x ∈ s, f x = x := by
  let D := (fun x => x - f x) '' s
  have hd : IsClosed D := (hk.image_of_continuousOn (continuousOn_id.sub hf)).isClosed
  suffices 0 ∈ D by
    obtain ⟨x, hx, he⟩ := this
    exact ⟨x, hx, (sub_eq_zero.mp he).symm⟩
  by_contra hn
  obtain ⟨V, ⟨hV, hv⟩, hd'⟩ :=
    (LocallyConvexSpace.convex_basis (𝕜 := ℝ) 0).mem_iff.mp
      (hd.isOpen_compl.mem_nhds hn)
  obtain ⟨W, hW, hw, hsub⟩ := exists_mem_nhds_isClosed_subset hV
  let U (z : s) := {y | z.val - y ∈ interior W}
  have hu z : IsOpen (U z) := isOpen_interior.preimage (continuous_const.sub continuous_id)
  have h : s ⊆ ⋃ z, U z := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change x - x ∈ interior W
    rw [sub_self]
    exact mem_interior_iff_mem_nhds.mpr hW
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover U hu h
  have ha : ∀ x ∈ s, ∃ z : t, z.val.val - f x ∈ interior W := by
    intro x hx
    obtain ⟨z, hz, hu'⟩ := mem_iUnion₂.mp (ht (hm hx))
    exact ⟨⟨z, hz⟩, hu'⟩
  obtain ⟨x, hx, hx'⟩ := schauder_aux hs hc hf hv hw hsub
    (fun z : t => z.val.val) (fun z => z.val.property) ha
  exact hd' hx' ⟨x, hx, rfl⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
