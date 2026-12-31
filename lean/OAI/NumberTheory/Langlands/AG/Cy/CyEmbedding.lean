module

public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.ChowSquare

/-!
# Cycles on embeddings
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space CycleAPI

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]
variable {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y} {i : ℤ}

namespace Cy

section

variable [CycleAPI k]

omit [Biv (Space k)] [Good X] [Good Y] [CycleAPI k] in
lemma push_apply (hi : Function.Injective (ptMap f)) (z : Cy X) (x : X.Pt) :
    push f z (ptMap f x) = pushWeight f x * z x := by
  induction z using Cy.inductionOn with
  | zero => simp
  | add a b ha hb => simp [ha, hb, mul_add]
  | smul r a ha => simp [ha, mul_left_comm]
  | gen y =>
    rw [push_gen]
    by_cases h : x = y
    · subst y; simp
    · simp [h, hi.ne h]

lemma push_injective (hf : BProper f) (hi : Function.Injective (ptMap f)) :
    Function.Injective (push f) := by
  intro z w e
  ext x
  have hd := iDim_eq_of_dimCl (dimCl_of_closedEmbedding (hf.embedding_of_injective hi) x)
  apply mul_left_cancel₀ (pushWeight_pos hf hd).ne'
  rw [← push_apply hi, ← push_apply hi, e]

lemma push_supported_eq (hf : BProper f) (hi : Function.Injective (ptMap f))
    (s : Set X.Pt) :
    (supported s).map (push f) = supported (ptMap f '' s) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,hz,rfl⟩
    exact push_supported (Set.mapsTo_image _ _) hz
  · rw [supported_span (ptMap f '' s), Submodule.span_le]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hd := iDim_eq_of_dimCl (dimCl_of_closedEmbedding (hf.embedding_of_injective hi) x)
    refine ⟨_,(supported s).smul_mem (pushWeight f x)⁻¹ (gen_supported.mpr hx),?_⟩
    rw [map_smul, push_gen, ← mul_smul, inv_mul_cancel₀ (pushWeight_pos hf hd).ne', one_smul]

lemma exists_push (hf : BProper f) (hi : Function.Injective (ptMap f))
    {t : Set Y.Pt} (ht : t ⊆ Set.range (ptMap f)) {z : Cy Y}
    (hz : z ∈ supported t) (hd : z ∈ graded Y i) :
    ∃ w ∈ supported (ptMap f ⁻¹' t), w ∈ graded X i ∧ push f w = z := by
  let s := {x ∈ ptMap f ⁻¹' t | iDim x = i}
  have h : z ∈ (supported s).map (push f) := by
    rw [push_supported_eq hf hi]
    intro y hy
    obtain ⟨x,rfl⟩ := ht (hz hy)
    exact ⟨x,⟨hz hy, (iDim_eq_of_dimCl (dimCl_of_closedEmbedding
      (hf.embedding_of_injective hi) x)).symm.trans (mem_graded.mp hd _ hy)⟩,rfl⟩
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨a,b⟩ := supported_graded.mp hw
  exact ⟨w,a,b,h⟩

end

variable [Orientation k] [FlatCyclesAPI k]

lemma iDim_flat (hf : BFlat f 0) (x : X.Pt) :
    iDim (ptMap f x) = iDim x :=
  le_antisymm (ptMap_le _ _) (by simpa using hf.dim_le x)

lemma ker_pull (hf : BFlat f 0) {z : Cy Y} :
    pull f z = 0 ↔ z ∈ supported (Set.range (ptMap f))ᶜ := by
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro h _ hy ⟨x,rfl⟩
    exact h x ((mem_support_pull hf z x).mpr ⟨hy, by simp [iDim_flat hf]⟩)
  · intro hz x hx
    exact hz ((mem_support_pull hf z x).mp hx).1 ⟨x,rfl⟩

lemma pull_supported_eq (hf : BFlat f 0) (hi : Function.Injective (ptMap f))
    (t : Set Y.Pt) :
    (supported t).map (pull f) = supported (ptMap f ⁻¹' t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,hz,rfl⟩
    exact pull_supported hf hz
  · rw [supported_span (ptMap f ⁻¹' t), Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    let c := (pull f (gen (ptMap f x)) x)
    have hc : c ≠ 0 :=
      (FlatCyclesAPI.pull_pos hf rfl (by simp [iDim_flat hf])).ne'
    refine ⟨_,(supported t).smul_mem c⁻¹ (gen_supported.mpr hx),?_⟩
    rw [map_smul]
    ext x'
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases e : x' = x
    · subst x'
      rw [gen_self]
      exact inv_mul_cancel₀ hc
    · rw [gen_of_ne e, pull_apply hf, gen_of_ne (hi.ne e), zero_mul, mul_zero]

lemma exists_pull (hf : BFlat f 0) (hi : Function.Injective (ptMap f))
    {t : Set Y.Pt} {z : Cy X} (hz : z ∈ supported (ptMap f ⁻¹' t)) (hd : z ∈ graded X i) :
    ∃ w ∈ supported t, w ∈ graded Y i ∧ pull f w = z := by
  have h : z ∈ (supported {y ∈ t | iDim y = i}).map (pull f) := by
    rw [pull_supported_eq hf hi]
    exact fun x hx => ⟨hz hx, (iDim_flat hf x).trans (mem_graded.mp hd x hx)⟩
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨a,b⟩ := supported_graded.mp hw
  exact ⟨w,a,b,h⟩

lemma pull_surjective (hf : BFlat f 0) (hi : Function.Injective (ptMap f)) :
    Function.Surjective (pull f) := by
  intro z
  have h : z ∈ (supported Set.univ).map (pull f) := by
    rw [pull_supported_eq hf hi]
    exact supported_univ
  obtain ⟨w,_,h⟩ := h
  exact ⟨w,h⟩

end Cy
end OAI.NumberTheory.Langlands.AG
