module

public import OAI.NumberTheory.BSD.AG.Marks.API
public import OAI.NumberTheory.BSD.FParts
import OAI.NumberTheory.BSD.AG.Widths.Add

/-!
# Pure sections span on split widths

Induction principles, especially useful for external product
constructions: reduce to the case of pure sections (products of
sections on factors), using only an addition rule, as long as
the arity is nonzero.

Applications of Künneth (`MarkAPI`).
-/

-- See BSD.AG.Marks.Hom: for performance when synthesizing `Module Kalg`.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

public section

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo)
open scoped PiTensorProduct

variable [MarkAPI] {E : Geo}

section Nary

variable {ι : Type} [Fintype ι] {J : ι → Scope} {t : Bool}
variable {W : ι → Width} {s : MarkVal}

theorem sections_sum_induction_smul
    (hw : ∀ i, RawWidth t (W i)) (hj : ∀ i, (W i).In (J i))
    (hd : Pairwise (Function.onFun Disjoint J))
    (hs : s ∈ sections E t (∑ i, W i))
    {P : MarkVal → Prop}
    (prod : ∀ (c : Kalg) (f : ι → MarkVal), (∀ i, f i ∈ sections E t (W i)) →
      P (c • ∏ i, f i))
    (add : ∀ a b, a ∈ sections E t (∑ i, W i) → b ∈ sections E t (∑ i, W i) →
      P a → P b → P (a + b)) :
    P s := by
  obtain ⟨e, he⟩ := sections_kunneth E hw hj hd
  obtain ⟨x, hx⟩ := e.surjective ⟨s, hs⟩
  have h : (e x).val = s := congrArg Subtype.val hx
  rw [← h]
  clear h hx
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, Submodule.coe_smul_of_tower, he]
    exact prod r _ (fun i => (f i).property)
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ (e a).property (e b).property ha hb

variable [Nonempty ι]

@[elab_as_elim] theorem sections_sum_induction
    (hw : ∀ i, RawWidth t (W i)) (hj : ∀ i, (W i).In (J i))
    (hd : Pairwise (Function.onFun Disjoint J))
    (s : MarkVal) (hs : s ∈ sections E t (∑ i, W i))
    {P : MarkVal → Prop}
    (prod : ∀ f : ι → MarkVal, (∀ i, f i ∈ sections E t (W i)) → P (∏ i, f i))
    (add : ∀ a b, a ∈ sections E t (∑ i, W i) → b ∈ sections E t (∑ i, W i) →
      P a → P b → P (a + b)) :
    P s := by
  refine sections_sum_induction_smul hw hj hd hs ?_ add
  intro c f hf
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let g := Function.update f i (c • f i)
  have hg : ∀ j, g j ∈ sections E t (W j) := by
    intro j
    unfold g
    by_cases h : j = i
    · rw [h, Function.update_self]
      exact Submodule.smul_mem _ _ (hf i)
    · rw [Function.update_of_ne h]
      exact hf j
  suffices ∏ j, g j = c • ∏ j, f j from this ▸ prod g hg
  unfold g
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), smul_mul_assoc, Finset.sdiff_singleton_eq_erase,
    Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

@[elab_as_elim] theorem FParts.marks_induction {K : Scope} (h : FParts J K)
    (hw : ∀ i, GoodWidthIn (J i) (W i)) (s : MarkVal) (hs : s ∈ marks E (∑ i, W i))
    {P : MarkVal → Prop}
    (prod : ∀ f : ι → MarkVal, (∀ i, f i ∈ marks E (W i)) → P (∏ i, f i))
    (add : ∀ a b, a ∈ marks E (∑ i, W i) → b ∈ marks E (∑ i, W i) →
      P a → P b → P (a + b)) :
    P s :=
  sections_sum_induction (fun i => (hw i).1.toRawWidth)
    (fun i => (hw i).2) h.disj s hs prod add

end Nary

section Binary
variable {t : Bool} {U V : Width} {I J : Scope}

@[elab_as_elim] theorem sections_add_induction
    (hu : RawWidth t U) (hv : RawWidth t V) (hi : U.In I) (hj : V.In J) (hd : Disjoint I J)
    (s : MarkVal) (hs : s ∈ sections E t (U + V))
    {P : MarkVal → Prop}
    (mul : ∀ f g : MarkVal, f ∈ sections E t U → g ∈ sections E t V → P (f * g))
    (add : ∀ a b, a ∈ sections E t (U + V) → b ∈ sections E t (U + V) →
      P a → P b → P (a + b)) :
    P s := by
  rw [sections_add_of_disjoint E hu hv hi hj hd] at hs add
  exact Submodule.mul_induction_on' (C := fun f _ => P f)
    (fun f hf g hg => mul f g hf hg) (fun a ha b hb => add a b ha hb) hs

@[elab_as_elim] theorem FParts₂.marks_induction {K : Scope} (h : FParts₂ I J K)
    (hu : GoodWidthIn I U) (hv : GoodWidthIn J V)
    (s : MarkVal) (hs : s ∈ marks E (U + V))
    {P : MarkVal → Prop}
    (mul : ∀ f g : MarkVal, f ∈ marks E U → g ∈ marks E V → P (f * g))
    (add : ∀ a b, a ∈ marks E (U + V) → b ∈ marks E (U + V) →
      P a → P b → P (a + b)) :
    P s :=
  sections_add_induction hu.1.toRawWidth hv.1.toRawWidth hu.2 hv.2 h.disj s hs mul add

end Binary
end OAI.NumberTheory.BSD
