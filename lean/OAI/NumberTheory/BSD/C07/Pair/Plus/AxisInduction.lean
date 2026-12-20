module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.AxisStep
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C06.XP.MarkInduction

/-!
# Induction on diagonal steps

On upward domains, steps on individual axes generate all steps
(with addition, zero; also scalars for empty scope).
Künneth is used in its additive version for two blocks.
-/

public section

-- Speed of Kalg instance search
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

open scoped ComplexOrder
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD

variable {J : Scope}

theorem FMat.In.diagW_of_zero {d : J → ℚ} {K : Scope}
    (h : ∀ i : J, i.val ∉ K → d i = 0) : (BSD.diagW d).In K := by
  refine .sum fun i _ => ?_
  by_cases hi : i.val ∈ K
  · exact .w hi
  rw [h i hi, Axis.w_zero]
  exact .zero

namespace C07

variable [MarkAPI] {E : Geo} {p : Set (J → ℚ)}

/-- Peel one axis from a diagonal step. -/
theorem mark_axis_induction (hd : AllDiv J)
    {a b c : J → ℚ} {i : J} (hab : AxisStep i a b) (hbc : b i = c i)
    {s} (hs : s ∈ marks E (diagW c - diagW a))
    {P : MarkVal → Prop}
    (mul : ∀ t u, t ∈ marks E (diagW c - diagW b) →
      u ∈ marks E (diagW b - diagW a) → P (t*u))
    (add : ∀ t u, t ∈ marks E (diagW c - diagW a) →
      u ∈ marks E (diagW c - diagW a) → P t → P u → P (t+u)) :
    P s := by
  have hp := FParts₂.sdiff (Finset.singleton_subset_iff.mpr i.property)
  rw [← sub_add_sub_cancel (diagW c) (diagW b)] at hs add
  refine hp.swap.marks_induction ?_ ?_ s hs mul add
  · rw [← diagW_sub]
    refine ⟨(GoodWidthIn.diagW hd).1, .diagW_of_zero fun j hj => ?_⟩
    have : j = i := Subtype.ext (by simpa [j.property] using hj)
    rw [this, Pi.sub_apply, hbc, sub_self]
  · rw [hab.diagW_sub]
    exact .w (by simp) (hd i.property)

/-- Closure conditions within increasing steps. -/
structure AxisClosed (E : Geo) (p : Set (J → ℚ))
    (P : (J → ℚ) → (J → ℚ) → MarkVal → Prop) : Prop where
  scalar (he : J = ∅) {a} (ha : a ∈ p) (r : Kalg) :
    P a a (algebraMap Kalg MarkVal r)
  axis {a b} (ha : a ∈ p) (hb : b ∈ p) (hle : a ≤ b)
    {i : J} (step : AxisStep i a b)
    {s} (hs : s ∈ marks E (i.val.w (b i - a i))) :
    P a b s
  add {a b} (ha : a ∈ p) (hb : b ∈ p) (hle : a ≤ b)
    {s t} (hs : s ∈ marks E (diagW b - diagW a)) (ht : t ∈ marks E (diagW b - diagW a)) :
    P a b s → P a b t → P a b (s+t)
  mul {a b c} (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
    (hab : a ≤ b) (hbc : b ≤ c)
    {t u} (ht : t ∈ marks E (diagW c - diagW b)) (hu : u ∈ marks E (diagW b - diagW a)) :
    P b c t → P a b u → P a c (t*u)

namespace AxisClosed

variable {P : (J → ℚ) → (J → ℚ) → MarkVal → Prop}
  (hP : AxisClosed E p P)

include hP

theorem step_le (hd : AllDiv J) (hp : IsUpperSet p) {a c} (ha : a ∈ p) (hle : a ≤ c)
    {s} (hs : s ∈ marks E (diagW c - diagW a)) :
    P a c s := by
  suffices ∀ K : Finset J, (∀ j ∉ K, a j = c j) → P a c s from
    this Finset.univ (by simp)
  intro K
  induction K using Finset.induction_on generalizing a s with
  | empty =>
    intro h
    have : a = c := funext (fun j => h j (by simp))
    subst c
    rw [sub_self] at hs
    rcases J.eq_empty_or_nonempty with he|hne
    · obtain ⟨r,rfl⟩ := mem_sections_zero.mp hs
      exact hP.scalar he ha r
    · obtain ⟨i,hi⟩ := hne
      refine hP.axis ha ha le_rfl (i := ⟨i,hi⟩) .refl ?_
      rwa [sub_self, Axis.w_zero]
  | @insert i K hi ih =>
    intro h
    let b := Function.update a i (c i)
    have hab : AxisStep i a b := .update
    have hbc : b i = c i := Function.update_self ..
    have he : a ≤ b := hab.le_of_le (hbc.symm ▸ hle i)
    have he' : b ≤ c := by
      intro j
      by_cases hj : j = i
      · subst j; exact hbc.le
      rw [← hab j hj]
      exact hle j
    have hb := hp he ha
    have hc := hp hle ha
    refine mark_axis_induction hd hab hbc hs (fun t u ht hu =>
      hP.mul ha hb hc he he' ht hu (ih hb he' ht ?_) (hP.axis ha hb he hab ?_))
      (fun _ _ => hP.add ha hc hle)
    · intro j hj
      by_cases e : j = i
      · exact e ▸ hbc
      exact (hab j e).symm.trans (h j (by simp [e, hj]))
    · rwa [← hab.diagW_sub]

theorem step [MarkRR] (hd : AllDiv J) (hp : IsUpperSet p)
    {a c} (ha : a ∈ p) (zero : P a c 0)
    {s} (hs : s ∈ marks E (diagW c - diagW a)) :
    P a c s := by
  by_cases h : s = 0
  · rwa [h]
  exact hP.step_le hd hp ha
    (diagW_le.mp (sub_nonneg.mp (nonneg_of_mem_sections hs h))) hs

end AxisClosed
end C07
end OAI.NumberTheory.BSD
