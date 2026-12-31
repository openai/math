module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Pull
import OAI.NumberTheory.Langlands.BlochKato.Price.Ruler

/-!
# Composition of profile pullbacks

Mark codes needn't compose, but regrouping either way is the same
up to local relabelling, so prices don't change.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

open scoped Classical

variable {k I J K : Type}

lemma Pencil.legs_push [Field k] [DecidableEq J] (P : Pencil k I) (f : I → J) :
    (P.push f).legs = P.legs.image f := by
  apply Finset.coe_injective
  rw [Finset.coe_image]
  apply Set.Subset.antisymm
  · rw [legs_subset, push_on, ← legs_subset]
    exact Set.subset_preimage_image _ _
  · rw [Set.image_subset_iff, legs_subset, ← push_on]
    exact on_legs _

lemma Mark.group_group_iff [DecidableEq J] (m n : Mark I)
    (f : I → J) (g : J → K) (p : Finset I) (a : K) :
    (m.group p f).group (p.image f) g a = (n.group p f).group (p.image f) g a ↔
      m.group p (g ∘ f) a = n.group p (g ∘ f) a := by
  simp only [group_eq_iff]
  exact ⟨fun h i hi e => h _ (Finset.mem_image_of_mem f hi) e i hi rfl,
    fun h _ _ e i hi e' => h i hi ((congrArg g e').trans e)⟩

namespace Room

variable [NormedField k] [IsUltrametricDist k] {s : Set K} (C : Room k s)

lemma eval_placement (P : Pencil k I) (r : Mark I → Mark K) (z) :
    C.eval (Finsupp.mapDomain r P) z =
      ∑ i ∈ P.support, C.label (r i) (Finsupp.linearCombination k z (P i)) := by
  change (Finsupp.mapDomain r P).sum (fun i a =>
    C.label i (Finsupp.linearCombination k z a)) = _
  exact Finsupp.sum_mapDomain_index (by simp) (by simp)

/-- Placement invariance of evaluation price. -/
lemma h_eval_placement (P : Pencil k I) (r r' : Mark I → Mark K)
    (det : ∀ i : s, ∀ m n, r m i = r n i ↔ r' m i = r' n i) (z) :
    C.h (C.eval (Finsupp.mapDomain r P) z) =
      C.h (C.eval (Finsupp.mapDomain r' P) z) := by
  rw [eval_placement, eval_placement]
  let x m := Finsupp.linearCombination k z (P m)
  have e : C.note (fun m => C.label (r m) (x m)) =
      C.note (fun m => C.label (r' m) (x m)) := by
    rw [Pre.note_label, Pre.note_label, C.note_mark_eq det]
  apply C.h_bill_eq
  apply Pre.bill_lin e
  intro _ _ _ a b eq
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => eq m

lemma h_eval_push_push (P : Pencil k I) (f : I → J) (g : J → K) (z) :
    C.h (C.eval ((P.push f).push g) z) =
      C.h (C.eval (P.push (g ∘ f)) z) := by
  rw [Pencil.push, Pencil.legs_push, Pencil.push, ← Finsupp.mapDomain_comp]
  exact C.h_eval_placement _ _ _ (fun _ _ _ => Mark.group_group_iff ..) _

theorem pull_comp (g : J → K) (f : I → J) :
    (C.profile.pull g).pull f = C.profile.pull (g ∘ f) := by
  ext t
  simp only [Profile.pull, profile, Test.push_on, Set.preimage_comp]
  simp only [ratio, Test.push, h_eval_push_push]

end Room

end OAI.NumberTheory.Langlands.BlochKato.Price
