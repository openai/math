module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ControlRaw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSys

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw
open CategoryTheory
variable {R : Type*} [Ring R]

/-- Support-only `TameSys`: "good family" means all entries are supported.
Used in tandem with the `Plot` version: by applying a general tameness lemma
a second time with `supportSys` to one point (support fixed there), one can
retain support through all constructions. Thus support estimates can be
transported without explicit support theorems parallel to the general tameness API. -/
abbrev supportSys (S : Subring R) : TameSys (Raw R) where
  GoodObj _ X := ∀ i, (X i).over S
  GoodMap _ _ _ f := ∀ i, (f i).over S

private lemma over_sum {X Y : Raw R} {J : Type} {S : Subring R}
    {f : J → (X ⟶ Y)} (hf : ∀ i, (f i).over S) (s : Finset J) :
    Proj.Hom.over (∑ j ∈ s, f j) S := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (hf i).add ih

private lemma over_chain {n : ℕ} (hn : 0 < n)
    {X : Fin (n + 1) → Raw R} {f : ∀ j, X (src j) ⟶ X (tgt j)}
    {S : Subring R} (hf : ∀ j, (f j).over S) : (chain f).over S := by
  induction n with
  | zero => simp at hn
  | succ n ih =>
    rw [chain_cons]
    by_cases h : 0 < n
    · exact (hf _).comp (ih h (X := fun i => X (tgt i)) fun j => hf (tgt j))
    · have : n = 0 := by omega
      subst n
      rw [chain_nil, Category.comp_id]
      exact hf fstV

instance (S : Subring R) : (supportSys S).Law where
  obj_reindex h e j := h (e j)
  obj_mono h _ := h
  obj_empty i := isEmptyElim i
  obj_glue p h h' i := by
    by_cases hi : p i
    · exact h ⟨i, hi⟩
    · exact h' ⟨i, hi⟩
  reindex h e j := h (e j)
  mono h _ := h
  glue p h h' i := by
    by_cases hi : p i
    · exact h ⟨i, hi⟩
    · exact h' ⟨i, hi⟩
  zero _ := .zero
  id h i := (h i).id
  neg h i := (h i).neg
  add h h' i := (h i).add (h' i)
  comp h h' i := (h i).comp (h' i)
  sum _ h i := over_sum (fun j => h ⟨i,j⟩) _
  chain_pos _ hpos h i := over_chain (hpos i) fun j => h ⟨i,j⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw
