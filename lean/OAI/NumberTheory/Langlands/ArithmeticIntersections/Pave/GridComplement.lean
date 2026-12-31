module

public import OAI.NumberTheory.Langlands.RankedGrid
import OAI.Combinatorics.Langlands.Complement
import OAI.NumberTheory.Langlands.GridCountable

/-!
# Complementing grid sets

A rectangular lemma: the union of sets given by (chain test) AND
(Boolean selector), on a grid, is complemented if all the chain cuts
are. Applies to age and jet rectangles in the simplex.
-/

open Set

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave

open Combinatorics.Langlands

variable {Ω L : Type} [Preorder Ω] [MeasurableSpace Ω] [CompleteLattice L]
  [Ranked L] [CutOK L]

private lemma part (G : Grid Ω L) {U X S : Set Ω}
    (hx : UpperEvent X) (sub : X ⊆ U) (i : IsComplemented (G.cut X))
    (hs : UpperEvent S) (hs' : UpperEvent (U \ S)) :
    IsComplemented (G.cut (X ∩ (U \ S))) := by
  refine isComplemented_left (b := G.cut (X ∩ S)) ?_ ?_
  · rw [disjoint_iff, ← G.cut_inter (hx.inter hs') (hx.inter hs),
      show X ∩ (U \ S) ∩ (X ∩ S) = ∅ by grind, G.cut_empty]
  · rwa [← G.cut_union (hx.inter hs') (hx.inter hs), show X ∩ (U \ S) ∪ X ∩ S = X by grind]

private lemma add (G : Grid Ω L) {U X Y S : Set Ω}
    (hx : UpperEvent X) (hy : UpperEvent Y) (sub : X ⊆ Y) (sub' : Y ⊆ U)
    (hs : UpperEvent S) (hs' : UpperEvent (U \ S))
    (ix : IsComplemented (G.cut X)) (iy : IsComplemented (G.cut Y)) :
    IsComplemented (G.cut (Y ∩ S ∪ X)) := by
  rw [show Y ∩ S ∪ X = Y ∩ S ∪ (X ∩ (U \ S)) by grind,
    G.cut_union (hy.inter hs) (hx.inter hs')]
  refine isComplemented_replace ?_ ?_
    (G.cut_mono (hx.inter hs') (hy.inter hs') (inter_subset_inter_left _ sub))
    (part G hx (sub.trans sub') ix hs hs')
  · rw [disjoint_iff, ← G.cut_inter (hy.inter hs) (hy.inter hs'),
      show Y ∩ S ∩ (Y ∩ (U \ S)) = ∅ by grind, G.cut_empty]
  · rwa [← G.cut_union (hy.inter hs) (hy.inter hs'), show Y ∩ S ∪ Y ∩ (U \ S) = Y by grind]

public lemma rectangle_complement {ι : Type}
    (G : Grid Ω L) (t : ι → ℝ) {U : Set Ω} {A S : ι → Set Ω}
    (ha : ∀ i, UpperEvent (A i))
    (sub : ∀ i, A i ⊆ U) (ord : ∀ i j, t i ≤ t j → A i ⊆ A j)
    (hs : ∀ i, UpperEvent (S i)) (hs' : ∀ i, UpperEvent (U \ S i))
    (h : ∀ i, IsComplemented (G.cut (A i))) :
    IsComplemented (⨆ i, G.cut (A i ∩ S i)) := by
  classical
  let f i := G.cut (A i ∩ S i)
  rw [show (⨆ i, G.cut (A i ∩ S i)) = ⨆ s : Finset ι, s.sup f from
    le_antisymm (iSup_le fun i => le_iSup_of_le {i} (by simp [f]))
      (iSup_le fun _ => Finset.sup_le (fun i _ => le_iSup f i))]
  refine isComplemented_iSup (fun _ _ le => Finset.sup_mono le) (fun s => ?_)
  have ev := fun i => (ha i).inter (hs i)
  unfold f
  rw [← G.cut_biUnion_finset ev]
  induction s using Finset.induction_on_max_value t with
  | empty => simpa using (isComplemented_bot (α := L))
  | insert a s _ hm ih =>
    rw [Finset.set_biUnion_insert]
    exact add G (UpperEvent.biUnion_finset ev s) (ha a)
      (iUnion₂_subset fun i hi => inter_subset_left.trans (ord i a (hm i hi))) (sub a)
      (hs a) (hs' a) ih (h a)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Pave
