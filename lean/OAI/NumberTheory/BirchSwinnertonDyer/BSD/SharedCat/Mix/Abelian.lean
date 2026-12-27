module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.AbelianImpl

/-!
# Abelian row lemma

Homology restriction comparison for the deleted join. As in
`Mix.Transfer`, an optional grading offset is supported.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open HomologicalComplex

namespace BSD.SharedCat.Mix

variable {I : Type*} [LinearOrder I] {J K : Finset I}
  {C : Type*} [Category* C]

section
variable [Abelian C]

/-- Vanishing of rows implies mono (resp. epi one degree lower). -/
theorem mono_epi_source (r : ℤ) (X : Mix J K ⥤ C) (k : ℤ)
    (row : ∀ A : Faces K,
      ((cubeFr (J \ A.1)).cochain (rowDiag X A)).ExactAt (k - r - A.1.card)) :
    Mono (homologyMap (((sourceMap J K).offset r).res X) k) ∧
      Epi (homologyMap (((sourceMap J K).offset r).res X) (k-1)) := by
  exact mono_epi_impl r X k row

theorem iso_source (r : ℤ) (X : Mix J K ⥤ C) (k : ℤ)
    (row : ∀ A : Faces K, ∀ i, i ≤ k + 1 - r - A.1.card →
      ((cubeFr (J \ A.1)).cochain (rowDiag X A)).ExactAt i) :
    IsIso (homologyMap (((sourceMap J K).offset r).res X) k) := by
  have := (mono_epi_source r X k (fun A => row A _ (by omega))).1
  have q := (mono_epi_source r X (k+1) (fun A => row A _ (by omega))).2
  rw [add_sub_cancel_right] at q
  exact isIso_of_mono_of_epi _

variable {L : Finset I}

/-- Row functor into a simplex. -/
def adjoin (hj : J ⊆ L) (hk : K ⊆ L) (A : Faces K) :
    Subsets J ⥤ Faces L :=
  let f (s : Subsets J) : Faces L := ⟨s.1 ∪ A.1,
    Finset.union_subset (s.2.trans hj) (A.2.1.trans hk),
    A.2.2.mono Finset.subset_union_right⟩
  (show Monotone f from fun _ _ h => Finset.union_subset_union h le_rfl).functor

/-- Disjoint variant: adjoining independent vertices to a simplex. -/
theorem mono_epi_simplex (r : ℤ) (hj : J ⊆ L) (hk : K ⊆ L)
    (disj : Disjoint J K) (hl : L ⊆ J ∪ K) (X : Faces L ⥤ C) (k : ℤ)
    (row : ∀ A : Faces K,
      ((cubeFr J).cochain (adjoin hj hk A ⋙ X)).ExactAt (k - r - A.1.card)) :
    Mono (homologyMap (((simplexFaceMap hj).offset r).res X) k) ∧
      Epi (homologyMap (((simplexFaceMap hj).offset r).res X) (k-1)) := by
  let F := (foldMap hj hk).offset r
  obtain ⟨m,e⟩ := mono_epi_source r (F.functor ⋙ X) k (fun A => by
    have aux (S : Finset I) (h : S ⊆ L) (eq : S = J) :
        ((cubeFr S).cochain (adjoin h hk A ⋙ X)).ExactAt (k - r - A.1.card) := by
      subst S
      exact row A
    exact aux _ (Finset.sdiff_subset.trans hj)
      (Finset.sdiff_eq_self_of_disjoint (disj.mono_right A.2.1)))

  let S := (sourceMap J K).offset r
  have : IsIso (F.res X) := F.isIso_res (bijective_fold hj hk disj hl) X
  have aux (i) : IsIso (homologyMap (F.res X) i) :=
    inferInstanceAs (IsIso ((homologyFunctor C _ i).map (F.res X)))
  change Mono (homologyMap ((S.trans F).res X) k) ∧ Epi (homologyMap ((S.trans F).res X) (k-1))
  erw [S.res_trans F, homologyMap_comp, homologyMap_comp]
  constructor
  · exact mono_comp _ (homologyMap (S.res (F.functor ⋙ X)) k)
  · exact epi_comp _ (homologyMap (S.res (F.functor ⋙ X)) (k-1))

theorem iso_simplex (r : ℤ) (hj : J ⊆ L) (hk : K ⊆ L)
    (disj : Disjoint J K) (hl : L ⊆ J ∪ K) (X : Faces L ⥤ C) (k : ℤ)
    (row : ∀ A : Faces K, ∀ i, i ≤ k + 1 - r - A.1.card →
      ((cubeFr J).cochain (adjoin hj hk A ⋙ X)).ExactAt i) :
    IsIso (homologyMap (((simplexFaceMap hj).offset r).res X) k) := by
  have := (mono_epi_simplex r hj hk disj hl X k (fun A => row A _ (by omega))).1
  have q := (mono_epi_simplex r hj hk disj hl X (k+1) (fun A => row A _ (by omega))).2
  rw [add_sub_cancel_right] at q
  exact isIso_of_mono_of_epi _

end

/-- If the outgoing edges of pure source vanish, it splits off. -/
theorem split_source [Preadditive C] [Limits.HasFiniteBiproducts C]
    (r : ℤ) (X : Mix J K ⥤ C)
    (zero : ∀ x y : Mix J K, x.tgt = ∅ → y.tgt ≠ ∅ →
      (cell J K).inc x y ≠ 0 → ∀ le : x ≤ y, X.map (homOfLE le) = 0) :
    ∃ s, s ≫ ((sourceMap J K).offset r).res X = 𝟙 _ ∧
      s ≫ ((targetMap J K).offset r).res X = 0 := by
  exact split_impl r X zero

end BSD.SharedCat.Mix

end OAI.NumberTheory.BirchSwinnertonDyer
