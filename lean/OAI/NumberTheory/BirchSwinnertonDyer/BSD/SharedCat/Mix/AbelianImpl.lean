module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Maps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Mix.Filter
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Abelian arguments on deleted joins (implementation)
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open HomologicalComplex

namespace BSD.SharedCat.Mix

variable {I : Type*} [LinearOrder I] {J K : Finset I}
  {C : Type*} [Category* C]

section

variable [Abelian C] (k : ℤ)
  {U V W : CochainComplex C ℤ}

private def P (f : U ⟶ V) :=
  Mono (homologyMap f k) ∧ Epi (homologyMap f (k-1))

private lemma pIso (f : U ⟶ V) [IsIso f] : P k f := by
  have aux (i) : IsIso (homologyMap f i) :=
    inferInstanceAs (IsIso ((homologyFunctor C _ i).map f))
  exact ⟨inferInstance, inferInstance⟩

private lemma pComp {f : U ⟶ V} {g : V ⟶ W} (hf : P k f) (hg : P k g) :
    P k (f ≫ g) := by
  rw [P, homologyMap_comp, homologyMap_comp]
  obtain ⟨_,_⟩ := hf; obtain ⟨_,_⟩ := hg
  exact ⟨mono_comp .., epi_comp ..⟩

private lemma step (r : ℤ) (X : Mix J K ⥤ C)
    {d c : Down K} {A : Faces K} (ha : A ∈ d.rows)
    (h : c.rows ⊆ d.rows) (he : c.rows = d.rows \ {A})
    (row : ((cubeFr (J \ A.1)).cochain (rowDiag X A)).ExactAt
      (k - r - A.1.card)) :
    P k (((Down.embedFace J h).offset r).res
      (((d.face J).offset r).functor ⋙ X)) := by
  let Y := ((d.face J).offset r).functor ⋙ X
  let H := Down.decomp J r ha h he
  suffices z : IsZero ((((rowCell J A).offset r).cochain
      ((Down.hi J r ha).pull Y)).homology k) from
    ((H.ses Y).les.isZero₁_iff k |>.mp z).symm
  exact row.isZero_homology.of_iso (
    (homologyFunctor C _ k).mapIso
      ((rowChange J A r).cochainIso (rowDiag X A)) ≪≫
    ((homologyFunctor C (.up ℤ) 0).shiftIso (-A.1.card - r) k
      (k - r - A.1.card) (by omega)).app _)

public theorem mono_epi_impl (r : ℤ) (X : Mix J K ⥤ C) (k : ℤ)
    (row : ∀ A : Faces K,
      ((cubeFr (J \ A.1)).cochain (rowDiag X A)).ExactAt (k - r - A.1.card)) :
    Mono (homologyMap (((sourceMap J K).offset r).res X) k) ∧
      Epi (homologyMap (((sourceMap J K).offset r).res X) (k-1)) := by
  let q (d : Down K) := (d.face J).offset r
  let s (d : Down K) := (d.fromSource J).offset r
  have aux (d : Down K) : P k ((s d).res ((q d).functor ⋙ X)) := by
    induction d using Down.induction with
    | bot =>
      have := (s ⊥).isIso_res (Down.bij_bot J) ((q ⊥).functor ⋙ X)
      exact pIso ..
    | step d c A ha he _ ih =>
      have h : c.rows ⊆ d.rows := he ▸ Set.sdiff_subset
      change P k (((s c).trans ((Down.embedFace J h).offset r)).res _)
      rw [Cell.FaceMap.res_trans]
      exact pComp k (step k r X ha h he (row A)) ih
  change P k (((s ⊤).trans (q ⊤)).res X)
  rw [Cell.FaceMap.res_trans]
  have := (q ⊤).isIso_res (Down.bij_top J) X
  exact pComp k (pIso ..) (aux ⊤)

end

open Cell

section
variable [Preadditive C]
  {ι κ : Type*} [Preorder ι] [Preorder κ] {c : Cell ι} {d : Cell κ}
  [c.HasCochain C] [d.HasCochain C]
  (f : Embedding c d) (X : κ ⥤ C)

/-- Extension by zero, when outgoing edges vanish. -/
private def extend (h : ∀ i j, j ∉ Set.range f → d.edge X (f i) j = 0) :
    c.cochain (f.pull X) ⟶ d.cochain X where
  f := f.inclTerm X
  comm' := by
    rintro n _ rfl
    apply π_ext; intro j _
    rw [Category.assoc, d_π, comp_δ, Category.assoc]
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      rw [f.inclTerm_π, d_π,
          f.δ _ _ _ (fun _ _ => f.inclTerm_π_zero X n _)]
      simp only [f.inclTerm_π]
    · rw [f.inclTerm_π_zero X _ _ hj, comp_zero]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k ∈ Set.range f
      · obtain ⟨i,rfl⟩ := hk
        rw [h i j hj, comp_zero]
      · beta_reduce; rw [f.inclTerm_π_zero X _ _ hk, zero_comp]
end

public theorem split_impl [Preadditive C] [Limits.HasFiniteBiproducts C]
    (r : ℤ) (X : Mix J K ⥤ C)
    (zero : ∀ x y : Mix J K, x.tgt = ∅ → y.tgt ≠ ∅ →
      (cell J K).inc x y ≠ 0 → ∀ le : x ≤ y, X.map (homOfLE le) = 0) :
    ∃ s, s ≫ ((sourceMap J K).offset r).res X = 𝟙 _ ∧
      s ≫ ((targetMap J K).offset r).res X = 0 := by
  let f : Embedding ((simplex J).offset r) ((cell J K).offset r) :=
    ⟨source J K, fun _ => rfl, fun i j => by
      by_cases h : i ≤ j
      · exact (sourceMap J K).inc h
      · rw [inc_eq_zero _ h, inc_eq_zero _ (mt (source J K).le_iff_le.mp h)]⟩
  refine ⟨extend f X (fun i j hj => ?_), ?_, ?_⟩
  · by_cases h : (cell J K).inc (f i) j = 0
    · exact edge_zero _ _ h
    · rw [edge_of_le _ _ ((cell J K).le h),
          zero _ _ rfl (mt mem_range_source.mpr hj) h, smul_zero]
  · ext n; exact f.inclTerm_resTerm X n
  · ext n
    apply π_ext; intro i _
    rw [comp_f, zero_f, Category.assoc, FaceMap.res_π, zero_comp]
    exact f.inclTerm_π_zero X n _ (mt mem_range_source.mp i.2.2.ne_empty)

end BSD.SharedCat.Mix

end OAI.NumberTheory.BirchSwinnertonDyer
