module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Transport
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.UnivLaws

/-!
Grouping: regarding a word as one letter.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
open Sheet Sheet.Arr Sheet.Ob Word

variable {C : Sheet} [C.Linear KB] [C.Tensor] {W : C.Ob} {α Λ : Type}
variable (g : WordGrid W α Λ)
variable (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]

def groupWord : Grid ((W.word J).word I) (I × (J × α)) (I → J → Λ) :=
  (g.word (I × J)).transport (groupCoord (.refl _) α) (groupLabel (.refl _) Λ)
    (W.wordGroup_on (.refl _)) (iso_groupTen ..)

@[expose] def group : WordGrid (W.word J) (J × α) (J → Λ) where
  letter := g.word J
  word I _ _ _ := g.groupWord J I

@[simp] theorem group_letter : (g.group J).letter = g.word J := rfl

theorem reindex_group :
    (g.word (I × J)).Reindex ((g.group J).word I)
      (groupCoord (.refl _) α) (groupLabel (.refl _) Λ)
      (W.wordGroup (.refl (I × J))).inv :=
  (g.word (I × J)).reindex_transport ..

private theorem castProd
    {X Y Z : C.Ob} {I Λ J M K N : Type}
    {p : Grid X I Λ} {q : Grid Y J M} {r : Grid Z K N}
    {e e' : J ⊕ K ≃ I} {b b' : Λ ≃ M × N} {f f' : C.Arr}
    (h : p.IsProd q r e b f) (he : ∀ x, e x = e' x)
    (hb : ∀ x, b x = b' x) (hf : f = f') : p.IsProd q r e' b' f' := by
  cases Equiv.ext he; cases Equiv.ext hb; cases hf; exact h

namespace Valid

variable {g} (hg : g.Valid)
variable {J I}
variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
include hg

theorem reindex_group' (e : I × J ≃ K) :
    (g.word K).Reindex ((g.group J).word I)
      (groupCoord e α) (groupLabel e Λ) (W.wordGroup e).inv := by
  have h := (hg.rename e).trans (g.reindex_group J I)
  unfold wordRename wordGroup at h
  rwₒ [← inv_comp_eq, groupTen_reTen (fun _ => W) e] at h
  exact h

private theorem unary_group :
    ((g.group J).word Unit).Reindex (g.group J).letter
      (unaryCoord (J × α)) (unaryLabel (J → Λ)) (W.word J).id := by
  have h := (hg.reindex_group' (unaryCoord J).symm).symm
  unfold wordGroup at h
  rwₒ [Iso.inv_inv, groupTen_unique_left _ _ () (.refl _) (fun _ => rfl), reTen_refl] at h
  exact h

private theorem rename_group (e : K ≃ I) :
    ((g.group J).word I).Reindex ((g.group J).word K)
      (renameCoord e (J × α)) (renameLabel e (J → Λ)) ((W.word J).wordRename e).inv := by
  have he : W.wordGroup (renameCoord e J) =
      (W.word J).wordRename e ⊚ W.wordGroup (.refl (I × J)) :=
    (reTen_groupTen (fun _ => W) (.refl (I × J)) e).symm
  have h := (g.reindex_group J I).symm.trans (hg.reindex_group' (renameCoord e J))
  rw [he] at h
  unfold wordGroup wordRename at h
  rwₒ [Iso.inv_inv, inv_comp_eq, ← comp_assoc, Iso.comp_inv, id_comp] at h
  exact h

variable {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]

private theorem split_group (e : K ⊕ L ≃ I) :
    ((g.group J).word I).IsProd ((g.group J).word K) ((g.group J).word L)
      (splitCoord e (J × α)) (splitLabel e (J → Λ)) ((W.word J).wordSplit e).inv := by
  have he : W.wordGroup (.refl (K × J)) * W.wordGroup (.refl (L × J)) ⊚
        W.wordSplit (splitCoord e J) =
      (W.word J).wordSplit e ⊚ W.wordGroup (.refl (I × J)) :=
    (splitTen_groupTen (fun _ => W) (.refl (I × J)) e (splitCoord e J) (.refl _) (.refl _)
      (fun _ _ => rfl) (fun _ _ => rfl)).symm
  refine castProd ((g.reindex_group J I).symm.isProd
    ((hg.split (splitCoord e J)).reindex (g.reindex_group J K) (g.reindex_group J L))) ?_ ?_ ?_
  · intro x; cases x <;> rfl
  · intro x; rfl
  · unfold wordGroup wordSplit at he ⊢
    rwₒ [Iso.inv_inv, ← Iso.inv_mul, ← inv_comp_eq, he, inv_comp_eq,
      ← comp_assoc, Iso.comp_inv, id_comp]

variable (J)

theorem group : (g.group J).Valid where
  unary := hg.unary_group
  rename := hg.rename_group
  split := hg.split_group

end Valid
end OAI.NumberTheory.BSD.RADCOM.C11.WordGrid
