module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Word
public import OAI.NumberTheory.BSD.RADCOM.C11.Word.Equiv
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Unzip
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow

/-!
# Flat slot words to iterated slot words

Braiding the coefficient out at each copy.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Pr
open Finset C11.Word Sheet Arr Ob
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {G : Sheet} [G.Tensor] (M : G.Ob) (C : Type) [Fintype C]

/-- Pack flattened slots with coefficient word into a word of slot powers. -/
def wrap (I : Type) [Fintype I] (Y : G.Ob) : G.Arr :=
  (unzipTen univ (fun _ : I => M.word C) (fun _ => Y)).inv ⊚
    M.wordGroup (Equiv.refl (I × C)) * (Y.word I).id

@[wt] theorem src_wrap (Y : G.Ob) : (wrap M C I Y).src = M.letter (I × C) (Y.word I) := by
  unfold wrap wordGroup letter; wt

@[wt] theorem tgt_wrap (Y : G.Ob) : (wrap M C I Y).tgt = (M.letter C Y).word I := by
  unfold wrap letter; wt

@[wt] theorem iso_wrap (Y : G.Ob) : (wrap M C I Y).Iso := by
  unfold wrap wordGroup; wt


private theorem unwrap (Y : G.Ob) :
    unzipTen univ (fun _ : I => M.word C) (fun _ => Y) ⊚ wrap M C I Y =
      M.wordGroup (Equiv.refl (I × C)) * (Y.word I).id := by
  unfold wrap wordGroup
  rwₒ [← comp_assoc, Iso.comp_inv, id_comp]

attribute [local wt] letter_def

theorem wrap_unary (Y : G.Ob) :
    wrap M C Unit Y = M.rename (unaryCoord C) Y := by
  have h := unwrap (I := Unit) M C Y
  rw [unzipTen, univ_toList_unique (), unzipWord_singleton, Y.word_unary,
    wordGroup, groupTen_unique_left _ _ () (unaryCoord C) (by intro; rfl)] at h
  exact (id_comp ((tgt_wrap ..).trans (word_unary _))).symm.trans h

theorem wrap_rename (Y : G.Ob) (e : J ≃ I) :
    (M.letter C Y).wordRename e ⊚ wrap M C I Y =
      wrap M C J Y ⊚ M.rename (renameCoord e C) (Y.word J) ⊚
        M.withCoeff (I × C) (Y.wordRename e) := by
  unfold wordRename letter
  apply (show (unzipTen univ (fun _ : J => M.word C) (fun _ => Y)).Iso by wt).mono.cancel
    (by wt) (by wt)
  rwₒ [← comp_assoc, unzipTen_reTen (fun _ => M.word C) (fun _ => Y) e, comp_assoc, unwrap,
    ← comp_assoc _ (wrap ..), unwrap, rename, withCoeff]
  unfold wordGroup
  rwₒ [← comp_mul_comp, comp_id, ← comp_mul_comp, id_comp, comp_id,
    ← comp_mul_comp, id_comp, reTen_groupTen (fun _ => M) _ e,
    groupTen_reTen (fun _ => M) (renameCoord e C)]
  rfl

theorem wrap_split (Y : G.Ob) (e : J ⊕ K ≃ I) :
    (M.letter C Y).wordSplit e ⊚ wrap M C I Y =
      wrap M C J Y * wrap M C K Y ⊚ M.peel (splitCoord e C) (Y.word J) (Y.word K) ⊚
        M.withCoeff (I × C) (Y.wordSplit e) := by
  let i := interchange ((M.word C).word J) (Y.word J) ((M.word C).word K) (Y.word K)
  let u (L : Type) [Fintype L] := unzipTen univ (fun _ : L => M.word C) (fun _ => Y)
  unfold wordSplit letter
  apply (show (i ⊚ u J * u K).Iso by unfold i u; wt).mono.cancel
    (by unfold i u; wt) (by unfold i u; wt)
  unfold i u
  rwₒ [← comp_assoc _ (splitTen ..), comp_assoc (interchange ..) _ (splitTen ..),
    unzipTen_splitTen (fun _ => M.word C) (fun _ => Y) e, comp_assoc, unwrap,
    comp_assoc, ← comp_assoc _ (wrap .. * _), ← comp_mul_comp, ← comp_mul_comp, unwrap, unwrap]
  rwₒ [← comp_assoc (interchange ..), interchange_nat_on
    (M.wordGroup_on _) (show (Y.word J).id :ₒ Y.word J ⟶ Y.word J from ⟨rfl, rfl⟩)
    (M.wordGroup_on _) (show (Y.word K).id :ₒ Y.word K ⟶ Y.word K from ⟨rfl, rfl⟩)]
  unfold wordGroup
  rwₒ [comp_assoc, peel_eq, comp_assoc (interchange ..), ← comp_assoc (interchange ..),
    interchange_interchange, id_comp, withCoeff, ← comp_mul_comp, comp_id, comp_id,
    id_comp, ← comp_mul_comp, ← id_mul, id_comp,
    splitTen_groupTen (fun _ => M) (Equiv.refl (I × C)) e (splitCoord e C)
      (Equiv.refl _) (Equiv.refl _) (by intros; rfl) (by intros; rfl)]

theorem wrap_unzip (Y Z : G.Ob) :
    unzipTen univ (fun _ : I => M.letter C Y) (fun _ => Z) ⊚ wrap M C I (Y * Z) =
      wrap M C I Y * (Z.word I).id ⊚
        M.withCoeff (I × C) (unzipTen univ (fun _ : I => Y) (fun _ => Z)) := by
  apply (show ((unzipTen univ (fun _ : I => M.word C) (fun _ => Y)) *
    (Z.word I).id).Iso by wt).mono.cancel (by wt) (by wt)
  unfold letter
  rwₒ [← comp_assoc, unzipTen_assoc, comp_assoc, unwrap,
    ← comp_assoc _ (wrap .. * _), ← comp_mul_comp, ← comp_mul_comp, unwrap]
  unfold wordGroup
  rwₒ [withCoeff, comp_id, comp_id, id_comp, mul_assoc, ← id_mul, ← comp_mul_comp,
    comp_id, id_comp]

end OAI.NumberTheory.BSD.RADCOM.C10.Pr
