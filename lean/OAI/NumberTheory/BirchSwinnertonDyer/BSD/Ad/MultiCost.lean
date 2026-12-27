module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.ShearCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Pad

/-!
# Round states and costs on multiple tensor products
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Matrix Matrix

namespace BSD.Ad

variable {ι κ υ α β : Type}

namespace Multi

lemma weave_cols (e : κ ⊕ υ ≃ ι) (f : Matrix β (ι × α) ℝ) :
    reindex (Equiv.refl _) (weave e α).symm f =
      fromCols (f.submatrix id (weave e α ∘ Sum.inl)) (f.submatrix id (weave e α ∘ Sum.inr)) :=
  Matrix.ext fun _ => Sum.rec (fun _ => rfl) (fun _ => rfl)

lemma weave_rows (e : κ ⊕ υ ≃ ι) (f : Matrix (ι × β) α ℝ) :
    reindex (weave e β).symm (Equiv.refl _) f =
      fromRows (f.submatrix (weave e β ∘ Sum.inl) id) (f.submatrix (weave e β ∘ Sum.inr) id) :=
  Matrix.ext (Sum.rec (fun _ _ => rfl) (fun _ _ => rfl))

end Multi

namespace World.Pad
open Multi

variable {S : World} {I : Span}
variable [n : Fintype ι] [d : DecidableEq ι]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]


@[simp] lemma round_multi (x : ι → S.Pad I α) :
    (multi x).Round ↔ ∀ i, (x i).Round := by
  classical
  induction ι, n using Dance.fintype_split generalizing d with
  | empty => exact ⟨fun _ i => isEmptyElim i, fun _ _ _ _ => Subsingleton.elim ..⟩
  | single => rw [multi_one, round_perm, Unique.forall_iff]
  | split _ _ _ e h k =>
    rw [multi_weave x e, round_perm, round_ten, h, k]
    conv_rhs => rw [← e.forall_congr_right, Sum.forall]

lemma shearCost_from_multi (x : ι → S.Pad I α) (y : S.Pad I β) (f : Matrix β (ι × α) ℝ) :
    (multi x).shearCost f y ≤ ∑ i, (x i).shearCost (f.submatrix id (Prod.mk i)) y := by
  classical
  induction ι, n using Dance.fintype_split generalizing d with
  | empty =>
    rw [Subsingleton.elim f 0]
    simp
  | single =>
    rw [← shearCost_perm _ _ (Equiv.uniqueProd ..) (Equiv.refl _), perm_refl, multi_unique,
      Fintype.sum_unique]
    exact le_rfl
  | split _ _ _ e h k =>
    rw [← shearCost_perm _ _ (weave e α).symm (Equiv.refl _), perm_refl, multi_split,
      weave_cols, ← e.sum_comp, Fintype.sum_sum_type]
    exact (shearCost_cols ..).trans (add_le_add (h ..) (k ..))

lemma shearCost_to_multi (x : S.Pad I α) (y : ι → S.Pad I β) (f : Matrix (ι × β) α ℝ) :
    x.shearCost f (multi y) ≤ ∑ i, x.shearCost (f.submatrix (Prod.mk i) id) (y i) := by
  classical
  induction ι, n using Dance.fintype_split generalizing d with
  | empty =>
    rw [Subsingleton.elim f 0]
    simp
  | single =>
    rw [← shearCost_perm _ _ (Equiv.refl _) (Equiv.uniqueProd ..), perm_refl, multi_unique,
      Fintype.sum_unique]
    exact le_rfl
  | split _ _ _ e h k =>
    rw [← shearCost_perm _ _ (Equiv.refl _) (weave e β).symm, perm_refl, multi_split,
      weave_rows, ← e.sum_comp, Fintype.sum_sum_type]
    exact (shearCost_rows ..).trans (add_le_add (h ..) (k ..))

lemma shearCost_multi [Fintype κ] [DecidableEq κ]
    (x : ι → S.Pad I α) (y : κ → S.Pad I β) (f : Matrix (κ × β) (ι × α) ℝ) :
    (multi x).shearCost f (multi y) ≤
      ∑ j, ∑ i, (x i).shearCost (f.submatrix (Prod.mk j) (Prod.mk i)) (y j) :=
  (shearCost_to_multi ..).trans (Finset.sum_le_sum fun _ _ => shearCost_from_multi ..)

lemma shearCost_multiBlock (x : ι → S.Pad I α) (y : ι → S.Pad I β)
    (f : ι → Matrix β α ℝ) :
    (multi x).shearCost (multiBlock f) (multi y) ^ 2 =
      ∑ i, (x i).shearCost (f i) (y i) ^ 2 := by
  classical
  induction ι, n using Dance.fintype_split generalizing d with
  | empty =>
    rw [Subsingleton.elim (multiBlock f) 0]
    simp
  | single =>
    rw [← shearCost_perm _ _ (Equiv.uniqueProd ..) (Equiv.uniqueProd ..),
      multi_unique, multi_unique, multiBlock_unique, Fintype.sum_unique]
  | split _ _ _ e h k =>
    rw [← shearCost_perm _ _ (weave e α).symm (weave e β).symm,
      multi_split, multi_split, multiBlock_weave, shearCost_block, h, k,
      ← e.sum_comp, Fintype.sum_sum_type]

end World.Pad
end BSD.Ad

end OAI.NumberTheory.BirchSwinnertonDyer
