module

public import Mathlib.Basic.ENNReal.Basic
import OAI.NumberTheory.Langlands.Serre.AbelBasic
public import OAI.CategoryTheory.Langlands.SeqA.SeqLimit
public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Dense epimorphism criterion at direct limits
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.SeqA

open scoped NumberTheory.Langlands.Ac

universe u

open scoped ENNReal
namespace ExactLimit

open NumberTheory.Langlands

variable {C : Ac} [Abel C] (L : ExactLimit C) {l : Length C ℝ≥0∞}

theorem zero_of_tiny (hl : l.Faithful) (X : SeqA C)
    (h : ∀ (i : ℕ) ε, 0 < ε → ∃ j, i ≤ j ∧ l (ev j X) < ε) :
    IsZeroA (L.F X) := by
  let f := L.unit X
  have : f = 0 := by
    refine shape.ext fun i => ?_
    have hle : l.rk ((ev i).map f) ≤ 0 := by
      by_contra! hf
      obtain ⟨j,hij,hj⟩ := h i _ hf
      apply not_le_of_gt hj
      calc
        _ = l.rk (tr X hij ≫ₐ (ev j).map f) := by erw [← natural,tr_const,Mor.seq_aid]
        _ ≤ _ := (l.rk_seq_le_right ..).trans (l.epic_le (Mor.factor_epic _))
    exact hl.rk_eq_zero.mp (hle.antisymm zero_le)
  change aid _ = _
  unfold f at this
  rw [← L.desc_unit,this]
  simp [desc]


theorem epic_of_dense (hl : l.Faithful) {X Y : SeqA C} (f : Mor X Y)
    (h : ∀ (i : ℕ) ε, 0 < ε → ∃ j, i ≤ j ∧ l ((ev j).map f).range.quot < ε) :
    (L.F.map f).Epic :=
  (Serre.map_epic L.exact _).mpr (L.zero_of_tiny hl _ fun i ε hε => by
    obtain ⟨j,hij,hj⟩ := h i ε hε
    have he := shape.eval_exact (C := C) j
    have e := (he.map_epic f.range.proj_epic).iso ((ev j).map f).range.proj_epic
      ((he.map_exact f.exact_range).range.symm.trans (Sb.ker_proj _).symm)
    exact ⟨j,hij,(l.iso e).trans_lt hj⟩)

end ExactLimit
end OAI.CategoryTheory.Langlands.SeqA
