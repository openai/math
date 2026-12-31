module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Tidy
import Mathlib.Tactic.LinearCombination

/-!
# Length continuity on filtered intersections

-/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X]
variable {ι : Type} {A : AddSubgroup X} {B : ι → AddSubgroup X}

theorem tidy_iInf {κ : Sort*} [Nonempty κ] {F : κ → AddSubgroup X}
    (h : ∀ i, E.Tidy (F i)) : E.Tidy (⨅ i, F i) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  exact (h i).of_le (iInf_le _ i) ((h i).stone.compact_iInf_add fun j => (h j).compact)

/-- Cost of imposing a filtered intersection. -/
theorem Tidy.loss_iInf_le (a : E.Tidy A) (hd : Directed (· ≥ ·) B)
    (h : ∀ i, E.Compact (B i : Set X)) {r : ℝ} (hr : 0 ≤ r)
    (hr' : ∀ i, E.loss A (B i) ≤ r) :
    E.loss A (⨅ i, B i) ≤ r := by
  have g : E.h (A : Set X) ((⨅ i, B i : AddSubgroup X) : Set X) ≤ ENNReal.ofReal r := by
    rw [AddSubgroup.coe_iInf, a.stone.h_iInter hd h]
    exact iSup_le fun i => (ENNReal.ofReal_toReal (a.h_finite (B i))).ge.trans
      (ENNReal.ofReal_le_ofReal (hr' i))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top g).trans (ENNReal.toReal_ofReal hr).le

variable [Nonempty ι]

theorem le_dime_iInf (h : ∀ i, E.Tidy (B i)) (hd : Directed (· ≥ ·) B)
    {r : ℝ} (hr : ∀ i, r ≤ E.dime (B i)) :
    r ≤ E.dime (⨅ i, B i) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have g : E.loss (B i) (⨅ j, B j) ≤ E.dime (B i) - r := by
    apply (h i).loss_iInf_le hd (fun j => (h j).compact) (sub_nonneg.mpr (hr i))
    intro j
    obtain ⟨k,hki,hkj⟩ := hd i j
    refine ((h i).loss_mono le_rfl hkj).trans ?_
    rw [(h i).dime_eq (h k) hki, add_sub_assoc]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (hr k))
  rw [(h i).dime_eq (tidy_iInf h) (iInf_le _ i)] at g
  linear_combination g

theorem exists_dime_lt (h : ∀ i, E.Tidy (B i)) (hd : Directed (· ≥ ·) B)
    {r : ℝ} (hr : E.dime (⨅ i, B i) < r) : ∃ i, E.dime (B i) < r := by
  by_contra! g
  exact hr.not_ge (le_dime_iInf h hd g)

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
