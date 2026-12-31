module

public import OAI.NumberTheory.Langlands.BlochKato.Descent.Cloth
import OAI.NumberTheory.Langlands.CellFrame.FrameSpace

/-!
# Validity and metrics of the cloth of finite temperature lanes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato
namespace Descent.Cloth

open Analysis.Langlands

open Set Age

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable {E : Type} [CompleteLattice E]
  {ι : Type} {x : Cloth G E ι}

lemma span_width [Fintype ι] (x : Cloth G E ι) (i) :
    x.span i x.width = Stitch.turn (!i) x.stitches.cap := rfl

variable [Ranked E] [CutOK E]

lemma Valid.width_nonneg (h : x.Valid) (j) : 0 ≤ x.width j :=
  (h.lift j).1.trans (h.lift j).2

lemma Valid.compact (h : x.Valid) (j) : (x.age j).Compact := by
  obtain ⟨_, _, _, e⟩ := h.short j
  exact e.compact isCompact_Icc.isBounded

lemma Valid.pin (h : x.Valid) (j) : (x.pin j).Valid where
  nonneg := smul_nonneg (h.width_nonneg j) (h.nn j)
  compact := (h.compact j).smul _
  age_nonneg u := smul_nonneg (h.bound j u).1 (h.nn j)
  age_le u := smul_le_smul_of_nonneg_right (h.bound j u).2 (h.nn j)

lemma Valid.pin_mean (h : x.Valid) (one : rk (⊤ : E) = 1) (j) :
    (x.pin j).mean = x.lift j • x.age j := by
  change ∑ u, rk ((x.frame j).cell u) • (x.lift j - x.val j u) • x.age j = _
  have t := h.center j
  rw [temp, CellFrame.mean_point] at t
  simp only [smul_smul, ← Finset.sum_smul, mul_sub, Finset.sum_sub_distrib,
    t, sub_zero, ← Finset.sum_mul, CellFrame.sum_rk_cell, one, one_mul]

variable [Fintype ι]

lemma Valid.stitches (h : x.Valid) : x.stitches.Valid where
  pins := h.pin
  disjoint := by
    intro j k ne
    change x.width j • x.age j ⊓ x.width k • x.age k = 0
    refine le_antisymm ?_ (le_inf (smul_nonneg (h.width_nonneg _) (h.nn _))
      (smul_nonneg (h.width_nonneg _) (h.nn _)))
    apply Age.le_iff.mpr
    intro z
    have e := DFunLike.congr_fun (h.sep ne) z
    rw [Age.inf_apply, Age.zero_apply] at e
    rw [Age.inf_apply, Age.zero_apply, Age.smul_apply, Age.smul_apply]
    rcases min_choice (x.age j z) (x.age k z) with l|l
    · exact (min_le_left _ _).trans_eq (by rw [l.symm.trans e, mul_zero])
    · exact (min_le_right _ _).trans_eq (by rw [l.symm.trans e, mul_zero])

lemma Valid.stitches_mean (h : x.Valid) (one : rk (⊤ : E) = 1) :
    x.stitches.mean = ∑ j, x.lift j • x.age j :=
  Finset.sum_congr rfl (fun _ _ => h.pin_mean one _)

lemma Valid.span_lift (h : x.Valid) (one : rk (⊤ : E) = 1) (i) :
    x.span i x.lift = Stitch.turn (!i) x.stitches.mean := by
  rw [h.stitches_mean one]
  rfl

end Descent.Cloth

end OAI.NumberTheory.Langlands.BlochKato
