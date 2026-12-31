module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MaskCost
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.SplitCore

/-!
# Color masks: from guards to paid splittings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]
  {A : Fabric R (Paint K)} {i j : ℕ} {e : Seam K} {l h b : ℝ} {g : Pin}


structure Chromatic (A : Fabric R (Paint K)) : Prop where
  tint {i j : ℕ} (ne : i ≠ j) {e : Seam K} {l h b : ℝ}
    (he : e.Sash l h b) (F : GField) (S : Set F.G) {g : Pin} (hg : MaskCost e F b g) :
    A.OneSplit (seam i j e) (seam i j (e.tint (F.rgb S))) (tack K i g)

theorem Chromatic.split (hc : A.Chromatic)
    (ne : i ≠ j) (he : e.Sash l h b) (F : GField) (hg : MaskCost e F b g) :
    A.Split (seam i j e) (fun σ => seam i j (e.piece F σ)) (tack K i g) where
  sum := by rw [← map_sum, Seam.sum_piece]
  nonneg_fee := (tack_nonneg ..).mpr hg.nonneg
  one σ := hc.tint ne he F {σ} hg

theorem chromatic (hc : MaskCostly A)
    (monic : ∀ {i j : ℕ}, i ≠ j → ∀ {e f : Seam K},
      0 ≤ e → 0 ≤ f → HasCompactSupport e → HasCompactSupport f →
      (∀ z, e z = 0 ∨ f z = 0) → A.Monic {seam i j e} (seam i j f)) :
    A.Chromatic := by
  constructor
  intro i j ne e l h b he F S g hg
  refine ⟨seam_nonneg (he.tint _).nonneg, seam_mono _ _ (Seam.tint_le _ he.nonneg), ?_, ?_⟩
  · rw [← map_sub, ← Seam.tint_compl]
    refine monic ne (he.tint _).nonneg (he.tint _).nonneg
      (he.tint _).compact (he.tint _).compact (fun z => ?_)
    rw [Seam.tint_apply, Seam.tint_apply]
    split
    · exact Or.inr (ite_eq_right (not_not.mpr ‹_›))
    · exact Or.inl rfl
  · rw [← map_sub, ← Seam.tint_compl]
    exact hc.guard ne he F S hg

theorem Chromatic.maskCostly (hc : A.Chromatic) : MaskCostly A := by
  constructor
  intro i j ne e l h b he F S g hg
  rw [Seam.tint_compl, map_sub]
  exact (hc.tint ne he F S hg).guard

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
