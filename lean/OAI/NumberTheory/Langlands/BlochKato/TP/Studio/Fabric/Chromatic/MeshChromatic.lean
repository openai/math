module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Chromatic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.MeshGuard

/-!
# Sharply paid splittings for Kummer mesh masks
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]
  {A : Fabric R (Paint K)} {i j : ℕ} {e : Seam K} {l h b : ℝ} {g : Pin}

theorem Chromatic.mesh (hc : A.Chromatic) (hd : DisplacementGuard A)
    (ne : i ≠ j) (he : e.Sash l h b) (F : GField) {r : ℕ} (hr : 0 < r) :
    ∃ g : Pin, 0 ≤ g ∧
      (∀ ⦃x : PinPoint⦄ ⦃v⦄, x.rational = .finite v → g x = meshFee F b r v.p) ∧
      A.Split (seam i j e) (fun σ => seam i j (e.piece F σ)) (tack K i g) := by
  obtain ⟨g,hg,hg',guard⟩ := hd.mesh F ne he hr
  have split := hc.split ne he F (maskCost_maskPin _ _ he.thick)
  refine ⟨g,hg,hg',split.sum,(tack_nonneg ..).mpr hg,
    fun σ => { split.one σ with guard := ?_ }⟩
  rw [← map_sub]
  exact guard σ

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
