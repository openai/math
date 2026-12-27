module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Potential
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Plots.PlotStrict

/-!
# Invariance via disk-growth realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSDSpec Laurent Filter Opposite
open scoped Topology ENNReal

namespace BSD.P4.Spec

open Ports

open MeasureTheory Depth P3 Vol Relative

variable (C : Context)

/-- Curvature recipe of `Plots` after translating our determinant.
Cf. `Relative.plots_potential`. -/
theorem plots_mask (i : Precision.Index)
    (Q : Paired.Pair (EntCat (Ban ℂ C.R.sat)) ℤ)
    (b : Q ⟶ Q) (hb : b ≫ b = b)
    (h : Fold.Strict Ban.rank (Q.mask b hb)) :
    Plots i b (promote (dock C) (Q.mask b hb)).potential := by
  rw [potential_eq C _ h, lanePivot]
  exact Plots.of_strict i hb h paceOne

variable (Q R : Pair (dock C))

theorem plots_id (i : Precision.Index) (h : Fold.Strict Ban.rank (recover Q)) :
    Plots i (𝟙 (recover Q)) Q.potential := by
  simpa only [Paired.Pair.mask_id] using!
    plots_mask C i (recover Q) (𝟙 _) (Category.id_comp _) (by rw [Paired.Pair.mask_id]; exact h)

theorem invariant (hQ : Fold.Strict Ban.rank (recover Q))
    (hR : Fold.Strict Ban.rank (recover R)) (hs : Similar Q R) :
    Q.potential =ᵐ[volume] R.potential ∧
      ∀ z, Q.regular z → R.regular z → Q.potential z = R.potential z := by
  have he : Q.potential =ᵐ[volume] R.potential := by
    let i : Precision.Index := default
    let e (D : Germ.Disk) (n : ℤ) :
        (diskH i D n).obj (recover Q) ≅ (diskH i D n).obj (recover R) :=
      (hs _ (diskRealization i D) (reading Q _) (reading R _) n).some
    exact ((plots_id C Q i hQ).of_iso e (by simp)).unique (plots_id C R i hR)
  refine ⟨he, fun z hz hz' => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    (near_iff.mp ((valid C _ hQ).precise z hz))
    (near_iff.mp ((valid C _ hR).precise z hz'))
    (he.filter_mono (Potential.ap_le_ae z))

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
