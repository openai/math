module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Filtration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut

/-!
# Slope measure restriction to upper and lower bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open SharedCat _root_.CategoryTheory CategoryTheory MeasureTheory Filter Set

variable {A : Arith} {X Y : A.C} {s t : ℝ}

lemma slopesLT_iff_ae [Bundle X] :
    SlopesLT X s ↔ ∀ᵐ x ∂sigma X, x < s := by
  rw [SlopesLT, geSub_eq_bot_iff, ← size_eq_zero, ← sigma_Ici, ae_iff]
  simp only [not_lt]
  exact measureReal_eq_zero_iff (measure_ne_top _ _)

lemma slopesGT_iff_ae :
    SlopesGT X s ↔ ∀ᵐ x ∂sigma X, s < x := by
  rw [SlopesGT, gtSub_eq_top_iff, ← size_eq_size_top, size_cut_top,
    eq_comm, ← sub_eq_zero, ← sigma_Iic, ae_iff]
  simp only [not_lt]
  exact measureReal_eq_zero_iff (measure_ne_top _ _)

lemma sigma_eq_of_H0_eq (h : ∀ b, H0 X b = H0 Y b) : sigma X = sigma Y := by
  refine sigma_eq_of_Ici X (fun s ↦ ?_)
  rw [sigma_Ici]
  have hx := deriv_right_H0 X (-s)
  simp_rw [h] at hx
  simpa only [neg_neg] using tendsto_nhds_unique (deriv_right_H0 Y (-s)) hx

lemma sigma_iso (e : X ≅ Y) : sigma X = sigma Y :=
  sigma_eq_of_H0_eq (H0_iso e)

lemma sigma_eq_of_H0_add {Z : A.C} (h : ∀ b, H0 X b = H0 Y b + H0 Z b) :
    sigma X = sigma Y + sigma Z := by
  refine sigma_eq_of_Ici X (fun s ↦ ?_)
  rw [measureReal_add_apply, sigma_Ici, sigma_Ici]
  have lim := (deriv_right_H0 Y (-s)).add (deriv_right_H0 Z (-s))
  suffices size (geCut X (- -s)) = size (geCut Y (- -s)) + size (geCut Z (- -s)) by
    rw [neg_neg] at this
    exact this.symm
  refine tendsto_nhds_unique (deriv_right_H0 X (-s)) (lim.congr (fun u ↦ ?_))
  simp only [h]
  ring

open CategoryTheory.Limits

lemma sigma_biprod (X Y : A.C) : sigma (X ⊞ Y) = sigma X + sigma Y :=
  sigma_eq_of_H0_add (H0_biprod X Y)

lemma Winning.sigma_add {S : Subobject X} (h : Winning S s) :
    sigma X = sigma (S : A.C) + sigma S.quot :=
  sigma_eq_of_H0_add h.H0_add

private lemma restrict_add {μ ν : Measure ℝ} {s : Set ℝ}
    (h : ∀ᵐ x ∂μ, x ∈ s) (k : ∀ᵐ x ∂ν, x ∉ s) :
    (μ + ν).restrict s = μ := by
  have : ν.restrict s = 0 := Measure.restrict_eq_zero.mpr (by simpa using ae_iff.mp k)
  rw [Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem h, this, add_zero]

lemma SlopesLT.ae (h : SlopesLT X s) :
    ∀ᵐ x ∂sigma X, x < s := by
  let := h.le.bundle
  exact slopesLT_iff_ae.mp h

lemma SlopesLE.ae (h : SlopesLE X s) :
    ∀ᵐ x ∂sigma X, x ≤ s := by
  let := h.bundle
  exact (slopesLE_iff_ae X s).mp h

lemma SlopesGE.ae (h : SlopesGE X s) :
    ∀ᵐ x ∂sigma X, s ≤ x := (slopesGE_iff_ae X s).mp h

lemma SlopesGT.ae (h : SlopesGT X s) :
    ∀ᵐ x ∂sigma X, s < x := slopesGT_iff_ae.mp h

lemma sigma_geSub (X : A.C) (s : ℝ) :
    sigma (geSub X s : A.C) = (sigma X).restrict (Ici s) := by
  rw [(winning_geSub X s).sigma_add]
  symm
  exact restrict_add (slopesGE_geSub X s).ae
    ((slopesLT_quot_geSub X s).ae.mono fun _ h ↦ h.not_ge)

lemma sigma_quot_geSub (X : A.C) (s : ℝ) :
    sigma (geSub X s).quot = (sigma X).restrict (Iio s) := by
  rw [(winning_geSub X s).sigma_add, add_comm]
  symm
  exact restrict_add (slopesLT_quot_geSub X s).ae
    ((slopesGE_geSub X s).ae.mono fun _ h ↦ h.not_gt)

lemma sigma_gtSub (X : A.C) (s : ℝ) :
    sigma (gtSub X s : A.C) = (sigma X).restrict (Ioi s) := by
  rw [(winning_gtSub X s).sigma_add]
  symm
  exact restrict_add (slopesGT_gtSub X s).ae
    ((slopesLE_quot_gtSub X s).ae.mono fun _ h ↦ h.not_gt)

lemma sigma_quot_gtSub (X : A.C) (s : ℝ) :
    sigma (gtSub X s).quot = (sigma X).restrict (Iic s) := by
  rw [(winning_gtSub X s).sigma_add, add_comm]
  symm
  exact restrict_add (slopesLE_quot_gtSub X s).ae
    ((slopesGT_gtSub X s).ae.mono fun _ h ↦ h.not_ge)

open CategoryTheory.MonoidalCategory
variable [TensorSlope A] [Bundle X] [Bundle Y]

lemma SlopesLT.tensor (hx : SlopesLT X s) (hy : SlopesLE Y t) :
    SlopesLT (X ⊗ Y) (s+t) := by
  rw [slopesLT_iff_ae, ae_sigma_tensor_iff X Y measurableSet_Iio]
  exact hx.ae.mono fun _ h ↦ hy.ae.mono fun _ k ↦ add_lt_add_of_lt_of_le h k

lemma SlopesLE.tensor_lt (hx : SlopesLE X s) (hy : SlopesLT Y t) :
    SlopesLT (X ⊗ Y) (s+t) := by
  rw [slopesLT_iff_ae, ae_sigma_tensor_iff X Y measurableSet_Iio]
  exact hx.ae.mono fun _ h ↦ hy.ae.mono fun _ k ↦ add_lt_add_of_le_of_lt h k

lemma SlopesGT.tensor (hx : SlopesGT X s) (hy : SlopesGE Y t) :
    SlopesGT (X ⊗ Y) (s+t) := by
  rw [slopesGT_iff_ae, ae_sigma_tensor_iff X Y measurableSet_Ioi]
  exact hx.ae.mono fun _ h ↦ hy.ae.mono fun _ k ↦ add_lt_add_of_lt_of_le h k

lemma SlopesGE.tensor_gt (hx : SlopesGE X s) (hy : SlopesGT Y t) :
    SlopesGT (X ⊗ Y) (s+t) := by
  rw [slopesGT_iff_ae, ae_sigma_tensor_iff X Y measurableSet_Ioi]
  exact hx.ae.mono fun _ h ↦ hy.ae.mono fun _ k ↦ add_lt_add_of_le_of_lt h k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
