module

import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.BaseChange
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsCoefficients
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CoefficientsExtremeForm
public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LogTensorCompatibility

/-!
# Coefficient lattices of prescribed Hodge width
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

namespace CoefficientConstruction

open Tangent Coefficients LogLattice

variable {S : Hall}
  {k n : Type} [DecidableEq k] [Fintype k] [DecidableEq n] [Fintype n]
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Finite ι] {P : Plain E ι}

variable {D : MobiusBoundary P} (L : Coeff D.out.total.H n) (B : Bool → Coeff D.out.total.H (Fin 2))
  (K : SplitBundle P.A ι n) (R : Bool → SplitBundle P.A ι (Fin 2))

variable (r : ℕ)

def endRack := ((R false).sym r).tensor ((R true).sym r).dual

def wide (r : ℕ) : CoefficientLattice D.out (TensorIndex n r) :=
  ⟨warp L B r, K.tensor (endRack R r)⟩

namespace LatticeFactors
variable {L B K R} [Current] {V : Panel 2 S k} (w : LatticeFactors V D L B K R)
include w

lemma good_wide : (wide L B K R r).V.Good :=
  w.good.tensor (((w.goodB false).sym r).tensor ((w.goodB true).sym r).dual)

lemma wt_wide : (wide L B K R r).V.w = 0 := by
  simp [wide,warp,auxiliaryTensor,Coeff.tensor_w,Coeff.dual_w,Coeff.sym_w,w.wt,w.wtB]

lemma done_wide : Done D.out (wide L B K R r).V D.full.poly (wide L B K R r).K :=
  w.done_.tensor (((w.doneB false).sym (w.basis _) r).tensor
    (((w.doneB true).sym (w.basis _) r).dual (SplitBundle.sym_S_one _ (w.basis _))))

lemma card_wide (hr : 0 < r) : 2 ≤ Fintype.card (TensorIndex n r) := by
  have := w.inhabited
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  calc
    2 = 1 * (1 * 2) := by simp
    _ ≤ _ := Nat.mul_le_mul Fintype.card_pos (Nat.mul_le_mul (by omega) (by omega))

open Groups BinarySym

lemma basis_end : (endRack R r).S = 1 := by
  rw [endRack,SplitBundle.tensor_S,SplitBundle.sym_S_one _ (w.basis _),
    SplitBundle.dual_S_one (SplitBundle.sym_S_one _ (w.basis _))]
  exact map_one _

lemma δ_end : (endRack R r).δ (0,Fin.last r) = 4*r := by
  simp only [endRack,SplitBundle.tensor_δ,SplitBundle.dual_δ,SplitBundle.sym_δ,w.δ,Pi.neg_apply,grade_zero,grade_last]
  change r • (2:ℤ) + -(r • (-2:ℤ)) = _
  simp only [nsmul_eq_mul]
  ring

lemma grade_wide (i j k) :
    (wide L B K R r).V.grade (i,j,k) = L.grade i + (k.val : ℤ) - j.val := by
  simp [wide,warp,auxiliaryTensor,Coeff.tensor_grade,Coeff.dual_grade,Coeff.sym_grade,w.gradeB,
    BinarySym.grade]
  omega

open Polynomial

lemma column (i : n) (hr : ∀ j, Deg (K.S⁻¹.val j i) (K.δ j + 4*r))
    (x : TensorIndex n r) :
    Deg ((wide L B K R r).K.S⁻¹.val x (i,0,Fin.last r)) ((wide L B K R r).K.δ x) := by
  rcases x with ⟨j,p⟩
  simp only [wide,SplitBundle.tensor_S,SplitBundle.tensor_δ,w.basis_end,glTens_inv_val,kronecker_apply,
    inv_one,Units.val_one,one_apply]
  split
  · rename_i h
    rw [mul_one,h,w.δ_end]
    exact hr j
  · simp

lemma wide_extremeForm (b : ℤ) (hb : ∀ s, (V.fiber s).F b = ⊤) :
    ∃ a : ℕ, 0 < a ∧ ∀ m : ℕ, ∃ h : ℤ,
      (wide L B K R (m+a)).ExtremeForm h ∧ ∀ s, (V.fiber s).F (h+m) = ⊤ := by
  have := w.inhabited
  obtain ⟨i,hi⟩ := Finite.exists_max L.grade
  let f (j : n) := ((K.S⁻¹.val j i).natDegree : ℤ) - K.δ j
  obtain ⟨k,hk⟩ := Finite.exists_max f
  obtain ⟨a,ha⟩ := exists_nat_gt (max 0 (max (f k) (-b - L.grade i)))
  refine ⟨a, by omega, fun m => ?_⟩
  refine ⟨-(L.grade i + ((m+a : ℕ):ℤ)), ?_, fun s => ?_⟩
  · refine CoefficientLattice.extremeForm_of_column _ (w.good_wide _) (w.wt_wide _) _
      ?_ _ ?_ (w.column _ i fun j => ?_)
    · rintro ⟨j,x,y⟩
      rw [w.grade_wide]
      have := hi j
      omega
    · rw [w.grade_wide,Fin.val_last,Fin.val_zero,Int.ofNat_zero,sub_zero]
    · have h : f j ≤ (a : ℤ) := (hk j).trans (by omega)
      unfold f at h
      exact Deg.natural.mono (by omega)
  · exact top_unique ((hb s).ge.trans ((V.fiber s).opposed.antiF (by omega)))
