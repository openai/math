module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinaryPairing
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedTensorFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import Mathlib.Algebra.Group.Pi.Units
import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockUnitaryFrames
import OAI.Analysis.GradedUnitaryMatrices

/-!
# Positivity for binary symmetric powers

Using/adapting PLift.Frames, FlagInterpolation tape test.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym

open OAI.NumberTheory.Transcendence Modularity.Pat
open Matrix

open OAI.NumberTheory.Transcendence.MumfordTate.Spec Groups
open OAI.NumberTheory.Transcendence.IteratedPeriods
open scoped ComplexConjugate

variable {m : ℕ}

lemma mass_mat_conjTranspose (A : DP.Mat ℂ) :
    (mass m * DP.mat m A)ᴴ = mass m * DP.mat m Aᴴ := by
  change ((mass m * DP.mat m A).map conj)ᵀ =
    mass m * DP.mat m (A.map conj)ᵀ
  rw [← mass_mat_map conj, mass_mat_transpose]

def pairing (m : ℕ) (B : Pairing (Fin 2)) : Pairing (Fin (m+1)) where
  L := m * B.L
  Q := mass m * DP.mat m B.Q
  herm := by rw [IsHermitian, mass_mat_conjTranspose, B.herm.eq]
  isUnit := (form m B.isUnit.unit).isUnit

lemma pairing_transform (B : Pairing (Fin 2)) (P : DP.Mat ℂ) :
    (DP.mat m P)ᴴ * (pairing m B).Q * DP.mat m P =
      mass m * DP.mat m (Pᴴ * B.Q * P) := by
  change ((DP.mat m P).map conj)ᵀ * (mass m * DP.mat m B.Q) * _ =
    mass m * DP.mat m ((P.map conj)ᵀ * B.Q * P)
  rw [← DP.mat_map, ← mul_assoc _ (mass _), transpose_mat_mass, DP.mat_mul, DP.mat_mul]
  simp only [mul_assoc]

section
variable {n : Type} [DecidableEq n] [Fintype n]

open PeriodBounds in
lemma framed_le_iff (P Q : GL n ℂ) (d e : n → ℤ) :
    push P.val (standardFiltration d) ≤ push Q.val (standardFiltration e) ↔ ShiftGE e d 0 (Q⁻¹ * P).val := by
  have shows (A : GL n ℂ) (r : n → ℤ) : FlagInterpolation.Shows (push A.val (standardFiltration r)) r A.val :=
    ⟨A.isUnit, rfl⟩
  rw [← FlagInterpolation.maps_one_iff, (shows P d).maps_iff (shows Q e), mul_one, Units.val_mul,
    GeneralLinearGroup.coe_inv]

private lemma framed_conj (P : GL n ℂ) (d : n → ℤ) :
    (fun r => conjSub (push P.val (standardFiltration d) r)) =
      push (GeneralLinearGroup.map conj P).val (standardFiltration d) := by
  ext r v
  obtain ⟨x,rfl⟩ := mat_surj (GeneralLinearGroup.map conj P).isUnit v
  have eq : star ((GeneralLinearGroup.map conj P).val *ᵥ x) = P.val *ᵥ star x := by
    have h : (GeneralLinearGroup.map conj P).val.map conj = P.val := by
      ext i j; exact star_star _
    rw [← h] -- RHS only
    exact funext (RingHom.map_mulVec conj _ _)
  rw [mem_conjSub, eq, mulVec_mem_push_iff P.isUnit, mulVec_mem_push_iff (Units.isUnit _)]
  simp [PolarizedFlagFrame.mem_standardFiltration]

end

lemma framed_mat_le {P Q : GL (Fin 2) ℂ} {d e : Fin 2 → ℤ}
    (h : push P.val (standardFiltration d) ≤ push Q.val (standardFiltration e)) :
    push (gl m P).val (standardFiltration (grade m d)) ≤ push (gl m Q).val (standardFiltration (grade m e)) := by
  rw [framed_le_iff] at h ⊢
  rw [← map_inv, ← map_mul, gl_val]
  simpa only [mul_zero] using mat_shift h

lemma framed_mat_eq {P Q : GL (Fin 2) ℂ} {d e : Fin 2 → ℤ}
    (h : push P.val (standardFiltration d) = push Q.val (standardFiltration e)) :
    push (gl m P).val (standardFiltration (grade m d)) = push (gl m Q).val (standardFiltration (grade m e)) :=
  (framed_mat_le h.le).antisymm (framed_mat_le h.ge)

lemma mat_standardPairingMatrix (d : Fin 2 → ℤ) :
    DP.mat m (standardPairingMatrix d) = standardPairingMatrix (grade m d) := by
  -- via gradeUnit
  have eq {n : Type} [DecidableEq n] [Fintype n] (e : n → ℤ) :
      standardPairingMatrix e = (gradeUnit e (-1 : ℂˣ)).val := by
    change diagonal _ = diagonal _
    simp
  rw [eq, ← gl_val, gl_gradeUnit, ← eq]

private def scale (m : ℕ) : DP.MatDP m ℂ :=
  diagonal (fun i => (Real.sqrt (multiplicity i) : ℂ)⁻¹)

private lemma scale_unit (m : ℕ) : IsUnit (scale m) :=
  isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => by
    have := multiplicity_pos i
    apply isUnit_iff_ne_zero.mpr
    exact inv_ne_zero (by
      exact_mod_cast (show 0 < Real.sqrt (multiplicity i) by positivity).ne'))

private lemma scale_push (P : DP.MatDP m ℂ) (d : Fin (m+1) → ℤ) :
    push (P * scale m) (standardFiltration d) = push P (standardFiltration d) := by
  rw [push_mul, OAI.NumberTheory.Transcendence.IteratedPeriods.push_standardFiltration_of_shiftGE (scale_unit _) (ShiftHomog.diagonal _ _).ge]

private lemma scale_diag (d : Fin (m+1) → ℤ) :
    (scale m)ᴴ * (mass m * standardPairingMatrix d) * scale m = standardPairingMatrix d := by
  simp only [scale, diagonal_conjTranspose, mass, standardPairingMatrix, diagonal_mul_diagonal]
  congr 1
  funext i
  have := multiplicity_pos i
  have e : (Real.sqrt (multiplicity i) : ℂ) ^ 2 = (multiplicity i : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ (multiplicity i : ℝ)))
  simp only [Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [show (multiplicity i : ℂ) = (Real.sqrt (multiplicity i) : ℂ)^2 from e.symm]
  have h : (Real.sqrt (multiplicity i) : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < Real.sqrt (multiplicity i) by positivity).ne'
  field_simp

lemma antipodal {w : ℤ} {d : Fin 2 → ℤ} {B : Pairing (Fin 2)} {P : GL (Fin 2) ℂ}
    (h : Antipodal B w (push P.val (standardFiltration d))) :
    Antipodal (pairing m B) (m*w) (push (gl m P).val (standardFiltration (grade m d))) := by
  obtain ⟨e,T,f⟩ := OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.of_positive h.1
  let S : GL (Fin 2) ℂ := f.isUnit.unit
  have frame : PolarizedFlagFrame (pairing m B) (push (gl m P).val (standardFiltration (grade m d)))
      (grade m e) ((gl m S).val * scale m) := {
    isUnit := (gl m S).isUnit.mul (scale_unit _)
    step i := by
      have s j := Finset.mem_Icc.mp (f.step (bits i j))
      refine Finset.mem_Icc.mpr ⟨?_,?_⟩
      · rw [grade_bits]
        simpa [pairing, Pairing.model] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (s j).1)
      · rw [grade_bits]
        simpa [pairing, Pairing.model] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (s j).2)
    push := by rw [scale_push, framed_mat_eq (P := S) (Q := P) f.push]
    diag := by
      rw [conjTranspose_mul, mul_assoc, mul_assoc, ← mul_assoc _ (pairing ..).Q,
        ← mul_assoc _ (gl m S).val, gl_val, pairing_transform]
      rw [show S.valᴴ * B.Q * S.val = standardPairingMatrix e from f.diag, mat_standardPairingMatrix]
      rw [← mul_assoc, scale_diag]
  }
  have a := (antipodal_iff_conjugateFiltration_eq f).mp h
  rw [framed_conj] at a
  refine (antipodal_iff_conjugateFiltration_eq frame).mpr ?_
  have eq : (fun i => (m:ℤ)*w - grade m e i) = grade m (fun i => w - e i) := by
    funext i
    rw [grade_bits (fun i => w - e i), Finset.sum_sub_distrib, grade_bits]
    simp
  rw [framed_conj, scale_push, eq, ← gl_map]
  exact framed_mat_eq a

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.BinarySym
