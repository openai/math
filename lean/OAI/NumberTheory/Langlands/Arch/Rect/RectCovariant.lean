module

public import OAI.NumberTheory.Langlands.Arch.Rect.Rectangle
public import OAI.NumberTheory.Langlands.MGL.Binary
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import Mathlib.MeasureTheory.Group.Integral

/-!
# Rectangular kernel covariance

Unipotent transformation properties, without needing convergence yet.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra

section Frame

variable {K : Type} [CommRing K] {m : ℕ}

lemma frame_apply (i : Fin m) (j : Fin (m+1)) :
    frame m K i j = if i.castSucc = j then 1 else 0 :=
  Matrix.one_apply ..

lemma frame_mul {ι : Type*} (P : Matrix (Fin (m+1)) ι K) :
    frame m K * P = P.submatrix Fin.castSucc id := by
  ext
  simp [Matrix.mul_apply, frame_apply]

lemma frame_embed (h : MGL m K) :
    frame m K * (embedUL (Nat.le_succ m) h).val = h.val * frame m K := by
  rw [frame_mul]
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [embedUL_apply, Matrix.mul_apply, frame_apply]
  · simp [Matrix.mul_apply, frame_apply]

end Frame

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  [MeasurableSpace K] [BorelSpace K] {m : ℕ}
    (ψ : AddCharacter K) (Φ : 𝓢(Mat m K, ℂ)) (W : MGL m K → ℂ) (χ : LocalChar K)

lemma whit_A (h : MGL m K) : ψ.IsWhittaker (A ψ Φ h) := by
  intro u g
  unfold A
  rw [← integral_mul_right_eq_self (aFn ψ Φ h (u.1 * g)) u⁻¹,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have he : (v * u⁻¹).val.val * (u.val * g).val = v.val.val * g.val := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← Units.val_mul]
    rw [mul_assoc, inv_mul_cancel_left]
  simp only [aFn]
  rw [map_mul, map_inv, ψ.whit_inv u, inv_inv,
    Matrix.mul_assoc, he, ← Matrix.mul_assoc]
  ring

lemma A_unip (u : unip m K) (h : MGL m K) (g : MGL (m+1) K) :
    A ψ Φ (u.1 * h) g = ψ⁻¹.whit u * A ψ Φ h g := by
  let u' : unip (m+1) K := ⟨embedUL (Nat.le_succ m) u.1, (embedUL_mem_unip ..).mpr u.2⟩
  have hu : ψ⁻¹.whit u' = ψ⁻¹.whit u := by
    simp only [u', AddCharacter.whit_apply, simpleSum_embedUL]
  unfold A
  rw [← integral_mul_left_eq_self (aFn ψ Φ (u.1 * h) g) u', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have he : ((u.val * h)⁻¹).val * frame m K * (u' * v).val.val =
      (h⁻¹).val * frame m K * v.val.val := by
    rw [Subgroup.coe_mul, Units.val_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (frame m K)]
    dsimp only [u']
    rw [frame_embed, ← Matrix.mul_assoc _ u.val.val, ← Units.val_mul,
      mul_inv_rev, inv_mul_cancel_right]
  simp only [aFn]
  rw [he, map_mul, hu]
  ring

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] in
private lemma nu_unip (u : unip m K) (s : ℂ) : nu s u.1 = 1 := by
  have h : detNorm u.1 = 1 := by
    change uvol (det u.1) = _
    rw [det_of_mem_unip u.2, map_one]
  simp [nu_apply, h]

lemma dFn_unip (hW : ψ.IsWhittaker W) (g) (u : unip m K) (h : MGL m K) :
    dFn ψ Φ W χ g (u.1 * h) = dFn ψ Φ W χ g h := by
  unfold dFn
  rw [hW, map_mul det, det_of_mem_unip u.2, one_mul, map_mul (nu _), nu_unip, one_mul,
    A_unip, ψ.whit_inv]
  field_simp [ψ.whit_ne_zero]

lemma dFn_unip' (u : unip (m+1) K) (g) (h : MGL m K) :
    dFn ψ Φ W χ (u.1 * g) h = ψ.whit u * dFn ψ Φ W χ g h := by
  unfold dFn
  rw [map_mul det, det_of_mem_unip u.2, one_mul, map_mul (nu _), nu_unip, one_mul,
    whit_A]
  ring

lemma whit_D : ψ.IsWhittaker (D ψ Φ W χ) := by
  intro u g
  unfold D
  simp_rw [dFn_unip', integral_const_mul]

lemma dAbs_unip (u : unip (m+1) K) (g) : dAbs ψ Φ W χ (u.1 * g) = dAbs ψ Φ W χ g := by
  unfold dAbs
  simp_rw [dFn_unip', norm_mul, ψ.norm_whit, one_mul]

end OAI.NumberTheory.Langlands.Arch.Rect
