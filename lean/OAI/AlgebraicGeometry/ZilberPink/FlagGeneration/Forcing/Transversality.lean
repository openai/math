/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
Copyright (c) 2020 Kenji Nakagawa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenji Nakagawa, Anne Baanen, Filippo A. E. Nuccio
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Forcing.Horizontal
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality
import OAI.AlgebraicGeometry.ZilberPink.Period.LieAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-! # Transversality -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems.FormalFlags

open Period

variable {I J : Type}

section
variable {R : Type} [CommRing R] {F : ModuleFlag R I} {G : ModuleFlag R J}

lemma tensor_induction {i : ℤ} {w} (hw : w ∈ F.tensor G i)
    {p : (I × J → R) → Prop} (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (tensor : ∀ j k, j+k = i → ∀ x ∈ F j, ∀ y ∈ G k, p (vecTensor x y)) :
    p w := by
  let S : Submodule R (I × J → R) :=
    { carrier := {w | ∀ t : R, p (t • w)}
      zero_mem' := fun _ => by rw [smul_zero]; exact zero
      add_mem' := fun hx hy t => by rw [smul_add]; exact add _ _ (hx t) (hy t)
      smul_mem' := fun s _ hx t => by rw [← mul_smul]; exact hx _ }
  have incl : F.tensor G i ≤ S := convSub_le fun j k h =>
    Submodule.map₂_le.mpr fun x hx y hy t =>
      vecTensor_smul_left t x y ▸ tensor j k h _ ((F j).smul_mem t hx) _ hy
  simpa only [one_smul] using incl hw 1

end

variable {K : Type} [Field K] [CharZero K]
variable [Fintype I] [Fintype J]

variable {F : ModuleFlag K I} {G : ModuleFlag K J}
variable {A : Matrix I I K} {B : Matrix J J K} {D : Derivation ℚ K K}

lemma griff_cov_plus (hf : F.Griff (cov D A)) (hg : G.Griff (cov D B)) :
    (F.plus G).Griff (cov D (fromBlocks A 0 0 B)) := by
  apply hf.plus hg <;> intro v <;> funext i <;>
    simp [cov_apply, mulVec, dotProduct, Fintype.sum_sum_type]

lemma cov_dotProduct (D : Derivation ℚ K K) (A : Matrix I I K) (v w : I → K) :
    D (v ⬝ᵥ w) = cov D (-Aᵀ) v ⬝ᵥ w + v ⬝ᵥ cov D A w := by
  rw [cov_apply, cov_apply, add_dotProduct, dotProduct_add, dotProduct_mulVec,
      neg_mulVec, mulVec_transpose, neg_dotProduct, add_assoc, add_comm (-( _ ⬝ᵥ _)),
      add_neg_cancel_right]
  simp [dotProduct, D.leibniz, mul_comm, Finset.sum_add_distrib, add_comm]

lemma griff_cov_dual (anti : Antitone F) (hf : F.Griff (cov D A)) :
    (dualF F).Griff (cov D (-Aᵀ)) := by
  intro i v hv
  replace hv := mem_dotPerp.mp hv
  refine mem_dotPerp.mpr fun w hw => ?_
  have h := hf _ w hw
  rw [show 1 - (i - 1) - 1 = 1 - i by omega] at h
  rw [← add_zero (_ ⬝ᵥ _), ← hv _ h, ← cov_dotProduct,
      hv _ (anti (by omega) hw), map_zero, hv _ h]

section
variable [DecidableEq I] [DecidableEq J]

lemma cov_vecTensor (v : I → K) (w : J → K) :
    cov D (cross A B) (vecTensor v w) =
      vecTensor (cov D A v) w + vecTensor v (cov D B w) := by
  simp only [cov_apply, cross_eq, add_mulVec, kronecker_mulVec_vecTensor, one_mulVec]
  funext i
  simp [vecTensor_apply, D.leibniz]
  ring

lemma griff_cov_tensor (hf : F.Griff (cov D A)) (hg : G.Griff (cov D B)) :
    (F.tensor G).Griff (cov D (cross A B)) := by
  intro i w hw
  apply tensor_induction hw
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro j k e x hx y hy
    rw [cov_vecTensor]
    apply Submodule.add_mem
    · rw [show i-1 = (j-1) + k by omega]
      exact apply_mem_convSub _ (hf _ _ hx) hy
    · rw [show i-1 = j + (k-1) by omega]
      exact apply_mem_convSub _ hx (hg _ _ hy)

end
section

variable {FL : ModuleFlag K⸨X⸩ I} {G' : ModuleFlag K⸨X⸩ J}
  {a : Coeff K I} {b : Coeff K J} {d : Option (Derivation ℚ K K)}

lemma griff_l_plus (hf : FL.Griff (covL a d)) (hg : G'.Griff (covL b d)) :
    (FL.plus G').Griff (covL (cPlus a b) d) := by
  cases d with
  | none =>
    have e : (0 : Matrix (I ⊕ J) (I ⊕ J) K⸨X⸩) = fromBlocks 0 0 0 0 := by
      ext (_|_) (_|_) <;> simp
    rw [covL, e]
    exact griff_cov_plus hf hg
  | some D =>
    have e : castL (cPlus a b D) = fromBlocks (castL (a D)) 0 0 (castL (b D)) := by
      ext (_|_) (_|_) <;> simp [castL, cPlus]
    rw [covL, e]
    exact griff_cov_plus hf hg

lemma griff_l_dual (anti : Antitone FL) (hf : FL.Griff (covL a d)) :
    (dualF FL).Griff (covL (cDual a) d) := by
  cases d with
  | none =>
    simpa [covL] using griff_cov_dual anti (show FL.Griff (cov dsLaurent 0) from hf)
  | some D =>
    have e : castL (cDual a D) = -(castL (a D))ᵀ := by
      ext; simp [castL, cDual]
    rw [covL, e]
    exact griff_cov_dual anti hf

lemma griff_l_tensor [DecidableEq I] [DecidableEq J]
    (hf : FL.Griff (covL a d)) (hg : G'.Griff (covL b d)) :
    (FL.tensor G').Griff (covL (cTensor a b) d) := by
  cases d with
  | none =>
    have e : (0 : Matrix (I × J) (I × J) K⸨X⸩) = cross 0 0 := cross_zero.symm
    rw [covL, e]
    exact griff_cov_tensor hf hg
  | some D =>
    have e : castL (cTensor a b D) = cross (castL (a D)) (castL (b D)) := cross_map ..
    rw [covL, e]
    exact griff_cov_tensor hf hg

end
end OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
