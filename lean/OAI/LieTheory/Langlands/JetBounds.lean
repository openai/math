module

public import OAI.LieTheory.Langlands.Jet
public import OAI.NumberTheory.Langlands.LieAlg.AdL
import OAI.NumberTheory.Langlands.CompactLieBasic

/-!
# Jet bounds under homomorphisms, translations and inversion
-/

@[expose] public section

noncomputable section

open scoped ContDiff
open Filter Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n m : WithTop ℕ∞}

open LieAlg

variable {f : H → E} {φ : G → H} {g : G} {i d : ℕ}

lemma leftJet_comp_exp (hf : IsC i f)
    (L : LieAlg G →L[ℝ] LieAlg H)
    (h : ∀ X, φ (g * exp X) = φ g * exp (L X)) :
    leftJet i (fun x => f (φ x)) g =
      (leftJet i f (φ g)).compContinuousLinearMap (fun _ => L) := by
  simpa only [leftJet, h, map_zero, Function.comp_def] using
    L.iteratedFDeriv_comp_right (hf (φ g)) 0 (le_refl (i : WithTop ℕ∞))

lemma norm_leftJet_comp_exp (hf : IsC i f)
    (L : LieAlg G →L[ℝ] LieAlg H)
    (h : ∀ X, φ (g * exp X) = φ g * exp (L X)) :
    ‖leftJet i (fun x => f (φ x)) g‖ ≤ ‖leftJet i f (φ g)‖ * ‖L‖ ^ i := by
  rw [leftJet_comp_exp hf L h]
  simpa using (leftJet i f (φ g)).norm_compContinuousLinearMap_le (fun _ => L)

lemma smoothNorm_comp_exp_le [IsMatrixLie H] (hf : IsC d f) (hs : HasCompactSupport f)
    (L : G → LieAlg G →L[ℝ] LieAlg H)
    (h : ∀ g X, φ (g * exp X) = φ g * exp (L g X))
    {C : ℝ} (hC : 1 ≤ C) (hb : ∀ g, φ g ∈ tsupport f → ‖L g‖ ≤ C) :
    smoothNorm d (fun x => f (φ x)) ≤ C ^ d * smoothNorm d f := by
  refine smoothNorm_le fun i hi g =>
    (norm_leftJet_comp_exp (hf.of_nat_le hi) _ (h g)).trans ?_
  rw [mul_comm (C ^ d)]
  by_cases hm : φ g ∈ tsupport f
  · refine mul_le_mul (norm_leftJet_le_smoothNorm hf hs hi _) ?_
      (by positivity) (smoothNorm_nonneg ..)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hb g hm) i).trans (pow_le_pow_right₀ hC hi)
  · rw [leftJet_eq_zero hm, norm_zero, zero_mul]
    exact mul_nonneg (smoothNorm_nonneg ..) (pow_nonneg (zero_le_one.trans hC) _)

variable [IsMatrixLie G] [IsMatrixLie H]

lemma leftJet_comp_hom (hf : IsC i f) (φ : G →ₜ* H) (g : G) :
    leftJet i (fun x => f (φ x)) g =
      (leftJet i f (φ g)).compContinuousLinearMap (fun _ => mapL φ) :=
  leftJet_comp_exp hf _ fun _ => by rw [map_mul, mapL_apply, exp_map]

lemma smoothNorm_comp_hom_le (hf : IsC d f) (hs : HasCompactSupport f) (φ : G →ₜ* H) :
    smoothNorm d (fun x => f (φ x)) ≤ max 1 ‖mapL φ‖ ^ d * smoothNorm d f :=
  smoothNorm_comp_exp_le hf hs (fun _ => mapL φ)
    (fun _ _ => by rw [map_mul, mapL_apply, exp_map])
    (le_max_left ..) (fun _ _ => le_max_right ..)

lemma leftJet_comp_mul_right (hf : IsC i f) (a g : H) :
    leftJet i (fun x => f (x * a)) g =
      (leftJet i f (g * a)).compContinuousLinearMap (fun _ => AdL a⁻¹) :=
  leftJet_comp_exp (φ := fun x => x * a) hf _ fun _ => by
    simp [AdL_apply, exp_Ad, mul_assoc]

lemma smoothNorm_comp_mul_right_le (hf : IsC d f) (hs : HasCompactSupport f) (a : H) :
    smoothNorm d (fun x => f (x * a)) ≤ max 1 ‖AdL a⁻¹‖ ^ d * smoothNorm d f :=
  smoothNorm_comp_exp_le (φ := fun x => x * a) hf hs (fun _ => AdL a⁻¹)
    (fun _ _ => by simp [AdL_apply, exp_Ad, mul_assoc])
    (le_max_left ..) (fun _ _ => le_max_right ..)

lemma leftJet_comp_inv (hf : IsC i f) (g : H) :
    leftJet i (fun x => f x⁻¹) g =
      (leftJet i f g⁻¹).compContinuousLinearMap (fun _ => -AdL g) :=
  leftJet_comp_exp (φ := fun x => x⁻¹) hf _ fun _ => by
    simp [AdL_apply, exp_neg, exp_Ad, mul_assoc]

variable (E) in
lemma smoothNorm_comp_inv_le (d : ℕ) {K : Set H} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : H → E, IsC d f → tsupport f ⊆ K →
      smoothNorm d (fun x => f x⁻¹) ≤ C * smoothNorm d f := by
  have hc : Continuous (fun x : H => ‖AdL x⁻¹‖) := (continuous_AdL.comp continuous_inv).norm
  obtain ⟨b,hb⟩ := (hK.image hc).bddAbove
  refine ⟨max 1 b ^ d, by positivity, fun f hf hs =>
    smoothNorm_comp_exp_le (φ := fun x => x⁻¹) hf
      (hK.of_isClosed_subset (isClosed_tsupport _) hs) (fun g => -AdL g)
      (fun _ _ => by simp [AdL_apply, exp_neg, exp_Ad, mul_assoc])
      (le_max_left ..) (fun g hg => ?_)⟩
  rw [norm_neg]
  refine le_trans (hb ?_) (le_max_right ..)
  exact ⟨g⁻¹, hs hg, by simp⟩

end OAI.LieTheory.Langlands
