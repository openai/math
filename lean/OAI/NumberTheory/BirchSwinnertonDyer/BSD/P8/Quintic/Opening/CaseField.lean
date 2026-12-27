module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Quintic.Opening
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Field
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Conductor.Core

/-!
# Shared data: field conventions
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open CategoryTheory Common BSDSpec.Conductor
open BSDSpec.Quintic (Case base eleven two)

def χ : Character eleven 5 where
  hom := {
    toFun := fun u => .ofAdd (ind u)
    map_one' := rfl
    map_mul' := fun a b => ind_mul _ _ a.ne_zero b.ne_zero }
  onto j := ⟨Units.mk0 _ (digit_ne j.toAdd),ind_digit j.toAdd⟩
  even := rfl

lemma orient : χ two = 1 := rfl

/-! ## Returning to field and rotation -/

open IntermediateField

lemma base_eq : base = H := by
  let t : fullField eleven := ⟨_, mem_adjoin_simple_self ℚ (fullRoot eleven)⟩
  have et : (t : ℂ) = ξ := by
    rw [ξ_exp]
    change Complex.exp (_ / (↑(11:ℕ) : ℂ)) = _
    norm_num
  have b : beta 0 ∈ base := by
    let y := t + t⁻¹
    rw [beta_zero, ← et]
    change ((fullField eleven).val t + ((fullField eleven).val t)⁻¹) ∈ base
    rw [← map_inv₀, ← map_add]
    apply (mem_K_iff 5 y).mpr
    intro g hg
    let u := fullAction eleven g
    have r : ind u.val = 0 := by
      change u ∈ χ.hom.ker
      rw [χ.hom_ker]
      exact hg
    have e : ((g t : fullField eleven) : ℂ) = x (u.val) := by
      rw [fullAction_apply _ g]
      change (t:ℂ)^u.val.val = _
      rw [et,x_val]
      exact Subtype.ext (fullRoot_primitive eleven).pow_eq_one
    apply Subtype.ext
    unfold y
    rw [map_add,map_inv₀]
    change (g t : ℂ) + (g t : ℂ)⁻¹ = (t:ℂ) + (t:ℂ)⁻¹
    rw [e,et]
    rw [← beta_zero, ← r, beta_ind u.ne_zero, x.map_neg_eq_inv]
  exact (eq_of_le_of_finrank_le
    ((adjoin_simple_le_iff.mpr b) : H ≤ base)
    ((χ.K_finrank.trans finrank_H.symm).le)).symm

def labeling : Gal(H/ℚ) ≃* Multiplicative Five where
  toEquiv := rot.symm
  map_mul' σ τ := by
    obtain ⟨i,rfl⟩ := rot.surjective σ
    obtain ⟨j,rfl⟩ := rot.surjective τ
    change rot.symm _ = rot.symm _ + rot.symm _
    rw [show rot i * rot j = rot (i+j) from orbit.mul _ _]; simp

local notation "Ω" => AlgebraicClosure ℚ

private def Accurate {K : IntermediateField ℚ ℂ} (κ : Gal(K/ℚ) ≃* Multiplicative Five) :=
  ∀ (i : K →ₐ[ℚ] Ω) (g : GalAbs ℚ), ∀ x, g (i x) = i (κ.symm (χ.abs g) x)

private lemma unique (κ : Gal(H/ℚ) ≃* Multiplicative Five) (h : Accurate κ) :
    κ = labeling := by
  let i : H →ₐ[ℚ] Ω := IsAlgClosed.lift
  ext1 σ
  obtain ⟨g,hg⟩ := χ.abs_surjective (κ σ)
  have e : σ = labeling.symm (χ.abs g) := by
    change σ = rot (ind (cycMod ℚ 11 g))
    rw [← quotient_eq i g]
    ext1 x; apply i.injective
    change i (σ x) = i _
    rw [GalAbs.quotient_apply,h i g x,hg,MulEquiv.symm_apply_apply]
  exact hg.symm.trans (by rw [e,MulEquiv.apply_symm_apply])

/-- It suffices to prove such a property of base and χ.κ
for H and the labeling inverse to rot. -/
lemma return_to_H
    (goal : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K],
      (Gal(K/ℚ) ≃* Multiplicative Five) → Prop)
    (h : @goal H {} inferInstance labeling) :
    goal base χ.κ := by
  suffices aux : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
      (κ : Gal(K/ℚ) ≃* Multiplicative Five), K = H → Accurate κ → goal K κ from
    aux base χ.κ base_eq (fun i g => χ.κ_abs g i)
  rintro K _ _ κ rfl hk
  obtain rfl := unique κ hk
  exact h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
