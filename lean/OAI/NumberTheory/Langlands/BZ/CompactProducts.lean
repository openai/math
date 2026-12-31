module

public import OAI.NumberTheory.Langlands.BZ.CompactModel
public import OAI.NumberTheory.Langlands.BZ.Lower
import OAI.NumberTheory.Langlands.SmRep.OuterAdmissible
import OAI.NumberTheory.Langlands.MGL.BinaryK

/-!
# Compact models for products

Spherical vector construction and twisting with fixed compact restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open MGL
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {a b n : ℕ} (h : a + b = n)

lemma swap₂_mem_maxK : swap₂ a b h ∈ maxK n K :=
  (maxK n K).mul_mem long_mem_maxK
    ((block₂_mem_maxK h _).mpr ⟨long_mem_maxK, long_mem_maxK⟩)

variable [IsUltrametricDist K]
  (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

lemma prodAt_ext_maxK {v w : prodAt h π τ}
    (he : ∀ k ∈ maxK n K, prodEval h π τ k v = prodEval h π τ k w) : v = w :=
  ind_ext_maxK h (π.outer τ) he

lemma lowerProdAt_ext_maxK {v w : lowerProdAt h π τ}
    (he : ∀ k ∈ maxK n K, lowerEval h π τ k v = lowerEval h π τ k w) : v = w := by
  apply prodAt_ext_maxK ((add_comm b a).trans h) τ π
  intro k hk
  have hk' := (maxK n K).mul_mem ((maxK n K).inv_mem (swap₂_mem_maxK h)) hk
  specialize he _ hk'
  rw [lowerEval_eq, lowerEval_eq, mul_inv_cancel_left] at he
  exact (TensorProduct.comm ℂ τ.V π.V).injective he

section Fixed

local notation "S₁" => SmRep.fixed π (maxK a K)
local notation "S₂" => SmRep.fixed τ (maxK b K)

/-- Form spherical vectors in a product. -/
@[no_expose]
def fixedProd :
    S₁ ⊗[ℂ] S₂ ≃ₗ[ℂ] (prodAt h π τ).fixed (maxK n K) :=
  (π.outerFixedEquiv τ (isCompact_maxK a K) (isCompact_maxK b K)).trans
    (fixedInd h (π.outer τ)).symm

lemma prodEval_fixedProd (x : S₁ ⊗[ℂ] S₂) {k : MGL n K} (hk : k ∈ maxK n K) :
    prodEval h π τ k (fixedProd h π τ x).val =
      TensorProduct.map (S₁).subtype (S₂).subtype x := by
  rw [prodEval_eq,
    (ind_mem_fixed_iff h (π.outer τ) _).mp (fixedProd h π τ x).property k hk,
    ← fixedInd_apply, fixedProd, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

lemma prodEval_fixedProd_tmul (x : S₁) (y : S₂) {k : MGL n K} (hk : k ∈ maxK n K) :
    prodEval h π τ k (fixedProd h π τ (x ⊗ₜ[ℂ] y)).val = x.val ⊗ₜ[ℂ] y.val := by
  rw [prodEval_fixedProd _ _ _ _ hk, TensorProduct.map_tmul]
  rfl

/-- Form spherical vectors in a lower product. -/
@[no_expose]
def fixedLower :
    S₁ ⊗[ℂ] S₂ ≃ₗ[ℂ] (lowerProdAt h π τ).fixed (maxK n K) :=
  (TensorProduct.comm ℂ S₁ S₂).trans (fixedProd ((add_comm b a).trans h) τ π)

lemma lowerEval_fixedLower (x : S₁ ⊗[ℂ] S₂) {k : MGL n K} (hk : k ∈ maxK n K) :
    lowerEval h π τ k (fixedLower h π τ x).val =
      TensorProduct.map (S₁).subtype (S₂).subtype x := by
  rw [lowerEval_eq, fixedLower, LinearEquiv.trans_apply,
    prodEval_fixedProd _ _ _ _ ((maxK n K).mul_mem (swap₂_mem_maxK h) hk)]
  induction x using TensorProduct.inductionOn with
  | tmul => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]

lemma lowerEval_fixedLower_tmul (x : S₁) (y : S₂)
    {k : MGL n K} (hk : k ∈ maxK n K) :
    lowerEval h π τ k (fixedLower h π τ (x ⊗ₜ[ℂ] y)).val = x.val ⊗ₜ[ℂ] y.val := by
  rw [lowerEval_fixedLower _ _ _ _ hk, TensorProduct.map_tmul]
  rfl

lemma exists_fixed_lower {x : π} {y : τ} (hx : x ∈ S₁) (hy : y ∈ S₂) :
    ∃ v ∈ (lowerProdAt h π τ).fixed (maxK n K),
      lowerEval h π τ 1 v = x ⊗ₜ[ℂ] y :=
  ⟨_, (fixedLower h π τ ((⟨x, hx⟩ : S₁) ⊗ₜ[ℂ] (⟨y, hy⟩ : S₂))).property,
    lowerEval_fixedLower_tmul _ _ _ _ _ (maxK n K).one_mem⟩

end Fixed

section Twist

lemma outer_detTwist_ρ (χ η : LocalChar K) (m : MGL a K × MGL b K)
    (x : π.V ⊗[ℂ] τ.V) :
    ((π.detTwist χ).outer (τ.detTwist η)).ρ m x =
      ((χ (det m.1) : ℂ) * (η (det m.2) : ℂ)) • (π.outer τ).ρ m x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ ih jh => rw [map_add, ih, jh, map_add, smul_add]
  | tmul x y =>
    rw [SmRep.outer_ρ_tmul, SmRep.outer_ρ_tmul, SmRep.detTwist_ρ, SmRep.detTwist_ρ,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, mul_smul]

variable (s t : ℂ)

local notation "σ" => SmRep.detTwist π (LocalChar.normPow K s)
local notation "υ" => SmRep.detTwist τ (LocalChar.normPow K t)

private lemma exists_compactTwist :
    ∃ e : (prodAt h π τ) ≃ₗ[ℂ] prodAt h σ υ,
      ∀ k ∈ maxK n K, ∀ v, prodEval h σ υ k (e v) = prodEval h π τ k v := by
  let e : (π.outer τ) ≃ₗ[ℂ] SmRep.outer σ υ := LinearEquiv.refl ℂ _
  apply ind_equiv_maxK h e
  intro m hm x
  change (π.outer τ).ρ m x = (SmRep.outer σ υ).ρ m x
  rw [outer_detTwist_ρ, normPow_det_maxK hm.1, normPow_det_maxK hm.2,
    Units.val_one, one_mul, one_smul]

/-- Extension with fixed compact restriction, when varying two unramified twists. -/
@[no_expose]
def compactTwist : (prodAt h π τ) ≃ₗ[ℂ] prodAt h σ υ :=
  (exists_compactTwist h π τ s t).choose

lemma prodEval_compactTwist {k : MGL n K} (hk : k ∈ maxK n K)
    (v : prodAt h π τ) :
    prodEval h σ υ k (compactTwist h π τ s t v) = prodEval h π τ k v :=
  (exists_compactTwist h π τ s t).choose_spec k hk v

lemma prodEval_compactTwist_symm {k : MGL n K} (hk : k ∈ maxK n K)
    (w : prodAt h σ υ) :
    prodEval h π τ k ((compactTwist h π τ s t).symm w) = prodEval h σ υ k w := by
  rw [← prodEval_compactTwist h π τ s t hk, LinearEquiv.apply_symm_apply]

lemma compactTwist_ρ {k : MGL n K} (hk : k ∈ maxK n K) (v : prodAt h π τ) :
    compactTwist h π τ s t ((prodAt h π τ).ρ k v) =
      (prodAt h σ υ).ρ k (compactTwist h π τ s t v) := by
  apply prodAt_ext_maxK
  intro l hl
  rw [prodEval_compactTwist _ _ _ _ _ hl, prodEval_ρ, prodEval_ρ,
    prodEval_compactTwist _ _ _ _ _ ((maxK n K).mul_mem hl hk)]

lemma prodEval_compactTwist_mul (p : (Blocks.bin a b h).parabolic K)
    {k : MGL n K} (hk : k ∈ maxK n K) (v : prodAt h π τ) :
    prodEval h σ υ (p.val * k) (compactTwist h π τ s t v) =
      ((LocalChar.normPow K s (det (proj₂ a b h p).1) : ℂ) *
       (LocalChar.normPow K t (det (proj₂ a b h p).2) : ℂ)) •
        prodEval h π τ (p.val * k) v := by
  rw [prodEval_mul, prodEval_compactTwist _ _ _ _ _ hk, prodEval_mul, outer_detTwist_ρ]
  exact smul_comm _ _ _

/-- Lower version. -/
@[no_expose]
def compactTwistLower : (lowerProdAt h π τ) ≃ₗ[ℂ] lowerProdAt h σ υ :=
  compactTwist ((add_comm b a).trans h) τ π t s

lemma lowerEval_compactTwistLower {k : MGL n K} (hk : k ∈ maxK n K)
    (v : lowerProdAt h π τ) :
    lowerEval h σ υ k (compactTwistLower h π τ s t v) = lowerEval h π τ k v := by
  rw [lowerEval_eq, lowerEval_eq, compactTwistLower,
    prodEval_compactTwist _ _ _ _ _ ((maxK n K).mul_mem (swap₂_mem_maxK h) hk)]
  rfl

lemma compactTwistLower_ρ {k : MGL n K} (hk : k ∈ maxK n K) (v : lowerProdAt h π τ) :
    compactTwistLower h π τ s t ((lowerProdAt h π τ).ρ k v) =
      (lowerProdAt h σ υ).ρ k (compactTwistLower h π τ s t v) :=
  compactTwist_ρ _ _ _ _ _ hk v

end Twist

end OAI.NumberTheory.Langlands.BZ
