module

public import OAI.NumberTheory.Langlands.BZ.Parabolic
import OAI.NumberTheory.Langlands.ProductMap
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.SmRep.InductionTwist
import OAI.NumberTheory.Langlands.SmRep.TwistTensor

/-!
# Character twists, conjugation and central characters of products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Langlands

open Langlands.MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {a b n : ℕ}

open scoped ComplexConjugate

lemma conj_deltaHalf (m : MGL a K × MGL b K) :
    conj (deltaHalf m : ℂ) = (deltaHalf m : ℂ) := by
  simp [deltaHalf_apply, LocalChar.coe_normPow, ← Complex.exp_conj, map_ofNat]

lemma deltaHalf_scalar (u : Kˣ) :
    deltaHalf (scalar (Fin a) u, scalar (Fin b) u) = 1 := by
  rw [deltaHalf_apply]
  ext
  simp only [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow,
    Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, LocalChar.coe_normPow,
    ← Complex.exp_nat_mul, ← Complex.exp_add]
  ring_nf
  simp

variable (h : a + b = n)
local notation "M" => MGL a K × MGL b K
local notation "P" => Blocks.parabolic (Blocks.bin a b h) K

omit [LocalFld K] in
lemma scalar_eq_block₂ (u : Kˣ) :
    scalar (Fin n) u = block₂ a b h (scalar _ u, scalar _ u) := by
  rw [(Blocks.bin a b h).scalar_eq_block]
  unfold block₂
  change (Blocks.bin a b h).block _ = (Blocks.bin a b h).block _
  congr 1
  funext i
  cases i <;> rfl

omit [LocalFld K] in
lemma mul_block₂_inv_proj₂_mem (p : P) :
    p.val * (block₂ a b h (proj₂ a b h p))⁻¹ ∈ (Blocks.bin a b h).unipotent K := by
  let d : P := ⟨_, block₂_mem_parabolic h (proj₂ a b h p)⟩
  apply (mem_bin_unipotent_iff_proj₂ h (p * d⁻¹)).mpr
  simp [d]

omit [LocalFld K] in
lemma detChar_comp_parabolic (χ : LocalChar K) :
    (detChar χ).comp (P).subtypeₜ =
      ((detChar χ).comp (blockHom a b h)).comp (projHom a b h) := by
  ext p : 1
  apply mul_inv_eq_one.mp
  change detChar χ p.val * (detChar χ (block₂ a b h (proj₂ a b h p)))⁻¹ = 1
  rw [← map_inv, ← map_mul, detChar_apply,
    Blocks.det_of_mem_unipotent _ (mul_block₂_inv_proj₂_mem h p), map_one]

omit [LocalFld K] in
lemma detChar_comp_block (χ : LocalChar K) :
    (detChar χ).comp (blockHom a b h) =
      (detChar χ).comp (.fst ..) * (detChar χ).comp (.snd ..) := by
  ext m : 1
  change detChar χ (block₂ a b h m) = detChar χ m.1 * detChar χ m.2
  rw [detChar_apply, detChar_apply, detChar_apply, det_block₂, map_mul]

variable [IsUltrametricDist K]

lemma conjugate_inflate (σ : SmRep (M)) :
    (inflate h σ).conjugate = inflate h σ.conjugate := by
  change (σ.twist deltaHalf).conjugate.pull (projHom ..) = _
  rw [SmRep.conjugate_twist _ _ _ (fun m => (conj_deltaHalf m).symm)]
  rfl

lemma conjugate_ind (σ : SmRep (M)) :
    (ind _ _ h σ).conjugate.IsIso (ind _ _ h σ.conjugate) := by
  unfold ind
  rw [← conjugate_inflate]
  exact ⟨(SmRep.indConjugate ..).symm⟩

lemma twist_inflate (σ : SmRep (M)) (χ : LocalChar K) :
    (inflate h σ).twist ((detChar χ).comp (P).subtypeₜ) =
    inflate h (σ.twist ((detChar χ).comp (blockHom a b h))) := by
  unfold inflate
  rw [detChar_comp_parabolic, SmRep.twist_pull, SmRep.twist_twist, SmRep.twist_twist, mul_comm]

lemma twist_ind (σ : SmRep (M)) (χ : LocalChar K) :
    ((ind _ _ h σ).detTwist χ).IsIso
      (ind _ _ h (σ.twist ((detChar χ).comp (blockHom a b h)))) := by
  unfold ind
  rw [← twist_inflate]
  exact ⟨((inflate h σ).indTwist _ (detChar χ)).symm⟩

variable (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))

lemma conjugate_prodAt :
    (prodAt h π τ).conjugate.IsIso (prodAt h π.conjugate τ.conjugate) :=
  (conjugate_ind h (π.outer τ)).trans
    (SmRep.IsIso.bzInd h ⟨(π.conjugateOuter τ).symm⟩)

lemma twist_prodAt (χ : LocalChar K) :
    ((prodAt h π τ).detTwist χ).IsIso (prodAt h (π.detTwist χ) (τ.detTwist χ)) := by
  have ht := twist_ind h (π.outer τ) χ
  rw [detChar_comp_block, ← SmRep.outer_twist] at ht
  exact ht

variable {π τ}

open scoped TensorProduct

lemma HasCentral.prodAt {χ χ' : LocalChar K} (hp : HasCentral π χ) (ht : HasCentral τ χ') :
    HasCentral (prodAt h π τ) (χ * χ') := by
  intro u v
  have he (w : π.V ⊗[ℂ] τ.V) :
      TensorProduct.map (π.ρ (scalar _ u)) (τ.ρ (scalar _ u)) w =
        ((χ * χ') u : ℂ) • w := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      change _ = ((χ u : ℂ) * (χ' u : ℂ)) • _
      rw [TensorProduct.map_tmul, hp, ht, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, mul_smul]
    | add _ _ ih ih' => rw [map_add, ih, ih', smul_add]
  apply prodAt_ext
  intro g
  rw [prodEval_ρ, ← Matrix.GeneralLinearGroup.scalar_commute u g,
    scalar_eq_block₂ h, prodEval_block, deltaHalf_scalar, Units.val_one, one_smul,
    map_smul]
  exact he _

lemma hasCentral_induce (l : List (Irr K)) :
    HasCentral (induce l) (l.map Irr.central).prod := by
  induction l with
  | nil => exact hasCentral_trivial (n := 0)
  | cons x l ih =>
    rw [induce_cons, List.map_cons, List.prod_cons]
    exact x.hasCentral.prodAt rfl ih

end OAI.NumberTheory.Langlands.BZ
