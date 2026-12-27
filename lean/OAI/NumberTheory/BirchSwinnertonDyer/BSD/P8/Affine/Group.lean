module

public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Coind
public import OAI.NumberTheory.BirchSwinnertonDyer.Representation.Perm
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Basic.Complex.Basic


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Representation Representation
open scoped RepNotation
open Multiplicative

variable (k : Type) [Field k]

/-- Multiplication by units. -/
def action : kˣ →* MulAut (Multiplicative k) where
  toFun d :=
    { toFun := fun x => ofAdd (d * x.toAdd)
      invFun := fun x => ofAdd (↑d⁻¹ * x.toAdd)
      left_inv := by intro x; simp
      right_inv := by intro x; simp
      map_mul' := by intros; simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' := by intro a b; ext x; simp [mul_assoc]

abbrev Γ := Multiplicative k ⋊[action k] kˣ

variable {k} {G : Type} [Group G] (e : G ≃* Γ k)

def translation : Multiplicative k →* G :=
  e.symm.toMonoidHom.comp SemidirectProduct.inl

def scaling : kˣ →* G :=
  e.symm.toMonoidHom.comp SemidirectProduct.inr

abbrev U : Subgroup G := (translation e).range
abbrev D : Subgroup G := (scaling e).range

lemma e_translation (x : Multiplicative k) : e (translation e x) = SemidirectProduct.inl x :=
  e.apply_symm_apply _

lemma e_scaling (d : kˣ) : e (scaling e d) = SemidirectProduct.inr d :=
  e.apply_symm_apply _

lemma factor (g : G) : translation e (e g).left * scaling e (e g).right = g := by
  apply e.injective
  rw [map_mul, e_translation, e_scaling, SemidirectProduct.inl_left_mul_inr_right]

lemma transversal : Common.IsTransversal (U e).subtype (scaling e) where
  cover g :=
    ⟨(translation e).rangeRestrict (e g).left, (e g).right, (factor e g).symm⟩
  disjoint := by
    rintro ⟨_, x, rfl⟩ a b (h : translation e x * _ = _)
    replace h := congrArg SemidirectProduct.right (congrArg e h)
    simpa [e_translation, e_scaling] using h

/-- Points on the affine line are cosets. -/
def point : k ≃ (G ⧸ D e) :=
  Equiv.ofBijective (fun x => QuotientGroup.mk (translation e (ofAdd x))) <| by
    constructor
    · intro x y h
      obtain ⟨d, hd⟩ := QuotientGroup.eq.mp h
      rw [← map_inv, ← map_mul] at hd
      replace hd := congrArg SemidirectProduct.left (congrArg e hd)
      apply ofAdd.injective
      simpa only [e_translation, e_scaling, SemidirectProduct.left_inr,
        SemidirectProduct.left_inl, inv_mul_eq_one] using hd.symm
    · intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      refine ⟨(e g).left.toAdd, ?_⟩
      change (QuotientGroup.mk (translation e (e g).left) : G ⧸ D e) = QuotientGroup.mk g
      nth_rw 2 [← factor e g]
      symm
      exact QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩

lemma translation_point (x y : k) :
    translation e (ofAdd x) • point e y = point e (x + y) :=
  congrArg QuotientGroup.mk ((map_mul (translation e) _ _).symm)

lemma scaling_point (d : kˣ) (y : k) :
    scaling e d • point e y = point e (d * y) := by
  have : scaling e d * translation e (ofAdd y) =
      translation e (ofAdd (d * y)) * scaling e d := by
    apply e.injective
    rw [map_mul, map_mul, e_translation, e_translation, e_scaling]
    apply SemidirectProduct.ext <;> simp
    rfl
  change QuotientGroup.mk (scaling e d * translation e (ofAdd y)) = _
  rw [this]
  exact QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩

section

variable (χ : U e →* ℂ)

private def ψ (x : k) : ℂ :=
  χ ((translation e).rangeRestrict (ofAdd x))

private lemma ψ_add (x y : k) : ψ e χ (x + y) = ψ e χ x * ψ e χ y := by
  simp [ψ]

private lemma ψ_zero : ψ e χ 0 = 1 := by simp [ψ]

local notation "X" => G ⧸ D e
local notation "ρ" => permFun ℂ G (G ⧸ D e) ℂ

private def ray (a : k) (x : X) : ℂ :=
  ψ e χ (a * -(point e).symm x)

private lemma ray_point (a y : k) :
    ray e χ a (point e y) = ψ e χ (a * -y) := by
  rw [ray, Equiv.symm_apply_apply]

variable [Fintype k]

private lemma ψ_cancel (h : χ ≠ 1) : ∑ x, ψ e χ x = 0 := by
  by_contra hsum
  apply h
  ext a
  obtain ⟨_, x, rfl⟩ := a
  apply mul_right_cancel₀ hsum
  change ψ e χ x.toAdd * _ = 1 * _
  rw [one_mul, Finset.mul_sum]
  simp_rw [← ψ_add]
  exact Equiv.sum_comp (Equiv.addLeft x.toAdd) (ψ e χ)

private def coeff (f : X → ℂ) (a : k) : ℂ :=
  ∑ y, ψ e χ (a * y) * f (point e y)

private lemma projection (f : X → ℂ) (a : k) :
    coeff e χ f a • ray e χ a =
      ∑ y, ψ e χ (a * y) • ρ ((translation e (ofAdd y))⁻¹) f := by
  funext x
  obtain ⟨z, rfl⟩ := (point e).surjective x
  rw [Pi.smul_apply, smul_eq_mul, ray_point, coeff, Finset.sum_mul,
    ← Equiv.sum_comp (Equiv.addRight z), Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.smul_apply, permFun_apply, inv_inv, translation_point, smul_eq_mul, mul_right_comm,
    ← ψ_add, ← mul_add, Equiv.coe_addRight, add_neg_cancel_right]

private lemma resolution (h : χ ≠ 1) (f : X → ℂ) :
    ∑ a, coeff e χ f a • ray e χ a = (Fintype.card k : ℂ) • f := by
  simp_rw [projection]
  rw [Finset.sum_comm, Finset.sum_eq_single (0 : k) _ (by simp)]
  · simp [ψ_zero, Nat.cast_smul_eq_nsmul]
  intro y _ hy
  have he : (∑ a, ψ e χ (a * y)) = 0 :=
    (Equiv.sum_comp (Equiv.mulRight₀ y hy) (ψ e χ)).trans (ψ_cancel e χ h)
  rw [← Finset.sum_smul, he, zero_smul]

private def moment :
    ((permFun ℂ G (G ⧸ D e) ℂ).pull (U e).subtype) →ᵣ line χ where
  toFun f := ∑ y, ψ e χ y * f (point e y)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum, mul_left_comm]
  isIntertwining' := by
    rintro ⟨_, z, rfl⟩
    apply LinearMap.ext
    intro f
    let x := z.toAdd
    change ∑ y, ψ e χ y * f ((translation e (ofAdd x))⁻¹ • point e y) =
      ψ e χ x * ∑ y, ψ e χ y * f (point e y)
    rw [← Equiv.sum_comp (Equiv.addLeft x), Finset.mul_sum]
    simp only [Equiv.coe_addLeft, ψ_add, ← translation_point, inv_smul_smul, mul_assoc]

variable [Fintype (G ⧸ D e)]

private def aug : permFun ℂ G (G ⧸ D e) ℂ →ᵣ trivial ℂ G ℂ where
  toFun f := ∑ x, f x
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]
  isIntertwining' g := LinearMap.ext fun f =>
    Equiv.sum_comp (MulAction.toPerm g⁻¹) f

private def both : permFun ℂ G (G ⧸ D e) ℂ →ᵣ
    (trivial ℂ G ℂ).prod (coind (U e).subtype (line χ)) :=
  (aug e).prod <| (coindReciprocity ..).symm (moment e χ)

private lemma zero_coeff (f : X → ℂ) : coeff e χ f 0 = aug e f := by
  simp only [coeff, zero_mul, ψ_zero, one_mul]
  exact (point e).sum_comp f

private lemma ray_zero_sum (h : χ ≠ 1) : aug e (ray e χ 1) = 0 := by
  change ∑ x, ray e χ 1 x = _
  rw [← (point e).sum_comp]
  simp only [ray_point, one_mul]
  exact (Equiv.sum_comp (Equiv.neg k) (ψ e χ)).trans (ψ_cancel e χ h)

omit [Fintype (G ⧸ D e)] in
private lemma ray_detected : moment e χ (ray e χ 1) ≠ 0 := by
  change (∑ y, ψ e χ y * ray e χ 1 (point e y)) ≠ 0
  simp [ray_point, ← ψ_add, ψ_zero]

/-- Irreducibility step: an invariant subspace meeting the augmentation
in a nonzero vector contains that whole representation. -/
private lemma irreducible (h : χ ≠ 1)
    (W : Submodule ℂ (X → ℂ)) (inv : ∀ g f, f ∈ W → ρ g f ∈ W)
    (f) (fw : f ∈ W) (hz : aug e f = 0) (hf : f ≠ 0)
    (v) (hv : aug e v = 0) : v ∈ W := by
  obtain ⟨a, ha⟩ : ∃ a, coeff e χ f a ≠ 0 := by
    by_contra! h'
    exact (smul_ne_zero (by simp : (Fintype.card k : ℂ) ≠ 0) hf)
      (by simpa [h'] using (resolution e χ h f).symm)
  have ne : a ≠ 0 := fun he => ha (by rw [he, zero_coeff, hz])
  have line : ray e χ a ∈ W := by
    apply W.smul_mem_iff ha |>.mp
    rw [projection]
    exact W.sum_mem fun _ _ => W.smul_mem _ (inv _ _ fw)
  apply W.smul_mem_iff (by simp : (Fintype.card k : ℂ) ≠ 0) |>.mp
  rw [← resolution e χ h]
  apply W.sum_mem
  intro b _
  by_cases z : b = 0
  · rw [z, zero_coeff, hv, zero_smul]
    exact W.zero_mem
  apply W.smul_mem
  let d := Units.mk0 (b / a) (div_ne_zero z ne)
  have de : a * (d : k) = b := mul_div_cancel₀ _ ne
  have : ρ ((scaling e d)⁻¹) (ray e χ a) = ray e χ b := by
    funext x
    obtain ⟨y, rfl⟩ := (point e).surjective x
    rw [permFun_apply, inv_inv, scaling_point, ray_point, ray_point, ← mul_neg, ← mul_assoc, de]
  rw [← this]
  exact inv _ _ line

private lemma injective_both (h : χ ≠ 1) :
    Function.Injective (both e χ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hz
  let W := LinearMap.ker (both e χ).toLinearMap
  have inv g v (hw : v ∈ W) : ρ g v ∈ W := by
    change both e χ v = 0 at hw
    change both e χ _ = 0
    rw [(both e χ).comm, hw, map_zero]
  have e0 : both e χ (ray e χ 1) = 0 :=
    irreducible e χ h W inv f hf (congrArg Prod.fst hf) hz _ (ray_zero_sum e χ h)
  have eq := congrFun (congrArg (fun x => x.2.val) e0) 1
  change moment e χ (ρ 1 (ray e χ 1)) = 0 at eq
  rw [map_one] at eq
  exact ray_detected e χ eq

private lemma bijective_both [Finite G] (h : χ ≠ 1) :
    Function.Bijective (both e χ) := by
  classical
  have hi := injective_both e χ h
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (both e χ).toLinearMap) ?_).mp hi⟩
  rw [Module.finrank_prod,
    ((transversal e).equiv (line χ) (U e).subtype_injective).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    ← Fintype.card_congr (point e), Module.finrank_self,
    Fintype.card_eq_card_units_add_one k, Nat.add_comm]

end

/-- Induced nontrivial character is the sum-zero representation:

there is an isomorphism `ℂ[G/D] ≃ ℂ ⊕ Ind_U χ` such that the projection to `ℂ`
is exactly the sum of coefficients. -/
theorem affine [Finite k] {χ : U e →* ℂ} (h : χ ≠ 1) :
    ∃ t : perm ℂ (D e) ≃ᵣ (trivial ℂ G ℂ).prod (coind (U e).subtype (line χ)),
      ∀ f, (t f).1 = ∑ᶠ x, f.coeff x := by
  have : Finite G :=
    Finite.of_equiv _ (e.toEquiv.trans SemidirectProduct.equivProd).symm
  let := Fintype.ofFinite k
  let := Fintype.ofFinite (G ⧸ D e)
  refine ⟨(permFunEquiv ..).symm.trans ((both e χ).ofBijective (bijective_both e χ h)), fun f => ?_⟩
  rw [finsum_eq_sum_of_fintype]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Affine
