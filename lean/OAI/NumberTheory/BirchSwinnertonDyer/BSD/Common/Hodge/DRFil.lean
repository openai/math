module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Base

/-!
# More on the filtration of B_dR and the residue map
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable {p : Nat.Primes}

namespace BDR

lemma mul_t_mem_fil_iff (x : BDR p) (i j : ℤ) :
    x * t p ^ i ∈ fil p j ↔ x ∈ fil p (j-i) := by
  rw [mem_fil, mem_fil, zpow_sub₀ (t_ne_zero p), div_div_eq_mul_div]

lemma div_t_mem_fil_iff (x : BDR p) (i j : ℤ) :
    x / t p ^ i ∈ fil p j ↔ x ∈ fil p (j+i) := by
  rw [div_eq_mul_inv, ← zpow_neg, mul_t_mem_fil_iff, sub_neg_eq_add]

lemma mem_fil_one (x : BDRPlus p) :
    algebraMap _ (BDR p) x ∈ fil p 1 ↔ BDRPlus.θ x = 0 := by
  rw [← BDRPlus.mem_maximalIdeal_iff, ← BDRPlus.span_t, Ideal.mem_span_singleton]
  simpa only [Nat.cast_one, pow_one] using mem_fil_nat 1 x

private lemma exists_residue (p : Nat.Primes) :
    ∃ f : BDR p →ₗ[PadicAlgCl p] Cp p, ∀ x : BDRPlus p,
      f (algebraMap _ _ x) = BDRPlus.θ x := by
  let i := (IsScalarTower.toAlgHom (PadicAlgCl p) (BDRPlus p) (BDR p)).toLinearMap
  obtain ⟨l,hl⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (BDRPlus.inj p))
  exact ⟨BDRPlus.θ.toLinearMap.comp l, fun x => congrArg _ (LinearMap.congr_fun hl x)⟩

/-- Extend the residue on B_dR^+ (θ) arbitrarily by linearity. -/
def residue : BDR p →ₗ[PadicAlgCl p] Cp p :=
  (exists_residue p).choose

lemma residue_plus (x : BDRPlus p) :
    residue (algebraMap _ _ x) = BDRPlus.θ x :=
  (exists_residue p).choose_spec x

lemma residue_one (p : Nat.Primes) : residue (1 : BDR p) = 1 := by
  rw [← map_one (algebraMap (BDRPlus p) _), residue_plus, map_one]

lemma residue_algebraMap (x : PadicAlgCl p) :
    residue (algebraMap _ (BDR p) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (BDRPlus p), residue_plus, AlgHom.commutes]

variable {x y : BDR p} {i : ℤ}

lemma residue_mul (hx : x ∈ plus p) (hy : y ∈ plus p) :
    residue (x*y) = residue x * residue y := by
  obtain ⟨_,rfl⟩ := (mem_plus p x).mp hx
  obtain ⟨_,rfl⟩ := (mem_plus p y).mp hy
  rw [← map_mul, residue_plus, residue_plus, residue_plus, map_mul]

lemma residue_smul (g : Gp p) (hx : x ∈ plus p) :
    residue (g • x) = g • residue x := by
  obtain ⟨_,rfl⟩ := (mem_plus p x).mp hx
  rw [← BDRPlus.algebraMap_smul, residue_plus, residue_plus, BDRPlus.θ_smul]

lemma residue_eq_zero_iff (hx : x ∈ plus p) :
    residue x = 0 ↔ x ∈ fil p 1 := by
  obtain ⟨_,rfl⟩ := (mem_plus p x).mp hx
  rw [residue_plus, mem_fil_one]

lemma residue_eq_zero (hx : x ∈ fil p 1) : residue x = 0 :=
  (residue_eq_zero_iff ((mem_fil_zero _).mp (fil_anti p zero_le_one hx))).mpr hx

lemma residue_div_t_eq_zero_iff (hx : x ∈ fil p i) :
    residue (x / t p ^ i) = 0 ↔ x ∈ fil p (i+1) := by
  rw [residue_eq_zero_iff ((mem_fil _ _).mp hx), div_t_mem_fil_iff, add_comm]

lemma one_mem_fil_iff (p : Nat.Primes) (i : ℤ) :
    1 ∈ fil p i ↔ i ≤ 0 := by
  refine ⟨fun h => ?_, fun h => fil_anti p h ((mem_fil_zero _).mpr (plus p).one_mem)⟩
  by_contra! hi
  exact one_ne_zero ((residue_one p).symm.trans (residue_eq_zero (fil_anti p (by omega) h)))

lemma t_zpow_mem_fil_iff (p : Nat.Primes) (i j : ℤ) :
    t p ^ i ∈ fil p j ↔ j ≤ i := by
  rw [← one_mul (t p ^ i), mul_t_mem_fil_iff, one_mem_fil_iff, sub_nonpos]

lemma exists_fil_inv (x : BDR p) : ∃ i : ℤ, x ∈ fil p i ∧ x⁻¹ ∈ fil p (-i) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨i,u,rfl⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (BDRPlus.irreducible_t p) hx
  refine ⟨i, ?_, ?_⟩
  · rw [Units.smul_def, Algebra.smul_def, ← t, mul_t_mem_fil_iff, sub_self, mem_fil_zero]
    exact ⟨_,rfl⟩
  · rw [Units.smul_def, Algebra.smul_def, ← t, mul_inv, ← zpow_neg, mul_t_mem_fil_iff,
      sub_self, mem_fil_zero]
    exact ⟨↑(u⁻¹), by simp⟩

lemma exists_fil (x : BDR p) : ∃ i, x ∈ fil p i :=
  let ⟨i,hi,_⟩ := exists_fil_inv x; ⟨i,hi⟩

lemma exists_exact_fil (hx : x ≠ 0) : ∃ i, x ∈ fil p i ∧ x ∉ fil p (i+1) := by
  obtain ⟨i,hi,hi'⟩ := exists_fil_inv x
  refine ⟨i,hi,fun h => ?_⟩
  have he := mul_mem_fil h hi'
  rw [mul_inv_cancel₀ hx, one_mem_fil_iff] at he
  omega

lemma fil_sep (hx : ∀ i, x ∈ fil p i) : x = 0 := by
  by_contra hx'
  obtain ⟨i,_,h⟩ := exists_exact_fil hx'
  exact h (hx _)

lemma inv_mem_fil_of_not (hx : x ∉ fil p i) : x⁻¹ ∈ fil p (1-i) := by
  obtain ⟨j,hj,hj'⟩ := exists_fil_inv x
  have h : ¬i ≤ j := fun h => hx (fil_anti p h hj)
  exact fil_anti p (by omega) hj'

lemma algebraMap_mem_fil_iff (x : PadicAlgCl p) (i : ℤ) :
    algebraMap _ (BDR p) x ∈ fil p i ↔ i ≤ 0 ∨ x = 0 := by
  constructor
  · intro hx
    refine or_iff_not_imp_left.mpr fun hi => (algebraMap _ (Cp p)).injective ?_
    rw [← residue_algebraMap, map_zero]
    exact residue_eq_zero (fil_anti p (by omega) hx)
  · rintro (hi|rfl)
    · exact fil_anti p hi ((mem_fil_zero _).mpr ((plus p).algebraMap_mem x))
    · simp

end BDR

namespace Embedded
variable (E : Embedded p)

lemma residue_algebraMap (x : E) :
    BDR.residue (algebraMap _ (BDR p) x) = algebraMap _ _ x := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), BDR.residue_algebraMap,
      ← IsScalarTower.algebraMap_apply]

lemma algebraMap_mem_fil_iff (x : E) (i : ℤ) :
    algebraMap _ (BDR p) x ∈ BDR.fil p i ↔ i ≤ 0 ∨ x = 0 := by
  rw [IsScalarTower.algebraMap_apply _ (PadicAlgCl p), BDR.algebraMap_mem_fil_iff,
      map_eq_zero]

private lemma exists_constant :
    ∃ f : BDR p →ₗ[E] E, (∀ x, f (algebraMap _ _ x) = x) ∧ (∀ x ∈ BDR.fil p 1, f x = 0) := by
  obtain ⟨l,hl⟩ := (Algebra.linearMap E (Cp p)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap E (Cp p)).injective)
  refine ⟨l.comp (BDR.residue.restrictScalars E), fun x => ?_, fun x hx => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, residue_algebraMap]
    exact LinearMap.congr_fun hl x
  · rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, BDR.residue_eq_zero hx, map_zero]

/-- An auxiliary "constant term" extractor. Not required continuous. -/
def constant : BDR p →ₗ[E] E :=
  (exists_constant E).choose

lemma constant_algebraMap (x : E) : E.constant (algebraMap _ _ x) = x :=
  (exists_constant E).choose_spec.1 x

lemma constant_one : E.constant 1 = 1 := by simpa using E.constant_algebraMap 1

lemma constant_eq_zero {x : BDR p} (hx : x ∈ BDR.fil p 1) : E.constant x = 0 :=
  (exists_constant E).choose_spec.2 x hx

end Embedded
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
