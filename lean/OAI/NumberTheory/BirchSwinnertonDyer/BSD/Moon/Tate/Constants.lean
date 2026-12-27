module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import Mathlib.FieldTheory.AlgebraicClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandGalois
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Nullstellensatz

/-!
# The field of constants (arithmetic scheme case)
-/

set_option autoImplicit false

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate

open IntermediateField

section

variable (R k : Type) [CommRing R] [Algebra.FiniteType ℤ R]
  [IsIntegrallyClosed R] [Field k] [Algebra R k] [IsFractionRing R k]

include R in
-- Relative algebraic closure of the prime field. It embeds into a finite
-- extension by evaluating at any maximal ideal on the generic fiber.
private theorem finite_constants (P : Type) [Field P] [Algebra P k]
    (hP : ∀ x : k, IsAlgebraic P x → ∃ a : P, a ≠ 0 ∧ IsIntegral ℤ (a • x)) :
    FiniteDimensional P (algebraicClosure P k) := by
  obtain ⟨t, ht, ht'⟩ := Subalgebra.fg_def.mp
    (show (⊤ : Subalgebra ℤ R).FG from Algebra.FiniteType.out)
  let S := Algebra.adjoin P (algebraMap R k '' t)
  have : Algebra.FiniteType P S :=
    S.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨_, ht.image _, rfl⟩)
  have h : (⊤ : Subalgebra ℤ R) ≤
      (S.restrictScalars ℤ).comap (IsScalarTower.toAlgHom ℤ R k) := by
    rw [← ht']
    exact Algebra.adjoin_le fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have h' : (algebraicClosure P k).toSubalgebra ≤ S := by
    intro x hx
    obtain ⟨a, ha, ha'⟩ := hP x (mem_algebraicClosure_iff.mp hx)
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (ha'.tower_top (A := R))
    rw [← inv_smul_smul₀ ha x, ← hr]
    exact S.smul_mem (h (x := r) trivial) _
  let i : algebraicClosure P k →ₐ[P] S := Subalgebra.inclusion h'
  exact finite_of_algHom_finiteType_of_isJacobsonRing i

include R in
theorem constants :
    ∃ (K : Type) (_ : Field K) (_ : Algebra K k),
      (Finite K ∨ NumberField K) ∧ algebraicClosure K k = ⊥ := by
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp|hz
  · let p := ringChar k
    have : Fact p.Prime := ⟨hp⟩
    let := (ZMod.castHom (dvd_refl p) k).toAlgebra
    have := finite_constants R k (ZMod p) (by
      intro x hx
      refine ⟨1, one_ne_zero, ?_⟩
      rw [one_smul]
      exact isIntegral_trans x hx.isIntegral)
    exact ⟨_, _, _, Or.inl (Module.finite_of_finite (ZMod p)),
      algebraicClosure.algebraicClosure_eq_bot (ZMod p) k⟩
  · have : CharP k 0 := hz ▸ (inferInstance : CharP k (ringChar k))
    have := CharP.charP_to_charZero k
    have := finite_constants R k ℚ (by
      intro x hx
      -- Clear denominators, cf. OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
      obtain ⟨n, hn, h⟩ :=
        ((IsFractionRing.isAlgebraic_iff ℤ ℚ k).mpr hx).exists_integral_multiple
      exact ⟨n, Int.cast_ne_zero.mpr hn, by simpa [Algebra.smul_def] using h⟩)
    exact ⟨_, _, _, Or.inr (NumberField.of_module_finite ℚ _),
      algebraicClosure.algebraicClosure_eq_bot ℚ k⟩

omit [Algebra.FiniteType ℤ R] in
theorem extend_constants {O : Type} [CommRing O] [Algebra.IsIntegral ℤ O] (j : O →+* k) :
    ∃ g : O →+* R, (algebraMap R k).comp g = j := by
  have h (x : O) : IsIntegral R (j x) :=
    IsIntegral.map_of_comp_eq (algebraMap ℤ R) j (Subsingleton.elim _ _)
      (Algebra.IsIntegral.isIntegral x)
  choose g hg using fun x => IsIntegrallyClosed.algebraMap_eq_of_integral (h x)
  have inj := IsFractionRing.injective R k
  exact ⟨{
    toFun := g
    map_add' := fun x y => inj (by rw [map_add, hg, hg, hg, map_add])
    map_mul' := fun x y => inj (by rw [map_mul, hg, hg, hg, map_mul])
    map_one' := inj (by rw [hg, map_one, map_one])
    map_zero' := inj (by rw [hg, map_zero, map_zero]) }, RingHom.ext hg⟩

end

variable {K k : Type} [Field K] [Field k] [Algebra K k] [PerfectField K]

private theorem fixed_sep (x : AlgebraicClosure k) (hs : IsSeparable k x)
    (h : ∀ σ : GalAbs k, σ x = x) :
    ∃ y : k, algebraMap k _ y = x := by
  let S := separableClosure k (AlgebraicClosure k)
  let z : S := ⟨_, mem_separableClosure_iff.mpr hs⟩
  have hz : ∀ τ : Gal(S/k), τ z = z := by
    intro τ
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure k) τ
    exact Subtype.ext ((σ.restrictNormal_commutes S z).trans (h σ))
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hz
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Restriction to constants is surjective, since they are relatively closed. -/
theorem surjective (h : algebraicClosure K k = ⊥)
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure k) :
    Function.Surjective (GalAbs.restrict i) := by
  have := compact_galois k (AlgebraicClosure k)
  let H : ClosedSubgroup (GalAbs K) :=
    ⟨(GalAbs.restrict i).range, (isCompact_range (GalAbs.restrict i).continuous).isClosed⟩
  have hbot : fixedField H.toSubgroup = ⊥ := by
    refine bot_unique fun x hx => ?_
    rw [mem_fixedField_iff] at hx
    have hs : IsSeparable K (i x) :=
      (Algebra.IsSeparable.isSeparable K x).map i i.injective
    obtain ⟨y, hy⟩ := fixed_sep (i x) (hs.tower_top k) fun σ => by
      rw [← GalAbs.restrict_apply, hx (GalAbs.restrict i σ) ⟨σ, rfl⟩]
    have : y ∈ (⊥ : IntermediateField K k) := by
      rw [← h, mem_algebraicClosure_iff,
        ← isAlgebraic_algebraMap_iff (algebraMap k (AlgebraicClosure k)).injective, hy]
      exact hs.isIntegral.isAlgebraic
    obtain ⟨z, rfl⟩ := mem_bot.mp this
    exact mem_bot.mpr ⟨z, i.injective (by
      change i _ = i x
      rw [i.commutes, IsScalarTower.algebraMap_apply K k]
      exact hy)⟩
  intro τ
  change τ ∈ H.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField H, hbot, fixingSubgroup_bot]
  trivial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
