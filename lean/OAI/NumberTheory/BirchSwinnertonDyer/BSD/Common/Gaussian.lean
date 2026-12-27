module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSectorDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import OAI.NumberTheory.BirchSwinnertonDyer.MulChar.Dirichlet
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# The Gaussian character
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open IntermediateField

/-- The field ℚ(i). -/
def gaussian : IntermediateField ℚ (AlgebraicClosure ℚ) := ℚ⟮iQbar⟯

theorem iQbar_ne_zero : iQbar ≠ 0 :=
  fun h ↦ Complex.I_ne_zero (by rw [← qbarComplex_iQbar, h, map_zero])

theorem iQbar_mem_gaussian : iQbar ∈ gaussian := mem_adjoin_simple_self _ _

theorem iQbar_isPrimitiveRoot : IsPrimitiveRoot iQbar 4 := by
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · norm_num [iQbar_sq]
  · change iQbar ^ (2 * 2) = 1
    rw [pow_mul, iQbar_sq]
    norm_num

instance : IsCyclotomicExtension {4} ℚ gaussian :=
  iQbar_isPrimitiveRoot.intermediateField_adjoin_isCyclotomicExtension _

theorem gaussian_finrank : Module.finrank ℚ gaussian = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) _ (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

instance : FiniteDimensional ℚ gaussian :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral iQbar)

instance : IsGalois ℚ gaussian := IsCyclotomicExtension.isGalois {4} _ _

instance : NumberField gaussian := {}

theorem mem_gaussSub (g : GalAbs ℚ) : g ∈ gaussSub ↔ g iQbar = iQbar := Iff.rfl

theorem gaussian_fixingSubgroup : gaussian.fixingSubgroup = gaussSub.toSubgroup := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h _ iQbar_mem_gaussian, fun (h : g iQbar = iQbar) x hx ↦ ?_⟩
  unfold gaussian at hx
  induction hx using adjoin_induction
  · rename_i y hy
    exact (show y = iQbar from hy) ▸ h
  · exact g.commutes _
  · rw [map_add]; congr 1
  · rw [map_inv₀]; congr 1
  · rw [map_mul]; congr 1

/-- The sign character for ℚ(i). -/
def gaussChar : GalAbs ℚ →* ℤˣ := ZMod.χ₄.geo.toHomUnits

theorem val_gaussChar (g : GalAbs ℚ) :
    (gaussChar g).val = ZMod.χ₄ (cycMod ℚ 4 g) := by
  have h : ∀ a : (ZMod 4)ˣ, a⁻¹ = a := by decide
  change ZMod.χ₄.geo g = _
  rw [MulChar.geo_apply, h]

theorem gal_iQbar (g : GalAbs ℚ) : g iQbar = (gaussChar g).val • iQbar := by
  rw [cycMod_spec g iQbar_isPrimitiveRoot.pow_eq_one, val_gaussChar]
  have h : ∀ a : (ZMod 4)ˣ, a.val = 1 ∨ a.val = 3 := by decide
  rcases h (cycMod ℚ 4 g) with h|h
  · simp [h, show (1 : ZMod 4).val = 1 from rfl]
  · rw [h]
    rw [show ZMod.χ₄ 3 = -1 from by decide]
    change iQbar ^ (2 + 1) = _
    rw [pow_succ, iQbar_sq, neg_one_mul, neg_one_smul]

theorem gal_iQbar_eq (g : GalAbs ℚ) (a : ℤˣ) :
    g iQbar = a.val • iQbar ↔ gaussChar g = a := by
  rw [gal_iQbar, zsmul_eq_mul, zsmul_eq_mul, mul_left_inj' iQbar_ne_zero, Int.cast_inj,
    Units.val_inj]

theorem gaussChar_eq_one (g : GalAbs ℚ) : gaussChar g = 1 ↔ g ∈ gaussSub := by
  rw [← gal_iQbar_eq, Units.val_one, one_smul, mem_gaussSub]

theorem gaussChar_ker : gaussChar.ker = gaussSub.toSubgroup :=
  Subgroup.ext gaussChar_eq_one

@[simp] theorem qbarConj_iQbar : qbarConj iQbar = -iQbar := qbarComplex.injective (by simp)

@[simp] theorem gaussChar_qbarConj : gaussChar qbarConj = -1 := by
  rw [← gal_iQbar_eq, qbarConj_iQbar]
  simp

theorem gaussChar_surjective : Function.Surjective gaussChar := by
  intro a
  rcases Int.units_eq_one_or a with rfl|rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨qbarConj, gaussChar_qbarConj⟩

theorem gaussChar_isLocallyConstant : IsLocallyConstant gaussChar := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro g
  have : IsOpen {h : GalAbs ℚ | h * g⁻¹ ∈ gaussSub} :=
    gaussSub.isOpen.preimage (continuous_id.mul continuous_const)
  simpa only [← gaussChar_eq_one, map_mul, map_inv, mul_inv_eq_one] using! this

theorem gaussChar_continuous : Continuous gaussChar := gaussChar_isLocallyConstant.continuous

instance : gaussSub.toSubgroup.Normal := gaussChar_ker ▸ gaussChar.normal_ker

theorem gaussSub_index : gaussSub.toSubgroup.index = 2 := by
  rw [← gaussChar_ker, Subgroup.index]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ gaussChar_surjective).toEquiv]
  rw [Nat.card_eq_fintype_card]
  decide

/-- Two-coset decomposition of the absolute Galois group. -/
theorem gaussSub_cases (g : GalAbs ℚ) : g ∈ gaussSub ∨ qbarConj * g ∈ gaussSub := by
  rw [← gaussChar_eq_one, ← gaussChar_eq_one, map_mul, gaussChar_qbarConj]
  rcases Int.units_eq_one_or (gaussChar g) with h|h <;> simp [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
