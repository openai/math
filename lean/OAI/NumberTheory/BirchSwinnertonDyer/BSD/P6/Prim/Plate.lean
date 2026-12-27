module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian

/-!
# An imaginary quadratic field
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open IntermediateField

abbrev Qa := AlgebraicClosure ℚ

/-- The field, specified by an oriented integral basis `1, gQa`. -/
class Plate where
  gQa : Qa
  gA : ℤ
  gB : ℤ
  gB_cases : gB = 0 ∨ gB = 1
  sq_gQa : gQa ^ 2 = gA + gB * gQa
  im_pos : 0 < (qbarComplex gQa).im
  rank : Module.finrank ℚ ℚ⟮gQa⟯ = 2
  order (x : Qa) (hx : x ∈ ℚ⟮gQa⟯) :
    IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * gQa

export Plate (gA gB gQa gB_cases sq_gQa)

variable [Plate]

def gField : IntermediateField ℚ Qa := ℚ⟮gQa⟯

theorem gQa_mem : gQa ∈ gField := mem_adjoin_simple_self _ _

theorem gField_finrank : Module.finrank ℚ gField = 2 := Plate.rank

def gRoot := qbarComplex gQa

theorem gRoot_im_pos : 0 < gRoot.im := Plate.im_pos

theorem sq_gRoot : gRoot ^ 2 = gA + gB * gRoot := by
  simpa [gRoot] using congrArg qbarComplex sq_gQa

theorem gRoot_re : gRoot.re = gB / 2 := by
  have h := congrArg Complex.im sq_gRoot
  simp [sq] at h
  apply mul_right_cancel₀ gRoot_im_pos.ne'
  linarith

scoped instance : Algebra.IsQuadraticExtension ℚ gField := ⟨gField_finrank⟩

scoped instance : IsGalois ℚ gField := by infer_instance

scoped instance : NumberField gField := {}

open scoped ComplexConjugate

@[simp] theorem qbarComplex_gQa : qbarComplex gQa = gRoot := rfl

theorem conj_gRoot : conj gRoot = gB - gRoot := by
  apply Complex.ext <;> simp [gRoot_re]; ring

theorem conj_gQa : qbarConj gQa = gB - gQa :=
  qbarComplex.injective (by simp [conj_gRoot])

def gSub : OpenSubgroup (GalAbs ℚ) :=
  ⟨MulAction.stabilizer (GalAbs ℚ) gQa, stabilizer_isOpen_of_isIntegral gQa⟩

theorem mem_gSub (g : GalAbs ℚ) : g ∈ gSub ↔ g gQa = gQa := Iff.rfl

theorem conj_not_mem : qbarConj ∉ gSub := by
  rw [mem_gSub]
  intro e
  have h := congrArg (fun x ↦ (qbarComplex x).im) e
  simp at h
  linarith [gRoot_im_pos]

theorem gal_gQa {g : GalAbs ℚ} (hg : g ∉ gSub) : g gQa = gB - gQa := by
  rw [mem_gSub] at hg
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hg)
  have h := congrArg g sq_gQa
  simp at h
  linear_combination h - sq_gQa

open Classical in
def gChar : GalAbs ℚ →* ℤˣ where
  toFun g := if g ∈ gSub then 1 else -1
  map_one' := _root_.ite_eq_left gSub.one_mem
  map_mul' g h := by
    by_cases hg : g ∈ gSub
    · simp [hg, show g * h ∈ gSub ↔ h ∈ gSub from gSub.mul_mem_cancel_left hg]
    by_cases hh : h ∈ gSub
    · simp [hg, hh, show g * h ∈ gSub ↔ g ∈ gSub from gSub.mul_mem_cancel_right hh]
    have : g * h ∈ gSub := by
      rw [mem_gSub]
      change g (h _) = _
      rw [gal_gQa hh, map_sub, map_intCast, gal_gQa hg, sub_sub_cancel]
    simp [hg, hh, this]

theorem gChar_eq_one (g : GalAbs ℚ) : gChar g = 1 ↔ g ∈ gSub := by
  simp [gChar, show (-1 : ℤˣ) ≠ 1 from by decide]

theorem gChar_eq_neg (g : GalAbs ℚ) : gChar g = -1 ↔ g ∉ gSub := by
  simp [gChar, show (1 : ℤˣ) ≠ -1 from by decide]

@[simp] theorem gChar_qbarConj : gChar qbarConj = -1 :=
  (gChar_eq_neg _).mpr conj_not_mem

-- Downstream identities follow the same arguments as [Gaussian](../../Common/Gaussian.lean).

theorem gField_fixingSubgroup : gField.fixingSubgroup = gSub.toSubgroup := by
  ext g
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h ↦ h _ gQa_mem, fun (h : g gQa = gQa) x hx ↦ ?_⟩
  unfold gField at hx
  induction hx using adjoin_induction
  · rename_i y hy
    exact (show y = gQa from hy) ▸ h
  · exact g.commutes _
  · rw [map_add]; congr 1
  · rw [map_inv₀]; congr 1
  · rw [map_mul]; congr 1

theorem gChar_ker : gChar.ker = gSub.toSubgroup :=
  Subgroup.ext gChar_eq_one

theorem gChar_surjective : Function.Surjective gChar := by
  intro a
  rcases Int.units_eq_one_or a with rfl|rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨qbarConj, gChar_qbarConj⟩

theorem gChar_isLocallyConstant : IsLocallyConstant gChar := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro g
  have : IsOpen {h : GalAbs ℚ | h * g⁻¹ ∈ gSub} :=
    gSub.isOpen.preimage (continuous_id.mul continuous_const)
  simpa only [← gChar_eq_one, map_mul, map_inv, mul_inv_eq_one] using! this

theorem gChar_continuous : Continuous gChar := gChar_isLocallyConstant.continuous

scoped instance : gSub.toSubgroup.Normal := gChar_ker ▸ gChar.normal_ker

theorem gSub_index : gSub.toSubgroup.index = 2 := by
  rw [← gChar_ker, Subgroup.index]
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ gChar_surjective).toEquiv]
  rw [Nat.card_eq_fintype_card]
  decide

/-- Two-coset decomposition of the absolute Galois group. -/
theorem gSub_cases (g : GalAbs ℚ) : g ∈ gSub ∨ qbarConj * g ∈ gSub := by
  rw [← gChar_eq_one, ← gChar_eq_one, map_mul, gChar_qbarConj]
  rcases Int.units_eq_one_or (gChar g) with h|h <;> simp [h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
