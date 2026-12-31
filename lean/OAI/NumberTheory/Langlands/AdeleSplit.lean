module

public import OAI.NumberTheory.Langlands.AdeleModulus

/-!
# Archimedean splitting of the modulus

We normalize directly via the sum of absolute degrees over infinity (equal
to the degree of the number field; the equality is proved later).
-/

public section

noncomputable section

open NumberField
open scoped NNReal

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Idele

open Langlands

/-- Positive scalar idele at a single archimedean place. -/
def scalarAt (v : InfinitePlace K) : ℝ≥0ˣ →ₜ* v.Compˣ where
  __ := Units.map ((algebraMap ℝ v.Comp).comp (algebraMap ℝ≥0 ℝ)).toMonoidHom
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    ((isometry_algebraMap ℝ _).continuous.comp (NNReal.continuous_coe.comp Units.continuous_val))

@[simp] theorem scalarAt_val (v : InfinitePlace K) (x : ℝ≥0ˣ) :
    (scalarAt v x).val = algebraMap ℝ _ x := by rfl

variable (K)

/-- Positive scalar idele, trivial away from infinity. -/
def archScalar : ℝ≥0ˣ →ₜ* Idele K where
  toFun x := ∏ v : InfinitePlace K, single v.toPlace (scalarAt v x)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ (fun _ _ =>
    (single _).continuous.comp (scalarAt _).continuous)

theorem archScalar_apply (x : ℝ≥0ˣ) :
    archScalar K x = ∏ v : InfinitePlace K, single v.toPlace (scalarAt v x) := by rfl

@[simp] theorem archScalar_finite (x : ℝ≥0ˣ) (v : FinPlace K) :
    archScalar K x v.toPlace = 1 := by
  rw [archScalar_apply, ← eval_apply, map_prod]
  exact Finset.prod_eq_one (fun w _ => single_of_ne (by intro h; cases h) _)

@[simp] theorem archScalar_infinite (x : ℝ≥0ˣ) (v : InfinitePlace K) :
    archScalar K x v.toPlace = scalarAt v x := by
  rw [archScalar_apply, ← eval_apply, map_prod, Finset.prod_eq_single v]
  · exact single_same ..
  · exact fun w _ hw => single_of_ne (fun h => hw (Place.infinite.inj h.symm)) _
  · simp

variable {K} in
theorem modulusUnits_scalarAt (v : InfinitePlace K) (x : ℝ≥0ˣ) :
    modulusUnits v.Comp (scalarAt v x) = x ^ absDegree v.Comp := by
  apply Units.ext
  apply NNReal.eq
  rw [modulusUnits_val, coe_modulus, scalarAt_val, norm_algebraMap'', Real.norm_eq_abs,
    abs_of_pos x.coe_nnreal_pos, Units.val_pow_eq_pow_val, NNReal.coe_pow]

/-- Sum of absolute degrees at infinity. -/
@[expose] def archDegree : ℕ := ∑ v : InfinitePlace K, absDegree v.Comp

theorem archDegree_pos : 0 < archDegree K :=
  Finset.sum_pos (fun _ _ => absDegree_pos _) Finset.univ_nonempty

theorem modulus_archScalar' (x : ℝ≥0ˣ) :
    modulus K (archScalar K x) = x ^ archDegree K := by
  simp [archScalar_apply, modulusUnits_scalarAt, Finset.prod_pow_eq_pow_sum, archDegree]

/-- Canonical splitting by archimedean scalars. -/
def split : ℝ≥0ˣ →ₜ* Idele K :=
  (archScalar K).comp (rpowHom (archDegree K : ℝ)⁻¹)

theorem split_apply' (x : ℝ≥0ˣ) :
    split K x = archScalar K (rpowHom (archDegree K : ℝ)⁻¹ x) := by rfl

@[simp] theorem modulus_split (x : ℝ≥0ˣ) : modulus K (split K x) = x := by
  rw [split_apply', modulus_archScalar']
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, rpowHom_val, NNReal.rpow_inv_natCast_pow _ (archDegree_pos K).ne']

@[simp] theorem split_finite (x : ℝ≥0ˣ) (v : FinPlace K) :
    split K x v.toPlace = 1 := by
  rw [split_apply', archScalar_finite]

/-- Splitting of `time`. -/
@[expose] def sectionTime : Multiplicative ℝ →ₜ* Idele K :=
  (split K).comp negLogEquiv.symm

theorem sectionTime_apply (t : Multiplicative ℝ) :
    sectionTime K t = split K (negLogEquiv.symm t) := rfl

@[simp] theorem modulus_sectionTime (t : Multiplicative ℝ) :
    modulus K (sectionTime K t) = negLogEquiv.symm t := by
  rw [sectionTime_apply, modulus_split]

@[simp] theorem time_sectionTime (t : Multiplicative ℝ) :
    time K (sectionTime K t) = t := by
  rw [time_apply, modulus_sectionTime, negLogEquiv.apply_symm_apply]

end Idele

namespace IdeleClass

variable (K)

/-- Positive scalar class. -/
@[expose] def archScalar : ℝ≥0ˣ →ₜ* IdeleClass K :=
  (mk K).comp (Idele.archScalar K)

/-- Canonical splitting by archimedean scalars. -/
@[expose] def split : ℝ≥0ˣ →ₜ* IdeleClass K :=
  (mk K).comp (Idele.split K)

/-- Splitting of `time`. -/
@[expose] def sectionTime : Multiplicative ℝ →ₜ* IdeleClass K :=
  (mk K).comp (Idele.sectionTime K)

theorem sectionTime_apply (t : Multiplicative ℝ) :
    sectionTime K t = split K (negLogEquiv.symm t) := rfl

@[simp] theorem mk_archScalar (x : ℝ≥0ˣ) :
    mk K (Idele.archScalar K x) = archScalar K x := rfl

@[simp] theorem mk_split (x : ℝ≥0ˣ) :
    mk K (Idele.split K x) = split K x := rfl

@[simp] theorem mk_sectionTime (t : Multiplicative ℝ) :
    mk K (Idele.sectionTime K t) = sectionTime K t := rfl

end IdeleClass

end OAI.NumberTheory.Langlands
