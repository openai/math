module

public import OAI.NumberTheory.Langlands.AdeleBasic
public import OAI.Analysis.Langlands.PositiveReal
import OAI.NumberTheory.Langlands.RestrictedProduct.Tprod

/-!
# Idelic modulus

Definitions independent of the product formula. See later files for proofs of
`modulus_principal` and descent to the quotient (`IdeleClass.modulus_mk`).
-/

public section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

section localField

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

/-- Local modulus on units. -/
@[expose] def modulusUnits : Kˣ →ₜ* ℝ≥0ˣ where
  __ := Units.map (modulus K).toMonoidHom
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr
    ((continuous_modulus K).comp Units.continuous_val)

@[simp] theorem modulusUnits_val (x : Kˣ) : (modulusUnits K x).val = modulus K x := rfl

theorem modulusUnits_eq_one_iff (x : Kˣ) : modulusUnits K x = 1 ↔ ‖(x : K)‖ = 1 := by
  rw [Units.ext_iff, modulusUnits_val, ← NNReal.coe_inj, coe_modulus]
  exact pow_eq_one_iff_of_nonneg (norm_nonneg _) (absDegree_pos K).ne'

end localField

variable {K : Type} [Field K] [NumberField K]

theorem FinPlace.mem_ringUnits (v : FinPlace K) (x : v.Compˣ) :
    x ∈ v.toPlace.ringUnits ↔ ‖x.val‖ = 1 := by
  change (‖x.val‖ ≤ 1 ∧ ‖x⁻¹.val‖ ≤ 1) ↔ _
  rw [Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
  exact le_antisymm_iff.symm

theorem FinPlace.mem_ringUnits_iff_modulusUnits (v : FinPlace K) (x : v.Compˣ) :
    x ∈ v.toPlace.ringUnits ↔ modulusUnits _ x = 1 := by
  rw [modulusUnits_eq_one_iff, v.mem_ringUnits]

namespace Idele

theorem eventually_forall_modulusUnits :
    ∀ᶠ v : Place K in cofinite, ∀ y ∈ v.ringUnits, modulusUnits _ y = 1 :=
  Place.eventually_iff_finite.mpr (Eventually.of_forall fun v y =>
    (v.mem_ringUnits_iff_modulusUnits y).mp)

theorem eventually_modulusUnits (x : Idele K) : ∀ᶠ v in cofinite, modulusUnits _ (x v) = 1 := by
  filter_upwards [eventually_forall_modulusUnits, x.eventually] with _ h hx using h _ hx

theorem multipliable_modulusUnits (x : Idele K) : Multipliable (fun v => modulusUnits _ (x v)) :=
  multipliable_of_hasFiniteMulSupport x.eventually_modulusUnits

variable (K) in
/-- Idelic modulus. -/
def modulus : Idele K →ₜ* ℝ≥0ˣ where
  toFun x := ∏' v, modulusUnits _ (x v)
  map_one' := by simp
  map_mul' x y := by
    rw [← (multipliable_modulusUnits x).tprod_mul (multipliable_modulusUnits y)]
    simp
  continuous_toFun :=
    (RestrictedProduct.continuous_tprod Place.isOpen_ringUnits
      (fun v => (modulusUnits _).continuous) eventually_forall_modulusUnits).comp
      (equiv K).continuous

theorem modulus_apply (x : Idele K) : modulus K x = ∏' v, modulusUnits _ (x v) := by rfl

theorem hasProd_modulus (x : Idele K) : HasProd (fun v => modulusUnits _ (x v)) (modulus K x) :=
  (multipliable_modulusUnits x).hasProd

theorem hasProd_modulus_val (x : Idele K) :
    HasProd (fun v => Langlands.modulus _ (x v).val) (modulus K x).val :=
  (hasProd_modulus x).map (Units.coeHom _) Units.continuous_val

theorem modulus_val (x : Idele K) : (modulus K x).val = ∏' v, Langlands.modulus _ (x v).val :=
  (hasProd_modulus_val x).tprod_eq.symm

@[simp] theorem modulus_single (v : Place K) (x : v.Compˣ) :
    modulus K (single v x) = modulusUnits _ x := by
  rw [modulus_apply, tprod_eq_prod (s := {v})]
  · simp
  · intro w hw
    simp [show w ≠ v by simpa using hw]

variable (K)

/-- Norm-one ideles. -/
@[expose] def modOne : Subgroup (Idele K) := (modulus K).ker

theorem mem_modOne (x : Idele K) : x ∈ modOne K ↔ modulus K x = 1 := Iff.rfl

theorem isClosed_modOne : IsClosed (modOne K : Set (Idele K)) :=
  isClosed_singleton.preimage (modulus K).continuous

instance : LocallyCompactSpace (modOne K) :=
  (isClosed_modOne K).locallyCompactSpace

/-- Signed clock coordinate. -/
@[expose] def time : Idele K →ₜ* Multiplicative ℝ :=
  ContinuousMonoidHom.comp negLogEquiv (modulus K)

theorem time_apply (x : Idele K) : time K x = negLogEquiv (modulus K x) := rfl

theorem mem_modOne_iff_time (x : Idele K) : x ∈ modOne K ↔ time K x = 1 := by
  rw [time_apply, mem_modOne, ← map_one negLogEquiv, negLogEquiv.injective.eq_iff]

end Idele

namespace IdeleClass

variable (K)

open Classical in
/-- Idelic modulus on the class group. The conditional is discharged via
the product formula in a later file. -/
def modulus : IdeleClass K →ₜ* ℝ≥0ˣ :=
  if h : ∀ x, Idele.modulus K (Idele.principal K x) = 1 then lift (Idele.modulus K) h else 1

theorem modulus_eq_lift (h : ∀ x, Idele.modulus K (Idele.principal K x) = 1) :
    modulus K = lift (Idele.modulus K) h := by
  rw [modulus, dite_eq_left h]

/-- Norm-one idele classes. -/
@[expose] def modOne : Subgroup (IdeleClass K) := (modulus K).ker

theorem mem_modOne (x : IdeleClass K) : x ∈ modOne K ↔ modulus K x = 1 := Iff.rfl

theorem isClosed_modOne : IsClosed (modOne K : Set (IdeleClass K)) :=
  isClosed_singleton.preimage (modulus K).continuous

/-- Signed clock coordinate. -/
@[expose] def time : IdeleClass K →ₜ* Multiplicative ℝ :=
  ContinuousMonoidHom.comp negLogEquiv (modulus K)

theorem time_apply (x : IdeleClass K) : time K x = negLogEquiv (modulus K x) := rfl

theorem mem_modOne_iff_time (x : IdeleClass K) : x ∈ modOne K ↔ time K x = 1 := by
  rw [time_apply, mem_modOne, ← map_one negLogEquiv, negLogEquiv.injective.eq_iff]

end IdeleClass

end OAI.NumberTheory.Langlands
