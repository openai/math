module

public import OAI.NumberTheory.EffectiveVojta.Transfer.DensityBound
public import OAI.NumberTheory.EffectiveVojta.Transfer.ScaledValuations
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightSubfields
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Basic


/-!
# Arithmetic limit of an internal number field

Places in the many-sorted model give the points of the limiting
measure space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

open MeasureTheory

universe u

variable {C : Type u}
variable {M : ManySortedModel C} [M.Basic]
variable {N : Fam C} [∀ c, Field (N c)] [∀ c, NumberField (N c)] [M.NumberFieldTheory N]
variable {E : Type} [Field E]

/-- Limiting globally valued field data on an ordinary field `E` represented in an internal number field.

Spots of this globally valued field probe internal places, measuring local costs after
division by a density. Global costs are measured after division by `H`.
-/
structure Limit (H : M.R) (φ : E →+* M.ty N) where
  unlimited : Unlimited H
  V : Type
  [meas : MeasurableSpace V]
  G : OAI.NumberTheory.Vojta.Geometry.GloballyValuedField E V
  spot : V → M.Place N
  scl : M.Cost N
  scl_nonneg : 0 ≤ scl
  scl_pos (v) : 0 < scl (spot v)
  τ : V → ℝ
  τ_meas : Measurable τ
  τ_eq (v) : st ((spot v).logP / scl (spot v)) = τ v
  val (v) (x : E) :
    ReadAt (scl (spot v)) (M.logAbs (φ x) (spot v)) (Real.log (G.abs v x))
  trivial (x : E) (h : Little H (M.height (φ x))) (v) : G.abs v x ≤ 1
  ctrl (x : E) : Controlled scl (M.logAbs (φ x))
  integral {c} {g : V → ℝ} (hc : Controlled scl c)
    (hg : ∀ v, ReadAt (scl (spot v)) (c (spot v)) (g v)) :
    Integrable g G.μ ∧ ReadAt H (M.mean c) (∫ v, g v ∂G.μ)

attribute [instance] Limit.meas

namespace Limit

variable {H : M.R} {φ : E →+* M.ty N} (ℓ : Limit H φ)

abbrev scale (v : ℓ.V) : M.R := ℓ.scl (ℓ.spot v)

lemma τ_nonneg (v : ℓ.V) : 0 ≤ ℓ.τ v := by
  rw [← ℓ.τ_eq]
  exact st_nonneg (div_nonneg (ℓ.spot v).logP_nonneg (ℓ.scl_pos v).le)

lemma step (v : ℓ.V) (h : 0 < ℓ.τ v) :
    ReadAt (ℓ.scale v) (ℓ.spot v).logP (ℓ.τ v) := by
  refine ⟨ℓ.scl_pos v, (modest_iff_limited_div (ℓ.scl_pos v)).mpr ?_, ℓ.τ_eq v⟩
  exact limited_of_st_ne ((ℓ.τ_eq v).trans_ne h.ne')

lemma trivial_rat (v : ℓ.V) (q : ℚ) : ℓ.G.abs v (q : E) ≤ 1 := by
  let := φ.charZero
  apply ℓ.trivial
  rw [map_ratCast]
  exact SubfieldClass.ratCast_mem (M.smallField N ℓ.unlimited) q

lemma exists_read {c} (hc : Controlled ℓ.scl c) :
    ∃ g : ℓ.V → ℝ, ∀ v, ReadAt (ℓ.scale v) (c (ℓ.spot v)) (g v) := by
  refine ⟨_, fun v => ⟨ℓ.scl_pos v, ?_, rfl⟩⟩
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, ?_⟩
  have h := ManySortedModel.Cost.le_iff.mp hn (ℓ.spot v)
  rwa [ManySortedModel.Cost.abs_apply, ManySortedModel.Cost.nsmul_apply] at h

variable [M.NumberFieldTheory Fam.rat]

/-- Steps and the globally valued field log-Jacobian inequality over ℚ on a subfield
represented in the internal rationals. We require an auxiliary base
field of small height with the right genericity (preservation of
algebraic independence). -/
def Jac : Prop :=
  ∀ {L : Type} [Field L] [CharZero L] (σ : L →+* E) (ev : L →+* M.Q),
    (∀ x, φ (σ x) = M.ratHom N (ev x)) →
    ∀ {k : Type} [Field k] [CharZero k] [Algebra k L],
    (∀ x, ev (algebraMap k L x) ∈ M.smallField Fam.rat ℓ.unlimited) →
    (∀ {I : Type} (x : I → L), AlgebraicIndependent k x →
      AlgebraicIndependent (M.smallField Fam.rat ℓ.unlimited) (ev ∘ x)) →
    (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.restrict ℓ.G σ).Steps ℓ.τ ∧
    (OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.restrict ℓ.G σ).LogJac ℚ ℓ.τ

end Limit

variable (M N) [M.NumberFieldTheory Fam.rat]

def HasLimits : Prop :=
  ∀ {E : Type} [Field E] [Countable E] (H : M.R) (φ : E →+* M.ty N),
    Unlimited H → (∀ x, Modest H (M.height (φ x))) →
    ∃ ℓ : Limit H φ, ℓ.Jac

end OAI.NumberTheory.EffectiveVojta.Transfer
