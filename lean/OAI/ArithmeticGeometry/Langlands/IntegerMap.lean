module

public import OAI.NumberTheory.Langlands.UnitBall
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Mapping algebraic integers into a nonarchimedean field
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open NumberField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma norm_le_one_of_isIntegral {x : K} (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  let R : ValuationSubring K := NormedField.valuation.valuationSubring
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.tower_top (A := R))
  exact y.property

variable {F : Type*} [Field F]

lemma norm_integer_le_one (σ : F →+* K) (x : 𝓞 F) : ‖σ x‖ ≤ 1 :=
  norm_le_one_of_isIntegral (x.property.map σ.toIntAlgHom)

/-- Restrict an embedding to algebraic integers. -/
def integerMap (σ : F →+* K) : 𝓞 F →+* unitBall K :=
  (σ.comp (algebraMap (𝓞 F) F)).codRestrict (unitBall K) (norm_integer_le_one σ)

@[simp]
lemma integerMap_apply (σ : F →+* K) (x : 𝓞 F) : (integerMap σ x : K) = σ x := rfl

end OAI.ArithmeticGeometry.Langlands
