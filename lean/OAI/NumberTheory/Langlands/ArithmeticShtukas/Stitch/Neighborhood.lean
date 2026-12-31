module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plaid.API
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Interior plaques give arbitrary local masks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

open MeasureTheory.Langlands

set_option autoImplicit false

open Filter Topology _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [IsTopologicalGroup G] [BorelSpace G]
  {μ : Measure G}

omit [IsTopologicalGroup G] [BorelSpace G] in
lemma jordan_pos [hμ : IsHaarMeasureForMapOrZero μ] {Ω : Jordan μ} {g : G} (h : (Ω:Set G) ∈ 𝓝 g) : 0 < μ.real Ω := by
  have := hμ.haar
  apply ENNReal.toReal_pos (μ.measure_pos_of_mem_nhds h).ne'
  exact ((measure_mono subset_closure).trans_lt Ω.property.compact.measure_lt_top).ne

variable [μ.IsHaarMeasure]

lemma local_mask {l : G → ℝ} (t : Plaid.Texture l μ)
    {g : G} {U : Set G} (h : U ∈ 𝓝 g) :
    ∃ Ω : Jordan μ, (Ω:Set G) ⊆ U ∧ 0 < μ.real Ω := by
  have h' : (g * ·) ⁻¹' U ∈ 𝓝 1 :=
    (continuous_const.mul continuous_id).continuousAt (by simpa)
  obtain ⟨A,-,n,sub,-⟩ := t.2 _ h'
  let e := Homeomorph.mulLeft g⁻¹
  let B := e ⁻¹' (A:Set G)
  have j : IsJordan μ B := by
    refine ⟨⟨A.property.measurableSet.preimage e.continuous.measurable,?_⟩,?_⟩
    · unfold B; rw [← e.preimage_frontier]
      exact (measure_preimage_mul μ g⁻¹ _).trans A.property.null
    · unfold B; rw [← e.preimage_closure]
      exact e.isCompact_preimage.mpr A.property.compact
  refine ⟨⟨B,j⟩,?_,jordan_pos (g := g) ?_⟩
  · intro x hx
    have := @sub (g⁻¹*x) hx
    simpa using this
  · apply e.continuous.continuousAt
    rwa [show e g = 1 from inv_mul_cancel g]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
