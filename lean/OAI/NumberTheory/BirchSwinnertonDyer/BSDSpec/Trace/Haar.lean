module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.HaarProb
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar probability; integration of characters

We work with weak continuity (of every algebraic matrix coefficient).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open MeasureTheory

section

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

instance : IsProbabilityMeasure (haarProb G) where
  measure_univ := Measure.haarMeasure_self (K₀ := ⊤)

instance : (haarProb G).IsHaarMeasure := by
  unfold haarProb; infer_instance

instance : (haarProb G).IsMulRightInvariant := by
  constructor
  intro g
  have : IsProbabilityMeasure ((haarProb G).map (· * g)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma eq_haarProb (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ = haarProb G := by
  have : μ.IsHaarMeasure := Measure.isHaarMeasure_of_isCompact_nonempty_interior
    μ Set.univ isCompact_univ (by simp) (by simp) (by simp)
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

instance : (haarProb G).IsInvInvariant := by
  constructor
  have : IsProbabilityMeasure (haarProb G).inv :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  exact eq_haarProb _ _

end

namespace Rho

variable {G : Type} [Group G] [TopologicalSpace G]
    (V : Rho G)

omit [TopologicalSpace G] in
private lemma trace_eq (b : Module.Basis (Fin V.dim) ℂ V) (f : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ _ f = ∑ i, b.coord i (f (b i)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp [LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- Continuity of the character from continuity of matrix coefficients. -/
theorem continuous_char_of_coeff
    (hc : ∀ (v : V) (e : Module.Dual ℂ V), Continuous (fun g => e (V.ρ g v))) :
    Continuous V.char := by
  show Continuous (fun g => LinearMap.trace ℂ _ (V.ρ g))
  simp_rw [trace_eq V (Module.finBasis ℂ V)]
  exact continuous_finsetSum _ fun i _ => hc _ _

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- Project to the invariants by Haar averaging. -/
theorem exists_haar_projector
    (hc : ∀ (v : V) (e : Module.Dual ℂ V), Continuous (fun g => e (V.ρ g v))) :
    ∃ P : V →ₗ[ℂ] V.ρ.invariants,
      P.comp V.ρ.invariants.subtype = LinearMap.id ∧
      ∀ (v : V) (e : Module.Dual ℂ V), (∫ g, e (V.ρ g v) ∂μ) = e (P v) := by
  have hi (v : V) (e : Module.Dual ℂ V) : Integrable (fun g => e (V.ρ g v)) μ :=
    (hc v e).integrable_of_hasCompactSupport (.of_compactSpace _)
  let P' : V →ₗ[ℂ] Module.Dual ℂ (Module.Dual ℂ V) := {
    toFun := fun v => {
      toFun := fun e => ∫ g, e (V.ρ g v) ∂μ
      map_add' := fun e e' => integral_add (hi v e) (hi v e')
      map_smul' := fun a e => by simp [integral_const_mul]
    }
    map_add' := by
      intro x y
      ext e
      simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
      exact integral_add (hi x e) (hi y e)
    map_smul' := by
      intro a x
      ext e
      simp [integral_const_mul]
  }
  let P := (Module.evalEquiv ℂ V).symm.toLinearMap.comp P'
  have hP (v : V) (e : Module.Dual ℂ V) : e (P v) = ∫ g, e (V.ρ g v) ∂μ :=
    DFunLike.congr_fun ((Module.evalEquiv ℂ V).apply_symm_apply (P' v)) e
  have hfix (v : V) : P v ∈ V.ρ.invariants := by
    intro g
    apply (Module.evalEquiv ℂ V).injective
    ext e
    change (e.comp (V.ρ g)) (P v) = e (P v)
    rw [hP, hP]
    simpa [map_mul, Module.End.mul_apply] using
      integral_mul_left_eq_self (μ := μ) (fun x => e (V.ρ x v)) g
  refine ⟨P.codRestrict _ hfix, ?_, fun v e => (hP v e).symm⟩
  ext v
  change P v = v
  apply (Module.evalEquiv ℂ V).injective
  ext e
  change e (P v) = e v
  simp [hP, (V.ρ.mem_invariants v).mp v.prop]

/-- Haar integral of the character. -/
theorem integral_char
    (hc : ∀ (v : V) (e : Module.Dual ℂ V), Continuous (fun g => e (V.ρ g v))) :
    (∫ g, V.char g ∂μ) = (V.invDim : ℂ) := by
  obtain ⟨P, hP, hp⟩ := V.exists_haar_projector μ hc
  calc
    _ = LinearMap.trace ℂ _ (V.ρ.invariants.subtype.comp P) := by
      change (∫ g, LinearMap.trace ℂ _ (V.ρ g) ∂μ) = _
      simp_rw [trace_eq V (Module.finBasis ℂ V)]
      rw [integral_finsetSum]
      · simp_rw [hp]
        rfl
      · exact fun i _ => (hc _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
    _ = _ := by rw [LinearMap.trace_comp_comm', hP, LinearMap.trace_id]; rfl

end Rho
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
