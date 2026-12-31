module

public import OAI.Analysis.Langlands.Age.Tape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.Analysis.Langlands.Age.Note
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Recording spectral scores

The energy is purely atomic; construct a score using an ℓ²-direct sum.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Real ENNReal

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : UDual G → Measure ℝ}

/-- Atomicity. -/
structure PointMass (μ : UDual G → Measure ℝ) : Prop where
  finite (ρ : UDual G) (t) : mass μ ρ {t} ≠ ∞
  integral (ρ : UDual G) (f : ℝ → ℝ≥0∞) :
    ∫⁻ t, f t ∂mass μ ρ = ∑' t, mass μ ρ {t} * f t

section
open scoped Frobenius

theorem cost_twice (μ : UDual G → Measure ℝ) (f : Age G) :
    2 * cost μ f = ∑' ρ, ∫⁻ t, ‖f.sample ρ t‖ₑ ^ 2 ∂mass μ ρ := by
  rw [cost, _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.spectralEnergy_eq, ← mul_assoc, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  rw [mass, lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  have e : (ρ.dim : ℝ) / (2 * π) = 2 * (1/(4*π)) * (ρ.dim : ℝ) := by ring
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rfl

theorem PointMass.tsum (h : PointMass μ) (f : Age G) :
    (∑' i : UDual G × ℝ, ENNReal.ofReal (atom (mass μ) f i.1 i.2)) = 2 * cost μ f := by
  rw [ENNReal.tsum_prod', cost_twice]
  refine tsum_congr fun ρ => ?_
  rw [h.integral]
  refine tsum_congr fun t => ?_
  rw [atom, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
    ENNReal.ofReal_toReal (h.finite _ _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem PointMass.hasSum (h : PointMass μ) (f : Age G) (hf : cost μ f ≠ ∞) :
    HasSum (Function.uncurry (atom (mass μ) f)) (2 * (cost μ f).toReal) := by
  have hs := ENNReal.hasSum_toReal ((h.tsum f).trans_ne (ENNReal.mul_ne_top (by simp) hf))
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), h.tsum] at hs
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (atom_nonneg _ _ _ _)] using! hs

theorem Score.Hears.atoms {M : Score G} (h : M.Hears μ) (hp : PointMass μ) :
    M.Atoms (mass μ) := by
  intro f
  have s := hp.hasSum f (by rw [h f]; simp)
  rwa [← h.Q_eq, Q, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at s

end

private theorem score_of_series {ι : Type} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    (v : ∀ i, Age G →ₗ[ℝ] E i) (hm : Mild μ)
    (hv : ∀ f, HasSum (fun i => ‖v i f‖ ^ 2) (2 * (cost μ f).toReal)) :
    ∃ M : Score G, M.Hears μ ∧ DenseRange M.vec := by
  let L : Age G →ₗ[ℝ] lp E 2 :=
    { toFun := fun f => ⟨fun i => v i f, memℓp_gen (by simpa using (hv f).summable)⟩
      map_add' := fun _ _ => Subtype.ext (funext (fun i => map_add (v i) _ _))
      map_smul' := fun _ _ => Subtype.ext (funext (fun i => map_smul (v i) _ _)) }
  let U := L.range.topologicalClosure
  have : CompleteSpace U := L.range.isClosed_topologicalClosure.completeSpace_coe
  let M : Score G :=
    { Space := U
      vec := L.codRestrict U (fun f => L.range.le_topologicalClosure ⟨f,rfl⟩) }
  refine ⟨M, fun f => ?_, fun x => ?_⟩
  · have e : ‖M.vec f‖ ^ 2 = 2 * (cost μ f).toReal := by
      refine HasSum.unique ?_ (hv f)
      simpa using! lp.hasSum_norm (by norm_num) (L f)
    rw [Score.Q, e, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), ENNReal.ofReal_toReal (hm.finite f)]
  · change x ∈ closure (range (M.vec : Age G → U))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y,⟨f,rfl⟩,h⟩ := Metric.mem_closure_iff.mp
      (show (x : U).val ∈ closure (L.range : Set _) from x.prop) ε hε
    exact ⟨M.vec f, mem_range_self _, h⟩

open scoped Matrix.Norms.Frobenius

theorem Mild.exists_score (hm : Mild μ) (hp : PointMass μ) :
    ∃ M : Score G, M.Hears μ ∧ DenseRange M.vec := by
  let v (i : UDual G × ℝ) :=
    Real.sqrt ((mass μ i.1).real {i.2}) • sampleLinear i.1 i.2
  refine score_of_series v hm (fun f => ?_)
  have e (i) : ‖v i f‖ ^ 2 = (Function.uncurry (atom (mass μ) f)) i := by
    unfold v
    rw [LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt measureReal_nonneg]
    rfl
  simp_rw [e]
  exact hp.hasSum f (hm.finite f)

end OAI.Analysis.Langlands.Age
