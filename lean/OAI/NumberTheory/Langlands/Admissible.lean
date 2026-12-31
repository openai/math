module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.HilbRep.Proj
import OAI.NumberTheory.Langlands.IndSpec.Integral
import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable

/-!
# Admissibility for finite-dimensional inducing data

In particular the principal series is K-admissible. We prove this directly from
the compact-model properties. The isotypic projector on the dense section space
factors through finitely many moments.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory
open scoped Matrix

namespace IndSpec

open MeasureTheory.Langlands

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M]
  (s : IndSpec G P M) (τ : HilbRep M)
  [CompactSpace s.K] [MeasurableSpace s.K] [BorelSpace s.K] [IsTopologicalGroup G]
  (u : URep s.K)

local notation "Mat" => Matrix (Fin u.dim) (Fin u.dim) ℂ

private lemma mint (f : s.sections τ) (A : Mat) :
    Integrable (fun x : s.K => ((u.dim : ℂ) * ((u.ρ x)ᴴ * A).trace) • f.val x)
      (haarProb s.K) :=
  ((continuous_const.mul (u.continuous_ρ.matrix_conjTranspose.matrix_mul
    continuous_const).matrix_trace).smul (f.property.1.comp continuous_subtype_val))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def mv (f : s.sections τ) : Mat →ₗ[ℂ] τ where
  toFun A := ∫ x : s.K, ((u.dim : ℂ) * ((u.ρ x)ᴴ * A).trace) • f.val x ∂haarProb s.K
  map_add' A B := by
    simp only [Matrix.trace_add, mul_add, add_smul]
    exact integral_add (mint s τ u f A) (mint s τ u f B)
  map_smul' z A := by
    simp only [Matrix.trace_smul, mul_smul_comm, smul_assoc, integral_smul,
      RingHom.id_apply]

private def moments : s.sections τ →ₗ[ℂ] (Mat →ₗ[ℂ] τ) where
  toFun := mv s τ u
  map_add' f g := by
    refine LinearMap.ext fun A => ?_
    simp only [LinearMap.add_apply, mv, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
      Pi.add_apply, smul_add]
    exact integral_add (mint ..) (mint ..)
  map_smul' z f := by
    refine LinearMap.ext fun A => ?_
    simp only [LinearMap.smul_apply, mv, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_smul_of_tower, Pi.smul_apply, RingHom.id_apply, smul_comm _ z,
      integral_smul]

variable [s.CompactSound] [SecondCountableTopology s.K]

private lemma proj_zero (v : UDual s.K) (f : s.sections τ)
    (h : moments s τ v.urep f = 0) :
    ((s.ind τ).res s.K).proj v (s.encode τ f) = 0 := by
  rw [HilbRep.proj_apply]
  let ψ (x : s.K) := v.dim * (starRingEnd ℂ) (v.char x)
  change ∫ x : s.K, ψ x • (s.ind τ).ρ x (s.encode τ f) ∂haarProb s.K = 0
  have hc : Continuous ψ := continuous_const.mul v.urep.continuous_char.star
  suffices hs : ∀ k : s.K, (0 : s.sections τ).val k =
      ∫ x : s.K, ψ (k⁻¹ * x) • f.val x ∂haarProb s.K by
    rw [← s.encode_convolution τ hc f 0 hs, map_zero]
  intro k
  let A := (v.urep.ρ k⁻¹)ᴴ
  have he (x : s.K) : ψ (k⁻¹ * x) = v.dim * ((v.urep.ρ x)ᴴ * A).trace := by
    simp only [A, ← Matrix.conjTranspose_mul, ← map_mul, Matrix.trace_conjTranspose]
    rfl
  simp_rw [he]
  change 0 = moments s τ v.urep f A
  rw [h, LinearMap.zero_apply]

private lemma finite_range {V W E : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (j : V →ₗ[ℂ] E) (hj : DenseRange j) (m : V →ₗ[ℂ] W) (P : E →L[ℂ] E)
    (h : ∀ x, m x = 0 → P (j x) = 0) : FiniteDimensional ℂ P.range := by
  let Q := (LinearMap.ker m).liftQ (P.toLinearMap.comp j) h
  have := m.quotKerEquivRange.symm.finiteDimensional
  suffices hh : P.range ≤ Q.range by exact Submodule.finiteDimensional_of_le hh
  rintro _ ⟨x, rfl⟩
  induction x using hj.induction_on with
  | hp => exact Q.range.closed_of_finiteDimensional.preimage P.continuous
  | ih v => exact ⟨(LinearMap.ker m).mkQ v, rfl⟩

theorem admissible_aux [FiniteDimensional ℂ τ] :
    ((s.ind τ).res s.K).Admissible :=
  fun v => finite_range _ (s.compactModel τ).dense _ _ (s.proj_zero τ v)

end IndSpec

namespace IndSpec

variable {G P M : Type} [Group G] [Group P] [Group M]
  [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalGroup G]
  (s : IndSpec G P M) (τ : HilbRep M)
  [s.CompactSound] [SecondCountableTopology s.K]

public theorem admissible [FiniteDimensional ℂ τ] :
    ((s.ind τ).res s.K).Admissible := by
  let := borel s.K
  have : BorelSpace s.K := ⟨rfl⟩
  have := s.compact
  exact s.admissible_aux τ

end IndSpec

namespace Arch

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {n : ℕ} (χ : Fin n → LocalChar K)

public theorem principal_admissible [HasArchInd] :
    ((principal χ).res (MGL.maxK n K)).Admissible := by
  let s := Blocks.ones n
  have : FiniteDimensional ℂ (s.leviLine χ) := inferInstanceAs (FiniteDimensional ℂ ℂ)
  have : SecondCountableTopology (s.lowerSpec K).K :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact (s.lowerSpec K).admissible (s.leviLine χ)

end Arch

end OAI.NumberTheory.Langlands
