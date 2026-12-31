module

public import OAI.NumberTheory.Langlands.ArchGL.BlockAPI
public import OAI.NumberTheory.Langlands.ContinuousRingEquiv.MatrixGroupContinuousRingEquiv
import OAI.NumberTheory.Langlands.ArchGL.Discrete.Shell.Estimate
import OAI.NumberTheory.Langlands.ArchGL.Split
import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.LocalFieldPolarCoordinates
import OAI.NumberTheory.Langlands.Decompose

/-!
# Archimedean block representations

Unitarity, irreducibility, and existence of a coefficient square-integrable on the
determinant-norm one subgroup.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands

open _root_.MeasureTheory
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

@[expose]
def toRealC (h : absDegree K = 1) : ContinuousRingEquiv K ℝ where
  toRingEquiv := toReal h
  continuous_toFun := (isometry_toReal h).continuous
  continuous_invFun := (isometry_realHom K).continuous

section

variable (h : absDegree K = 1) (k : ℕ)

lemma realDiscrete_unitary : (realDiscrete h (k+1)).Unitary :=
  fun g x => (Discrete.isDiscrete k).1 ((toRealC h).mgl g) x

lemma realDiscrete_irred : (realDiscrete h (k+1)).Irred := by
  obtain ⟨hne, hi⟩ := (Discrete.isDiscrete k).2.1
  refine ⟨hne, fun S hc hs => hi S hc ?_⟩
  intro g
  obtain ⟨g, rfl⟩ := (toRealC h).mgl.surjective g
  exact hs g

lemma realDiscrete_coeff :
    ∃ e : realDiscrete h (k+1), ‖e‖ = 1 ∧
      ∀ g, ⟪e, (realDiscrete h (k+1)).ρ g e⟫_ℂ = discreteCoeff (k+1) ((toRealC h).mgl g) := by
  obtain ⟨e, he⟩ := (Discrete.isDiscrete k).2.2
  refine ⟨e, ?_, fun g => congrFun he _⟩
  have h1 := congrFun he 1
  dsimp only at h1
  rw [HilbRep.ρ_one, Discrete.discreteCoeff_one, inner_self_eq_norm_sq_to_K] at h1
  exact (sq_eq_sq₀ (norm_nonneg e) zero_le_one).mp (by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, one_pow, Complex.ofReal_one]
    exact h1)

lemma detNorm_toRealC {n : ℕ} (g : MGL n K) :
    MGL.detNorm ((toRealC h).mgl g) = MGL.detNorm g := by
  simp only [MGL.detNorm, MonoidHom.comp_apply, ContinuousRingEquiv.det_mgl,
    MGL.uvol_eq_modulus, coe_modulus]
  change ‖toReal h _‖ ^ _ = _
  rw [(isometry_toReal h).norm_map_of_map_zero (map_zero _), h, absDegree_real]

private def mapShell : detShell 2 K ≃ₜ* detShell 2 ℝ where
  toFun x := ⟨(toRealC h).mgl x.1, (detNorm_toRealC h x.1).trans x.property⟩
  invFun y := ⟨(toRealC h).mgl.symm y.1, by
    change MGL.detNorm _ = 1
    rw [← detNorm_toRealC h, ContinuousMulEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv _ := Subtype.ext ((toRealC h).mgl.left_inv _)
  right_inv _ := Subtype.ext ((toRealC h).mgl.right_inv _)
  map_mul' _ _ := Subtype.ext (map_mul (toRealC h).mgl _ _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [MeasurableSpace K] [BorelSpace K]
  (μ : Measure (detShell 2 K)) [μ.IsHaarMeasure]

lemma discreteCoeff_estimates {m : ℕ} (hm : 2 ≤ m) :
    let f := fun g : detShell 2 K => discreteCoeff m ((toRealC h).mgl g.val)
    MemLp f 2 μ ∧ (3 ≤ m → Integrable f μ) := by
  let ν := μ.map (mapShell h)
  have hn : ν.IsHaarMeasure := by unfold ν; infer_instance
  have e : MeasurePreserving (mapShell h) μ ν := ⟨(mapShell h).continuous.measurable, rfl⟩
  let c := fun g : Discrete.Shell => discreteCoeff m g
  change MemLp (c ∘ mapShell h) 2 μ ∧ (3 ≤ m → Integrable (c ∘ mapShell h) μ)
  have h1 : MemLp c 2 ν := Discrete.Shell.memLp ν hm
  exact ⟨h1.comp_measurePreserving e, fun h3 =>
    (e.integrable_comp h1.aestronglyMeasurable).mpr (Discrete.Shell.integrable ν h3)⟩

end

lemma rep_plane (k : ℕ+) (s : ℂ) (hd : absDegree K = 1) :
    (ArchBlock.plane k s).rep K =
      (realDiscrete hd (k.val + 1)).detTwist (LocalChar.normPow K s) := by
  erw [ArchBlock.rep, dite_eq_left hd]

omit [LocalFld K] [IsArch K] in
lemma line_unitary (χ : LocalChar K) (hu : χ.IsUnitary) : (line χ).Unitary :=
  HilbRep.trivial_unitary.detTwist χ hu

omit [LocalFld K] [IsArch K] in
lemma line_irred (χ : LocalChar K) : (line χ).Irred :=
  HilbRep.trivial_irred.detTwist χ

lemma block_unitary (b : ArchBlock) (hd : b.degree = absDegree K) (hu : b.Unitary) :
    (b.rep K).Unitary := by
  cases b with
  | plane k s =>
    rw [rep_plane k s hd.symm]
    apply (realDiscrete_unitary _ _).detTwist
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_normPow]
    exact hu
  | real | complex =>
    rw [ArchBlock.rep]
    apply line_unitary
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_arch]
    exact hu

lemma block_irred (b : ArchBlock) (hd : b.degree = absDegree K) :
    (b.rep K).Irred := by
  cases b with
  | plane k s =>
    rw [rep_plane k s hd.symm]
    exact (realDiscrete_irred _ _).detTwist _
  | real | complex => rw [ArchBlock.rep]; exact line_irred _

omit [IsArch K] in
private lemma compact_one : CompactSpace (detShell 1 K) := by
  apply isCompact_iff_compactSpace.mp
  have hc := (isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace (localUnit K))).image
    (MGL.continuous_scalar (ι := Fin 1))
  apply hc.of_isClosed_subset (detShell.isClosed ..)
  intro g hg
  refine ⟨MGL.det g, (mem_localUnit ..).mpr ?_, MGL.scalar_det_fin_one _⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (absDegree_pos K).ne').mp
  rw [one_pow, ← coe_modulus, ← MGL.uvol_eq_modulus]
  exact hg

omit [IsArch K] in
lemma normPow_shell {n : ℕ} (g : detShell n K) (s : ℂ) :
    (LocalChar.normPow K s (MGL.det g.val) : ℂ) = 1 := by
  have h : uvol (MGL.det g.val) = 1 := g.property
  rw [LocalChar.coe_normPow, ← MGL.uvol_eq_modulus, h, Real.log_one]
  simp

variable [MeasurableSpace K] [BorelSpace K]

omit [IsArch K] in
private lemma line_square (χ : LocalChar K) (μ : Measure (detShell 1 K)) [μ.IsHaarMeasure] :
    ∃ e : line χ, ‖e‖ = 1 ∧
      MemLp (fun g => ⟪e, (line χ).ρ g.val e⟫_ℂ) 2 μ := by
  have := compact_one (K := K)
  refine ⟨(1 : ℂ), norm_one, Continuous.memLp_of_hasCompactSupport ?_ (.of_compactSpace _)⟩
  exact continuous_const.inner (((line χ).continuous_ρ _).comp continuous_subtype_val)

private lemma plane_square (h : absDegree K = 1) (k : ℕ+) (s : ℂ)
    (μ : Measure (detShell 2 K)) [μ.IsHaarMeasure] :
    let π := (realDiscrete h (k.val+1)).detTwist (LocalChar.normPow K s)
    ∃ e : π, ‖e‖ = 1 ∧ MemLp (fun g => ⟪e, π.ρ g.val e⟫_ℂ) 2 μ := by
  intro π
  obtain ⟨e, he, hc⟩ := realDiscrete_coeff h k.val
  refine ⟨e, he, ?_⟩
  have hf (g : detShell 2 K) : ⟪e, π.ρ g.val e⟫_ℂ =
      discreteCoeff (k.val+1) ((toRealC h).mgl g.val) := by
    unfold π
    rw [HilbRep.detTwist_ρ, normPow_shell, one_smul, hc]
  rw [funext hf]
  exact (discreteCoeff_estimates h μ (Nat.succ_le_succ k.pos)).1

/-- Existence of a square-integrable coefficient on the determinant shell. -/
lemma block_square (b : ArchBlock) (hd : b.degree = absDegree K)
    (μ : Measure (detShell b.dim K)) [μ.IsHaarMeasure] :
    ∃ e : b.rep K, ‖e‖ = 1 ∧ MemLp (fun g => ⟪e, (b.rep K).ρ g.val e⟫_ℂ) 2 μ := by
  revert μ
  cases b with
  | real | complex =>
    rw [ArchBlock.rep]
    exact line_square _
  | plane k s =>
    have h : absDegree K = 1 := hd.symm
    rw [rep_plane k s h]
    exact plane_square h k s

end OAI.NumberTheory.Langlands.ArchGL
