module

public import OAI.AlgebraicGeometry.Langlands.Stability.StabilityAPI
public import OAI.AlgebraicGeometry.Langlands.Stability.Leading
public import OAI.AlgebraicGeometry.Langlands.Stability.Fits
import OAI.AlgebraicGeometry.Langlands.Stability.Fraction

/-! Uniform fitting and dense span above a residue-type coordinate. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Filter Topology Leading

variable {K F : Type} [NormedField K] [NormedField F]
    [NormedAlgebra K F]
  {L : Type} [NormedField L] [IsUltrametricDist L] [NormedAlgebra K L]

lemma Leading.Round.fits [IsAlgClosed K] [NormedAlgebra F L] [IsScalarTower K F L]
    {x : F} (g : Round K x) (hd : Dense (K⟮x⟯ : Set F))
    {A : IntermediateField K L} (ha : Hits A) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ y, Fits A r (algebraMap F L y) := by
  filter_upwards [ha.fits (algebraMap F L x),eventually_tol] with r h hr
  refine Fits.of_dense hr hd ?_
  intro y hy
  apply fractional (fun z => Fits A r (algebraMap F L z)) _ _ _ _ hy
  · intro c
    rw [← IsScalarTower.algebraMap_apply]
    exact fits_mem hr.1.le (A.algebraMap_mem c)
  · intro c
    obtain ⟨z,hz,e⟩ := h
    refine ⟨z - algebraMap K L c,A.sub_mem hz (A.algebraMap_mem c),?_⟩
    rw [norm_algebraMap'] at e ⊢
    rw [map_sub, ← IsScalarTower.algebraMap_apply, sub_sub_sub_cancel_right]
    rw [g.1] at e
    exact e.trans (mul_le_mul_of_nonneg_left (g.2 c) hr.1.le)
  · intro y z hy hz
    simpa using hy.mul hr hz
  · intro y hy
    simpa using hy.inv hr

variable {k : Type} [Field k] [Algebra k L] {R : IntermediateField k L}
    (h : Represents R L) (v : SameValue K L)

include h v

omit [IsUltrametricDist L] in
lemma first_term {y : L} (hy : y ≠ 0) :
    ∃ c : K, ∃ t ∈ R, ‖y - c • t‖ < ‖y‖ := by
  obtain ⟨c,hc⟩ := v y
  have pos : 0 < ‖c‖ := hc ▸ norm_pos_iff.mpr hy
  obtain ⟨⟨t,ht⟩,e⟩ := h.2 (c⁻¹ • y) (by
    rw [norm_smul,norm_inv,hc,inv_mul_cancel₀ pos.ne'])
  change ‖c⁻¹ • y - t‖ < 1 at e
  refine ⟨c,t,ht,?_⟩
  rwa [← mul_lt_mul_iff_right₀ pos, ← norm_smul, smul_sub,
    smul_inv_smul₀ (norm_pos_iff.mp pos), mul_one,← hc] at e

lemma span_dense (hd : Dense (adjoin K (R : Set L) : Set L)) :
    Dense (Submodule.span K (R : Set L) : Set L) := by
  let S := Algebra.adjoin K (R : Set L)
  have eq := Algebra.adjoin_eq_span K (R.toSubmonoid : Set L)
  rw [Submonoid.closure_eq] at eq
  rw [← show S.toSubmodule = Submodule.span K (R : Set L) from eq]
  apply dense_subalgebra hd Algebra.subset_adjoin
  intro y _ hy
  obtain ⟨c,t,ht,e⟩ := first_term h v hy
  refine ⟨_,?_,e⟩
  rw [Algebra.smul_def,mul_inv,← map_inv₀]
  exact S.mul_mem (S.algebraMap_mem _) (Algebra.subset_adjoin (R.inv_mem ht))

lemma round_dense [IsAlgClosed K] [NormedAlgebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L]
    {x : F} (g : Round K x) (hd : Dense (K⟮x⟯ : Set F))
    (cart : Cartesian F L) :
    Dense (adjoin K (R : Set L) : Set L) := by
  let A := adjoin K (R : Set L)
  have hit : Hits A := by
    intro y hy
    obtain ⟨c,t,ht,e⟩ := first_term h v hy
    exact ⟨_,A.toSubalgebra.smul_mem (subset_adjoin _ _ ht) c,e⟩
  exact hit.dense cart (g.fits hd hit)

end OAI.AlgebraicGeometry.Langlands.Stability
