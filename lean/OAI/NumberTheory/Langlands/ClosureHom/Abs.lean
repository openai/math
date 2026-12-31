module

public import OAI.NumberTheory.Langlands.GaloisDense

import OAI.NumberTheory.Langlands.LocalFieldBase
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Algebraic closures over a completion

For dense `F → K`, we characterize absolute values on `AlgClosure F` and
their stabilizers in the absolute Galois group.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ClosureHom

variable {F K : Type} [Field F] [NontriviallyNormedField K]
  [CompleteSpace K] [AlgClosure.HasVal K]

section Realize

variable {E : Type} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

private theorem realize_aux {W : Type} [NormedField W] [CompleteSpace W]
    (f : F →+* K) (hf : DenseRange f) (i : E →+* W)
    (hi : ∀ x, ‖i (algebraMap F _ x)‖ = ‖f x‖) :
    ∃ l : E →+* AlgClosure K, (∀ x, l (algebraMap F _ x) = algebraMap K _ (f x)) ∧
      ∀ x, ‖l x‖ = ‖i x‖ := by
  obtain ⟨j, hj, h⟩ := exists_extend_isometry f (i.comp (algebraMap F _)) hf hi
  let := j.toAlgebra
  have : NormSMulClass K W :=
    normSMulClass_of_norm_algebraMap (hj.norm_map_of_map_zero (map_zero j))
  let := f.toAlgebra
  let := (j.comp f).toAlgebra
  have : IsScalarTower F K W := .of_algebraMap_eq fun _ => rfl
  have hi_mem (x) : i x ∈ algebraicClosure K W := by
    let i' : E →ₐ[F] W := { i with commutes' := fun x => (h x).symm }
    exact mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := F) x).map i').tower_top (A := K)).isAlgebraic
  let t : algebraicClosure K W →ₐ[K] AlgClosure K := IsAlgClosed.lift
  refine ⟨t.toRingHom.comp (i.codRestrict _ hi_mem), fun x => ?_, fun x => ?_⟩
  · exact (congrArg t (Subtype.ext (h x).symm)).trans (t.commutes (f x))
  · exact (isometry_of_isAlgebraic t).norm_map_of_map_zero (map_zero _) _

open UniformSpace.Completion

theorem realize_abs (f : F →+* K) (hf : DenseRange f)
    (a : AbsoluteValue E ℝ)
    (ha : ∀ x, a (algebraMap F _ x) = ‖f x‖) :
    ∃ l : E →+* AlgClosure K, (∀ x, l (algebraMap F _ x) = algebraMap K _ (f x)) ∧
      ∀ x, ‖l x‖ = a x := by
  let i : E →+* a.Completion :=
    coeRingHom.comp (WithAbs.equiv a).symm.toRingHom
  have hi (x) : ‖i x‖ = a x := norm_coe ((WithAbs.equiv a).symm x)
  obtain ⟨l, hl, hl'⟩ := realize_aux f hf i (fun x => by rw [hi, ha])
  exact ⟨l, hl, fun x => (hl' x).trans (hi x)⟩

end Realize

/-- Realize an absolute value on the global algebraic closure through an
embedding into the local one. -/
theorem exists_of_absoluteValue (f : F →+* K) (hf : DenseRange f)
    (a : AbsoluteValue (AlgClosure F) ℝ)
    (ha : ∀ x, a (algebraMap F _ x) = ‖f x‖) :
    ∃ l : ClosureHom F K, l.base = f ∧ ∀ x, ‖l.bar x‖ = a x := by
  obtain ⟨l, hl, hl'⟩ := realize_abs f hf a ha
  exact ⟨⟨f, l, hl⟩, rfl, hl'⟩

section Compare

omit [CompleteSpace K] in
private theorem compare_aux (f g : ClosureHom F K)
    (hf : DenseRange f.base) (he : g.base = f.base)
    (h : ∀ x, ‖g.bar x‖ = ‖f.bar x‖)
    {W : Type} [NormedField W] [CompleteSpace W] (i : AlgClosure K →+* W)
    (hi : Isometry i) :
    ∃ τ : AbsGal K, (auto τ).comp f = g := by
  obtain ⟨j, hj, hj'⟩ := exists_extend_isometry f.bar (i.comp g.bar) (f.denseRange_bar hf)
    (fun x => (hi.norm_map_of_map_zero (map_zero _) _).trans (h x))
  let := i.toAlgebra
  let := (i.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgClosure K) W := .of_algebraMap_eq fun _ => rfl
  have hc := continuous_algebraMap K (AlgClosure K)
  have hje (y : K) : j (algebraMap K _ y) = i (algebraMap K _ y) := by
    refine hf.induction_on y (isClosed_eq (hj.continuous.comp hc) (hi.continuous.comp hc)) ?_
    intro x
    rw [← f.commutes, hj', RingHom.comp_apply, g.commutes, he, f.commutes]
  let a : AlgClosure K →ₐ[K] W := ⟨j, hje⟩
  refine ⟨a.restrictNormal' (AlgClosure K), ?_⟩
  ext x
  apply i.injective
  exact (a.restrictNormal_commutes (AlgClosure K) (f.bar x)).trans (hj' x)

omit [CompleteSpace K] in
theorem exists_post_auto (f g : ClosureHom F K)
    (hf : DenseRange f.base) (he : g.base = f.base)
    (h : ∀ x, ‖g.bar x‖ = ‖f.bar x‖) :
    ∃ τ : AbsGal K, (auto τ).comp f = g :=
  compare_aux f g hf he h UniformSpace.Completion.coeRingHom
    UniformSpace.Completion.coe_isometry

end Compare

/-- The image is the stabilizer of the induced absolute value. -/
lemma mem_range_galMap_iff_norm (f : ClosureHom F K) (hf : DenseRange f.base)
    (σ : AbsGal F) :
    σ ∈ Set.range f.galMap ↔ ∀ x, ‖f.bar (σ x)‖ = ‖f.bar x‖ := by
  constructor
  · rintro ⟨τ, rfl⟩ x
    rw [bar_galMap]
    exact (isometry_smul _ τ).norm_map_of_map_zero (smul_zero τ) _
  · intro h
    obtain ⟨τ, hτ⟩ := f.exists_post_auto (f.comp (auto σ)) hf rfl h
    rw [f.auto_comp] at hτ
    exact ⟨τ, auto_injective (f.comp_left_cancel hτ)⟩

end OAI.NumberTheory.Langlands.ClosureHom
