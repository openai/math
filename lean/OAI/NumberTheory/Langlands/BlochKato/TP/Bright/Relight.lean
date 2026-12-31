module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Bright

/-! # Reindexing bright units -/
public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Matrix

variable {K D E : Type} [Group K] [TopologicalSpace K] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E]
    {H : HilbRep (TimeGroup K)} {U : K → Matrix D D ℂ} {m : ℕ}

lemma Bright.reindex (h : Bright H U m) (e : D ≃ E) :
    ∃ V : K → Matrix E E ℂ, Bright H V m ∧ ∀ g, (V g).trace = (U g).trace := by
  let a := reindexAlgEquiv ℂ ℂ e
  let V := a ∘ U
  have t : Lit V := by
    constructor
    · rw [show V _ = a (U _) from rfl,h.one,map_one]
    · intro g k; simp only [V,Function.comp_apply,h.mul,map_mul]
    · exact a.toLinearMap.continuous_of_finiteDimensional.comp h.continuous
    · intro g
      change a (U g)ᴴ * a (U g) = 1
      rw [← map_mul,h.unitary,map_one]
    · change Submodule.span ℂ (Set.range (a.toLinearMap ∘ U)) = ⊤
      rw [Set.range_comp, ← Submodule.map_span,h.span,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr a.surjective
  refine ⟨V,⟨t,?_⟩,fun g => e.symm.sum_comp (fun i => U g i i)⟩
  let b : EuclideanSpace ℂ E ≃ₗ[ℝ] EuclideanSpace ℂ D :=
    (((EuclideanSpace.equiv ..).toLinearEquiv.trans (LinearEquiv.piCongrLeft' ℂ _ e.symm)).trans
      (EuclideanSpace.equiv ..).toLinearEquiv.symm).restrictScalars ℝ
  obtain ⟨F,fi,fh⟩ := h.multiplicity
  let z : (EuclideanSpace ℂ D →ₗ[ℝ] H) ≃ₗ[ℝ] (EuclideanSpace ℂ E →ₗ[ℝ] H) :=
    LinearEquiv.arrowCongr b.symm (.refl ..)
  refine ⟨z.toLinearMap.comp F,z.injective.comp fi,fun c g x => ?_⟩
  suffices b ((V g.2).toEuclideanLin x) = (U g.2).toEuclideanLin (b x) from
    (congrArg (F c) this).trans (fh _ g _)
  ext i
  change (((U g.2).submatrix e.symm e.symm) *ᵥ x.ofLp) (e i) = _
  rw [submatrix_mulVec_equiv,Function.comp_apply,e.symm_apply_apply]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP
