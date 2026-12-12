module

import Mathlib.LinearAlgebra.Matrix.Basis
public import OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.Representation.Weight

/-!
# Rational cocharacters in rational basis

A variant of OAI.NumberTheory.Transcendence.MumfordTate.J.Cover `Cochar.exists_base` not requiring
algebraically closed field. Use rational span in each eigenspace.
The matrix-of-columns argument adapts `Groups.glCols_of_iSup`.
-/

noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Groups OAI.NumberTheory.Transcendence.MumfordTate.J Set Matrix Module

variable {n : Type} [Fintype n] [DecidableEq n]

-- Also following `Groups.exists_basis_of_iSup`.
lemma cols (S : Set (n → ℂ)) (h : ⊤ ≤ Submodule.span ℂ S) :
    ∃ g : GL n ℂ, ∀ i, g.val.col i ∈ S := by
  let b₀ := Pi.basisFun ℂ n
  let b := Basis.ofSpan h
  let e := b.indexEquiv b₀
  let c := b.reindex e
  let g : GL n ℂ :=
    ⟨b₀.toMatrix c, c.toMatrix b₀,
      by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self],
      by rw [Basis.toMatrix_mul_toMatrix, Basis.toMatrix_self]⟩
  refine ⟨g,fun i => ?_⟩
  have eq : g.val.col i = c i := by
    ext j
    change b₀.toMatrix c j i = _
    rw [Basis.toMatrix_apply, Pi.basisFun_repr]
  rw [eq,Basis.reindex_apply]
  exact Basis.ofSpan_subset h (mem_range_self _)

public lemma diagonalize (K : Type) [Field K] [Algebra K ℂ]
    (f : ℂˣ →* GL n ℂ) (hf : Regular f) (he : EquivariantOver K f) :
    ∃ μ : Cochar n K, ∀ t, f t = (μ.base ℂ).hom t := by
  let W := cocharWeight (toRep f)
  have d (i) : DefinedOver K (W i : Set (n → ℂ)) := by
    intro σ hσ v hv
    apply mem_cocharWeight.mpr
    intro t
    obtain ⟨t,rfl⟩ := twist_surjective σ t
    change (f _).val *ᵥ _ = _
    have eq : (f t).val *ᵥ v = t.val ^ i • v := mem_cocharWeight.mp hv t
    have val : (twist σ t).val ^ i = twist σ (t.val ^ i) := (map_zpow₀ σ _ _).symm
    rw [← he _ hσ,val]
    change twist σ (f t).val *ᵥ _ = _
    rw [← twist_matrix_mulVec,eq,twist_smul]
  obtain ⟨g,hg⟩ := cols {v | ∃ i, v ∈ W i ∧ IsRationalPoint K v}
    (by
      rw [← hf.coeff_toRep.iSup_cocharWeight]
      refine iSup_le fun i => ?_
      exact (d i).span_rat.ge.trans (Submodule.span_mono (fun _ hx => ⟨i,hx⟩)))
  choose w a b using hg
  have r : IsRationalPoint K g := fun σ hσ =>
    Units.ext (Matrix.ext fun i j => congrFun (b j σ hσ) i)
  obtain ⟨u,rfl⟩ := isRationalPoint_gl_iff_range.mp r
  exact ⟨⟨w,u⟩,fun t => (eq_weightedBasisHom_iff w _ _ _).mpr (fun i => by
    rw [Units.val_zpow_eq_zpow_val]
    exact mem_cocharWeight.mp (a i) t)⟩

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
