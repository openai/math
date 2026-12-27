module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Columns on a quotient

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
open CategoryTheory Module Limits

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : Type*} [Category* C] [Preadditive C] [Linear K C] {S D J : C}
    {T : Type*} [AddCommGroup T] [Module K T]

lemma exists_quot (B : Columns K V S D)
    (q : V →ₗ[K] T) (hq : Function.Surjective q)
    (p : D ⟶ J) (j : J ⟶ D) (hj : j ≫ p = 𝟙 _)
    (hk : ∀ v, q v = 0 → B.col v ≫ p = 0)
    (hu : ∀ u : Dual K T, p ≫ j ≫ B.row (u.comp q) = B.row (u.comp q)) :
    ∃ g : Columns K T S J, ∀ v : V, B.col v ≫ p = g.col (q v) := by
  have : Module.Finite K V := by
    obtain ⟨_,_,b,_⟩ := B.span
    exact .of_basis b
  have := Module.Finite.of_surjective q hq
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hs' (v : T) : q (s v) = v := LinearMap.congr_fun hs v
  have hc (v : V) : B.col v ≫ p = B.col (s (q v)) ≫ p := by
    rw [← sub_eq_zero, ← Preadditive.sub_comp,
        ← B.colLinear_apply, ← B.colLinear_apply (s _), ← map_sub]
    exact hk _ (by rw [map_sub, hs', sub_self])
  refine ⟨⟨fun v => B.col (s v) ≫ p, fun u => j ≫ B.row (u.comp q), ?_, ?_⟩, hc⟩
  · intro v u
    rw [Category.assoc, hu, col_row, LinearMap.comp_apply, hs']
  · let b := finBasis K T
    refine ⟨_, inferInstance, b, ?_⟩
    have : Epi p := epi_of_epi_fac hj
    rw [← cancel_epi p, Preadditive.comp_sum, Category.comp_id]
    simp_rw [Category.assoc, reassoc_of% hu]
    apply B.col_ext
    intro v
    rw [Preadditive.comp_sum]
    simp only [col_row_assoc, Linear.smul_comp, Category.id_comp, LinearMap.comp_apply,
      Basis.coord_apply]
    simp_rw [← Linear.smul_comp, ← col_smul, ← map_smul s, ← Preadditive.sum_comp,
      ← col_sum, ← map_sum, b.sum_repr]
    exact (hc v).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
