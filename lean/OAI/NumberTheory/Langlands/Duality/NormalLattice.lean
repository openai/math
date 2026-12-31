module

public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.PadicLocalField
public import Mathlib.NumberTheory.Padics.PadicIntegers
import OAI.NumberTheory.Langlands.Duality.ExponentialLattice
import Mathlib.FieldTheory.Galois.NormalBasis

/-! A local normal lattice modulo finite index. -/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Duality

open Analysis.Langlands Langlands

open Function

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [LocalFld K] [LocalFld L] [IsUltrametricDist K] [IsUltrametricDist L]

omit [IsUltrametricDist K] in
private theorem normal [NormedAlgebra K L] [IsGalois K L] (q : ℕ) [Fact q.Prime]
    [NormedAlgebra ℚ_[q] K] :
    ∃ i : ℤ × (Gal(L/K) × Fin (absDegree K) → ℤ_[q]) →+ Additive Lˣ,
      Injective i ∧ Finite ((Additive Lˣ) ⧸ i.range) ∧
      ∀ (g : Gal(L/K)) n (x : Gal(L/K) × Fin (absDegree K) → ℤ_[q]),
        ((i (n, fun t => x (g⁻¹ * t.1, t.2))).toMul : L) = g (i (n,x)).toMul := by
  rw [absDegree_eq_padic_finrank q]
  let : NormedAlgebra ℚ_[q] L := normedAlgebraOfIsometry
    ((algebraMap K L).comp (algebraMap ℚ_[q] K))
    ((isometry_algebraMap _ _).comp (isometry_algebraMap _ _))
  have : IsScalarTower ℚ_[q] K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := LocalFld.finiteDimensional K L
  have := LocalFld.finiteDimensional ℚ_[q] K
  let b := ((Module.finBasis ℚ_[q] K).smulTower (IsGalois.normalBasis K L)).reindex
    (Equiv.prodComm _ _)
  have hb (g h : Gal(L/K)) j : b (g * h, j) = g (b (h,j)) := by
    simp only [b, Module.Basis.reindex_apply, Module.Basis.smulTower_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [IsGalois.normalBasis_apply (g * h), IsGalois.normalBasis_apply h]
    exact (g.toLinearEquiv.map_smul _ _).symm
  cases nonempty_fintype Gal(L/K)
  obtain ⟨i,hi,fin,he⟩ := exponential_lattice q b.equivFun.symm
  refine ⟨i,hi,fin, fun g n x => he ((g.restrictScalars ℚ_[q]).toAlgHom) _ _ ?_ n⟩
  rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.mulLeft g).prodCongr (.refl _)) _ _ ?_
  rintro ⟨h, j⟩
  rw [AlgHom.map_smul_of_tower]
  simp [hb]

theorem normal_lattice (f : K →+* L) (hf : Isometry f) (gal : f.IsGalois)
    (q : ℕ) [Fact q.Prime] (hq : (resChar K).val = q) :
    ∃ i : ℤ × (f.Gal × Fin (absDegree K) → ℤ_[q]) →+ Additive Lˣ,
      Injective i ∧ Finite ((Additive Lˣ) ⧸ i.range) ∧
      ∀ (g : f.Gal) n (x : f.Gal × Fin (absDegree K) → ℤ_[q]),
        ((i (n, fun t => x (g⁻¹ * t.1, t.2))).toMul : L) = g (i (n,x)).toMul := by
  let := normedAlgebraOfIsometry f hf
  have : IsGalois K L := gal
  let := padicAlgebra q K (hq ▸ norm_resChar K)
  exact normal (K := K) (L := L) q
