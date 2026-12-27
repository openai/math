module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.GS
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Coefficient
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationTate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate

/-!
# Rank and determinant of an elliptic Tate module

Use the polarization pairing. We include application in the Betti basis.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Module

private theorem det_of_similitude {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (e : Basis (Fin 2) k V) (b : V ≃ₗ[k] (V →ₗ[k] k)) (hb : ∀ x, b x x = 0)
    (f : End k V) (c : k) (hf : ∀ x y, b (f x) (f y) = c * b x y) :
    LinearMap.det f = c := by
  have ne : b (e 0) (e 1) ≠ 0 := by
    intro h
    apply e.ne_zero 0
    apply b.injective
    refine e.ext (fun i => ?_)
    fin_cases i <;> simp [hb,h]
  have hn : b (e 1) (e 0) = -(b (e 0) (e 1)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [hb] using hb (e 0 + e 1)
  apply mul_right_cancel₀ ne
  rw [← hf, ← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  conv_rhs =>
    rw [← e.sum_repr (f (e 0)), ← e.sum_repr (f (e 1))]
  simp only [Fin.sum_univ_two]
  simp [hb, hn, LinearMap.toMatrix_apply]
  ring

variable (E : EC ℚ) (p : Nat.Primes)

theorem finrank_Tp_eq_two : finrank ℤ_[p] (E.Tp p) = 2 := by
  rw [GS.finrank_Tp, E.dim_eq_one, mul_one]

theorem finrank_Vp_eq_two : finrank ℚ_[p] (E.Vp p) = 2 := by
  rw [GS.finrank_Vp, E.dim_eq_one, mul_one]

theorem det_ρV (g : GalAbs ℚ) :
    LinearMap.det (E.ρV p g) = algebraMap ℤ_[p] ℚ_[p] (cyc ℚ p g).val := by
  obtain ⟨b,hb,hg⟩ := E.exists_symplectic p
  exact det_of_similitude (finBasisOfFinrankEq _ _ (E.finrank_Vp_eq_two p))
    b hb _ _ (hg g)

theorem det_ρT (g : GalAbs ℚ) :
    LinearMap.det (E.ρT p g) = (cyc ℚ p g).val := by
  apply IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [← LinearMap.det_baseChange]
  exact E.det_ρV p g

theorem card_cof : Fintype.card E.cof.ι = 2 := by
  obtain ⟨q⟩ := (inferInstance : Nonempty Nat.Primes)
  change Fintype.card E.cofShape = _
  rw [← finrank_fintype_fun_eq_card ℤ_[q], (E.tateCofEquiv q).finrank_eq,
    E.finrank_Tp_eq_two]

theorem exists_basis_cof :
    ∃ b : Basis E.cof.ι ℤ_[p] (E.Tp p), ∀ g,
      LinearMap.toMatrix b b (E.ρT p g) = E.cof.act p g := by
  refine ⟨(Pi.basisFun _ _).map (E.tateCofEquiv p),fun g => ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.map_apply]
  erw [← E.tateCofEquiv_act p g, Basis.map_repr]
  simp
  exact congrFun ((E.tateCofEquiv p).symm_apply_apply ((E.cof.act p g).col j)) i

theorem det_cof_act (g : GalAbs ℚ) :
    (E.cof.act p g).det = (cyc ℚ p g).val := by
  obtain ⟨b,h⟩ := E.exists_basis_cof p
  rw [← h, LinearMap.det_toMatrix, det_ρT]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
