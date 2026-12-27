module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Plane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Marking
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Periods.DetProof
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Facts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
open Common Periods
open scoped Analytic

private lemma row (G : GS ℚ) [G.IsSplitSemiAV] (M : OneMotive G .one)
    (L : G.pts ℂ →+ ℝ) (hc : Continuous L)
    (hn : L (G.extend ℚ ℂ (M.point ())) ≠ 0) :
    ∃ l : Module.Dual ℂ (G.LieOver ℂ),
      ∀ i, (l (M.perCol i)).im = (M.primaryπ.hom.matrix () i : ℝ) := by
  let a := L (G.extend ℚ ℂ (M.point ()))
  let f : Module.Dual ℝ (G.LieOver ℂ) :=
    a⁻¹ • ((L.comp (G.expOver ℂ)).toRealLinearMap (hc.comp G.continuous_expOver)).toLinearMap
  refine ⟨Complex.I • f.extendRCLike, fun i => ?_⟩
  have e (x) : ((f.extendRCLike x : ℂ)).re = f x :=
    Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) ..
  rw [LinearMap.smul_apply, smul_eq_mul, Complex.I_mul_im, e,
    ← show M.perZ (Pi.single i 1) = _ from (M.perZ_single i 1).trans (one_smul ..)]
  change a⁻¹ * L ((G.expOver ℂ) _) = _
  rw [M.exp_perZ, M.points_apply, Fintype.sum_unique, ← M.mulVec_projMat,
    Matrix.mulVec_single_one, map_zsmul, map_zsmul, zsmul_eq_mul]
  change a⁻¹ * (_ * a) = _
  rw [mul_left_comm, inv_mul_cancel₀ hn, mul_one]
  rfl

private lemma rank_pos : 0 < curve.rank := by
  obtain ⟨x,hx⟩ := exists_point
  let f : ℤ →ₗ[ℤ] curve.pts ℚ := LinearMap.toSpanSingleton ℤ _ x
  have hf : Function.Injective f :=
    injective_zsmul_iff_not_isOfFinAddOrder.mpr (addOrderOf_eq_zero_iff.mp hx)
  have := AV.mordellWeil ℚ curve.toAV
  exact lt_of_lt_of_le (by simp) (LinearMap.finrank_le_finrank_of_injective hf)

private lemma height_ne (A : AV ℚ) [A.BlochSetup] (j : Fin A.rank) :
    ∃ i, A.height (algebraMap ℚ ℚ) (A.blochP j) (A.blochQ i) ≠ 0 := by
  by_contra! hn
  have := A.regulator_pos
  rw [A.regulator_eq A.isMWBasis_blochP A.isMWBasis_blochQ,
    Matrix.det_eq_zero_of_row_eq_zero j hn, abs_zero] at this
  exact lt_irrefl _ this

public theorem height_impl :
    ∃ (G : GS ℚ) (_ : G.IsSplitSemiAV) (M : OneMotive G .one)
      (l : Module.Dual ℂ (G.LieOver ℂ)),
      ∀ i, (l (M.perCol i)).im = (M.primaryπ.hom.matrix () i : ℝ) := by
  let A := curve.toAV
  let j : Fin A.rank := ⟨0,rank_pos⟩
  obtain ⟨i,h⟩ := height_ne A j
  refine ⟨A.G, inferInstance, A.mark (.inr j), row _ _ (archLog A ℂ i)
    (continuous_archLog ..) ?_⟩
  rw [archLog_mark]
  have := A.blochMult_pos
  exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
