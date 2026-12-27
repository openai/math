module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Lattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Impl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common P6.Star
open scoped _root_.Matrix ComplexConjugate

noncomputable def curve : EC ℚ := E 5

local notation "N₂" => padicNorm 2

-- The needed Nagell–Lutz case, by strict increase of the 2-adic norm
-- of x under doubling when that norm exceeds one. See also `OAI/NumberTheory/BirchSwinnertonDyer/BSD/P6/Star/Coupled.lean`.
private lemma rise (x y z : ℚ) (large : 1 < N₂ x)
    (eqn : y^2 = x * (x^2 - 25))
    (hz : z = (x^2 + 25)^2 / (2^2 * y^2)) :
    N₂ x < N₂ z := by
  have pow (a) : N₂ (a^2) = N₂ a ^ 2 := by rw [sq, padicNorm.mul, sq]
  have xp : 0 < N₂ x := lt_trans zero_lt_one large
  have d : N₂ 25 ≤ 1 := padicNorm.of_nat 25
  have e (b) (hb : N₂ b ≤ 1) : N₂ (x^2 + b) = N₂ x ^ 2 := by
    have h : N₂ b < N₂ (x^2) :=
      hb.trans_lt (by rw [pow]; exact one_lt_pow₀ large (by decide))
    rw [padicNorm.add_eq_max_of_ne h.ne', max_eq_left h.le, pow]
  have Y : N₂ (y^2) = N₂ x * N₂ x ^ 2 := by
    rw [eqn, padicNorm.mul, sub_eq_add_neg, e _ (by rwa [padicNorm.neg])]
  have t : N₂ 2 = 2⁻¹ := padicNorm.padicNorm_p_of_prime
  rw [hz, padicNorm.div, padicNorm.mul, Y, pow, pow, e _ d, t]
  field_simp
  norm_num

private lemma start : 1 < N₂ (1681 / 144) := by
  have a : N₂ 1681 = 1 := (padicNorm.nat_eq_one_iff 1681).mpr (by decide)
  have b : N₂ 144 < 1 := (padicNorm.nat_lt_one_iff 144).mpr (by decide)
  rw [padicNorm.div, a, one_lt_div
    (lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero (by decide)).symm)]
  exact b

theorem exists_point : ∃ x : curve.pts ℚ, addOrderOf x = 0 := by
  let P := pt 5 (-4 : ℚ) 6 (by norm_num)
  let Q := P + P
  have h : 1 < N₂ (x Q) := by
    rw [show x Q = 1681 / 144 from by
      unfold Q P
      rw [x_dup, x_pt, y_pt]
      norm_num]
    exact start
  suffices addOrderOf Q = 0 from ⟨Q,this⟩
  refine addOrderOf_eq_zero_iff.mpr fun fin => ?_
  let S := AddSubgroup.zmultiples Q
  have m : Q ∈ S := AddSubgroup.mem_zmultiples _
  obtain ⟨R,r,max⟩ := Set.exists_max_image _ (fun U => N₂ (x U))
    fin.finite_zmultiples ⟨_,m⟩
  refine (max _ (S.add_mem r r)).not_gt (rise _ (y R) _ (h.trans_le (max _ m)) ?_ ?_)
  · rw [eqnE]; ring
  · rw [x_dup, div_pow, mul_pow]; rfl

open CategoryTheory in
theorem exists_cm {F : Type} [Field F] [Algebra ℚ F] (a : F) (ha : a ^ 2 = -1) :
    let G := curve.toGS.bc (algebraMap ℚ F)
    ∃ φ : G ⟶ G, ∀ x, φ.lie x = a • x := by
  unfold curve
  dsimp only
  have e : a⁻¹ ^ 4 = 1 := by
    rw [inv_pow, show 4 = 2 * 2 from rfl, pow_mul, ha]; simp
  refine ⟨(twistIso 5 5 a⁻¹ (by rw [e, one_mul])).hom,
    fun v => (dtOver (W 5) F).injective ?_⟩
  rw [dtOver_twist, inv_inv, map_smul, smul_eq_mul]

open Module

private def b : Basis (Fin 1) ℚ curve.Lie :=
  finBasisOfFinrankEq ℚ curve.Lie (curve.finrank_lie.trans curve.dim_eq_one)

noncomputable def z : curve.LieOver ℂ ≃ₗ[ℂ] ℂ :=
  (curve.lieBasisOver ℂ b).equivFun.trans (.funUnique ..)

noncomputable def period : (curve.cofShape → ℝ) ≃ₗ[ℝ] ℂ :=
  (curve.cofBasis.ofZLatticeBasis ℝ curve.betti).equivFun.symm.trans (z.restrictScalars ℝ)

lemma period_apply (v) : period v = z (curve.per (fun i => v i)) := by
  simp only [period, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    Basis.equivFun_symm_apply, Basis.ofZLatticeBasis_apply, GS.cofBasis_apply,
    GS.per, OneMotive.per_apply, Complex.coe_smul]

lemma period_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix curve.cofShape ι ℤ) (v : ι → ℝ) :
    period (A.castInt ℝ *ᵥ v) = z (curve.per (A.castInt ℂ *ᵥ fun i => v i)) := by
  have e : (fun i => ((A.castInt ℝ *ᵥ v) i : ℂ)) = _ :=
    funext (Complex.ofRealHom.map_mulVec _ _)
  rw [OneMotive.map_castInt] at e
  rw [period_apply, e]
  rfl

lemma period_conj (v) :
    period (curve.cof.conj.castInt ℝ *ᵥ v) = conj (period v) := by
  have e := curve.emptyMotive.per_conj (fun i => v i)
  simp only [Complex.star_def, Complex.conj_ofReal] at e
  rw [period_mulVec, period_apply]
  erw [e]
  exact curve.lieBasisOver_repr_smul b _ _ default

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Impl
