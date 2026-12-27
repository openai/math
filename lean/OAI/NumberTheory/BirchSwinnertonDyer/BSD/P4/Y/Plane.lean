module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CoeffGeo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Impl.PlaneImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Common
open scoped _root_.Matrix ComplexConjugate

noncomputable def curve : EC ℚ := by
  exact Impl.curve

theorem exists_point : ∃ x : curve.pts ℚ, addOrderOf x = 0 := by
  exact Impl.exists_point

open CategoryTheory in
theorem exists_cm {F : Type} [Field F] [Algebra ℚ F] (a : F) (ha : a ^ 2 = -1) :
    let G := curve.toGS.bc (algebraMap ℚ F)
    ∃ φ : G ⟶ G, ∀ x, φ.lie x = a • x := by
  exact Impl.exists_cm a ha

noncomputable abbrev letter : Primary := curve.primary

noncomputable def z : curve.LieOver ℂ ≃ₗ[ℂ] ℂ := by
  exact Impl.z

noncomputable def period : (letter.obj.ι → ℝ) ≃ₗ[ℝ] ℂ := by
  exact Impl.period

theorem period_apply (v) : period v = z (curve.per (fun i => v i)) := by
  exact Impl.period_apply _

theorem period_cast (v : letter.obj.ι → ℤ) :
    period (fun i => (v i : ℝ)) = z (curve.perZ v) := by
  rw [period_apply, GS.perZ, OneMotive.perZ_eq]
  simp only [Complex.ofReal_intCast]

lemma period_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix curve.cofShape ι ℤ) (v : ι → ℝ) :
    period (A.castInt ℝ *ᵥ v) = z (curve.per (A.castInt ℂ *ᵥ fun i => v i)) := by
  exact Impl.period_mulVec ..

theorem period_conj (v) :
    period (letter.obj.conj.castInt ℝ *ᵥ v) = conj (period v) := by
  exact Impl.period_conj _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y
