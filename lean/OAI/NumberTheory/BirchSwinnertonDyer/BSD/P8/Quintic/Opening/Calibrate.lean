module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening.Formula
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TwistAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Value
import OAI.NumberTheory.BirchSwinnertonDyer.Independence

/-!
# The central value element
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening

open Common CategoryTheory BSDSpec.Quintic.Theta
open P6.Three89 (F1 R)

attribute [local instance] field

open BSDSpec.Abelian

private lemma all_roots {t : ℂ} (h : t ^ 5 = 1) : ∃ j, z j = t := by
  have hp : IsPrimitiveRoot ζ 5 := by
    simpa [ζ_exp] using Complex.isPrimitiveRoot_exp 5 (by decide)
  obtain ⟨i,hi,rfl⟩ := hp.eq_pow_of_pow_eq_one h
  exact ⟨i, by rw [z_val,ZMod.val_natCast_of_lt hi]⟩

private lemma central (j) :
    F1.spec.TwistOk (χ.geo (z j)) ∧
      χ.L F1.spec (z j) = if j = 0 then 0 else Quintic.c j * F1.period := by
  obtain ⟨ι⟩ := embedding
  have e : twistLine (χ.geo (z j)) = rep ι j := by
    apply MonoidHom.ext; intro g; apply LinearMap.ext; intro x
    change χ.geo (z j) g * x = (omega ^ j.val) (GalAbs.quotient ι g) * x
    rw [quotient_eq,omega_pow,χ.geo_apply,dir_z]
    change (psi j (cycMod ℚ 11 g))⁻¹ * x = _
    rw [psi_eq _ (cycMod ℚ 11 g).ne_zero,z.map_neg_eq_inv]
  apply AV.twistOk_of_center
  · rw [e]; exact openKer_pull_quotient _ ι
  rw [e]
  obtain ⟨f,h,v⟩ := value_exact ι j
  refine ⟨fun s => f (s+1),fun s _ =>
    (h.1.analyticAt _).comp (analyticAt_id.add analyticAt_const), fun s hs => ?_, by simpa⟩
  dsimp only
  rw [h.2 _ (by simp; linarith), add_sub_cancel_right]

lemma theta_exact : χ.Sound F1.spec ∧ χ.IsTheta F1.spec theta := by
  refine ⟨fun t h => ?_, by simp [theta], fun t h ne => ?_⟩
  · obtain ⟨j,rfl⟩ := all_roots h
    exact (central j).1
  obtain ⟨j,rfl⟩ := all_roots h
  have nz : j ≠ 0 := fun e => ne (e.symm ▸ z.map_zero_eq_one)
  have neP : (F1.period:ℂ) ≠ 0 := by exact_mod_cast F1.period_pos.ne'
  rw [BSDSpec.Conductor.Character.theta, (central j).2, ite_eq_right nz, AV.spec_period, dir_z, psi_inv]
  change _ = G j * _ / _
  trans 2 * Quintic.W (z j)
  · simp only [theta, map_mul, map_sub, map_add, map_pow, map_one, map_ofNat,
      Polynomial.aeval_X, Quintic.W]
    linear_combination -2 * (z j - 1)^2 * (z j^3 + 2) * z_poly nz
  · rw [Quintic.c]
    have := G_ne nz
    field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Opening
