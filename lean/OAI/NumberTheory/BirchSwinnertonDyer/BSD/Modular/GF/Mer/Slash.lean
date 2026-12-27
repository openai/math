module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Mer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Rational
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! Weight-zero slash (precomposition, no determinant factor). -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Mer
open UpperHalfPlane Auto Topology Filter
open scoped MatrixGroups

variable (g : GQ)

private def mob (z : ℂ) : ℂ := ↑(g.real • ofComplex z)

private lemma comp_mob (f : Mer) :
    (f ∘ ofComplex) ∘ mob g = fun z ↦ f (g.real • ofComplex z) := by
  ext; simp [mob]

private lemma mob_coe (z : ℍ) : mob g z = ↑(g.real • z) := by simp [mob]

private lemma tendsto (z : ℍ) :
    Tendsto (mob g) (𝓝[≠] (z:ℂ)) (𝓝[≠] (↑(g.real • z))) := by
  rw [← mob_coe]
  exact (analyticAt_smul g.det_real_pos z).differentiableAt.hasDerivAt.tendsto_nhdsNE
    (deriv_smul_ne_zero g.det_real_pos z)

private def shifted (f : Mer) : Mer :=
  ⟨fun z ↦ f (g.real • z), fun z ↦ by
    rw [show (fun z ↦ f (g.real • z)) ∘ ofComplex = _ from (comp_mob g f).symm]
    apply MeromorphicNFAt.comp_analyticAt
    · rw [mob_coe]; exact f.nf _
    · exact analyticAt_smul g.det_real_pos z⟩

public def slash : Mer ≃ₐ[ℂ] Mer where
  toFun := shifted g
  invFun := shifted g⁻¹
  left_inv f := ext fun z ↦ by change f (g.real • ((g⁻¹).real • z)) = _; simp
  right_inv f := ext fun z ↦ by change f ((g⁻¹).real • (g.real • z)) = _; simp
  map_mul' f h := eq_of_germ I <| by
    refine Filter.EventuallyEq.trans ?_ (mul_germ ..).symm
    simpa [shifted,mob,Function.comp_def] using!
      (mul_germ f h _).comp_tendsto (tendsto g I)
  map_add' f h := eq_of_germ I <| by
    refine Filter.EventuallyEq.trans ?_ (add_germ ..).symm
    simpa [shifted,mob,Function.comp_def] using!
      (add_germ f h _).comp_tendsto (tendsto g I)
  commutes' a := ext fun z ↦ (algebraMap_apply ..).trans (algebraMap_apply a z).symm

public section

lemma slash_apply (f : Mer) (z : ℍ) : slash g f z = f (g.real • z) := by rfl

lemma slash_mul (h : GQ) (f : Mer) : slash (g*h) f = slash h (slash g f) :=
  ext fun _ ↦ by simp [slash_apply,mul_smul]

lemma slash_one (f : Mer) : slash 1 f = f := ext fun _ ↦ by simp [slash_apply]
lemma slash_symm (f : Mer) : (slash g).symm f = slash g⁻¹ f := by rfl

lemma slash_order (f : Mer) (z : ℍ) :
    (expansion z (slash g f)).orderTop = (expansion (g.real • z) f).orderTop := by
  rw [expansion_order, expansion_order]
  exact meromorphicOrderAt_comp_smul g.det_real_pos

lemma reg_slash (f : Mer) (z : ℍ) : (slash g f).Reg z ↔ f.Reg (g.real • z) := by
  rw [reg_iff, reg_iff, slash_order]

lemma Hol.slash {f : Mer} (h : f.Hol) (g) : (slash g f).Hol := fun z ↦
  (reg_slash _ _ z).mpr (h _)

lemma slash_int (γ : SL(2,ℤ)) (f : Mer) (z) :
    slash (GQ.int γ) f z = f (γ • z) := by
  rw [slash_apply,GQ.real_int]
  rfl

lemma mobius (z : ℍ) : (↑(g.real • z):ℂ) =
    (g 0 0 * (z:ℂ) + g 0 1)/(g 1 0 * (z:ℂ) + g 1 1) := by
  rw [coe_smul_of_det_pos g.det_real_pos]
  simp [num,denom]

lemma upper (b : ℚ) (z : ℍ) : (GQ.upper b).real • z = (b:ℝ) +ᵥ z := by
  apply UpperHalfPlane.ext
  simp [mobius, add_comm]

lemma diag (a d : ℚ) (h) (z : ℍ) :
    (↑((GQ.diag a d h).real • z):ℂ) = (↑a/(d:ℂ)) * z := by
  simp [mobius, div_mul_eq_mul_div]

lemma slash_upper (b : ℚ) (f : Mer) (z : ℍ) :
    slash (GQ.upper b) f z = f ((b:ℝ) +ᵥ z) := by rw [slash_apply,upper]

lemma slash_scalar (a : ℚˣ) (f : Mer) : slash (GQ.scalar a) f = f := by
  ext z
  rw [slash_apply]
  congr 1
  apply UpperHalfPlane.ext
  simp [mobius]

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.GF.Mer
