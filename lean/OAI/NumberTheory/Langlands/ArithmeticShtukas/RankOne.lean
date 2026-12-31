module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionAPI
public import OAI.NumberTheory.Langlands.Picard
public import OAI.NumberTheory.Langlands.UCusp.SatakeLaws
import OAI.NumberTheory.Langlands.UCusp.Operations
import OAI.NumberTheory.Langlands.LocalChar.Finite
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Rank one and centering
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Analysis.Langlands Extensions

open SatakeEq GlobalLanglandsGroup _root_.Filter

open HeckeChar

section
variable {F : Type} [Field F] [NumberField F]

lemma param (s : ℂ) : (normPow F s).param = s := by
  apply cpowHom_injective
  rw [cpowHom_param]
  refine ContinuousMonoidHom.ext fun x => ?_
  change cpowHom s (IdeleClass.modulus F (IdeleClass.split F x)) = _
  rw [IdeleClass.modulus_split]

lemma value (s : ℂ) (v : FinPlace F) :
    ((normPow F s).localComponent v (uniformizer _) : ℂ) = (v.q : ℂ) ^ (-s) := by
  have hn : (v.q : ℂ) ≠ 0 := by exact_mod_cast v.q_pos.ne'
  change (normPow F s (IdeleClass.single v.toPlace (uniformizer _)) : ℂ) = _
  rw [coe_normPow, IdeleClass.modulus_single, Complex.cpow_def_of_ne_zero hn]
  change Complex.exp (s * Real.log (modulus _ ((uniformizer v.Comp) : v.Comp))) = _
  rw [coe_modulus_uniformizer, Real.log_inv,Complex.ofReal_neg,
    Complex.ofReal_log (by positivity), Complex.ofReal_natCast, mul_neg, mul_neg]
  rw [mul_comm]
  rw [FinPlace.resCard_comp]

end

variable [Satake.Law] [HasFlath]

public theorem centering : Centering := by
  intro F _ _ n _ π
  let t := π.central.param.im / n
  let τ := π.shift (-t)
  refine ⟨τ, Complex.I * t, τ.centered_iff.mpr ?_, ?_⟩
  · have : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    erw [show τ = π.shift (-t) from rfl, UCusp.shift, UCusp.param_central_twist,param]
    dsimp [t]; push_cast
    nth_rw 1 [π.central_param_eq]
    field_simp
    ring
  · have eq : τ.shift t = π := by rw [show τ = π.shift (-t) from rfl,UCusp.shift_shift,
      neg_add_cancel, UCusp.shift_zero]
    rw [← eq]
    unfold UCusp.shift
    filter_upwards [τ.eventually_satake_twist (normPow F (Complex.I * t))
      (fun x => by rw [norm_normPow]; simp)] with v hv
    rw [hv,value]
    rfl

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

public theorem rankOne [HasPicard K] [PicardFinite K] : RankOne K := by
  intro F _ _ ι π
  let χ := π.central.comp (picard K ι)
  refine ⟨fun g => χ (g 0), by simp, by fun_prop, (hasLifts_motion ..).mpr ?_⟩
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [π.eventually_spherical, π.central.eventually_unramified_finite]
    with v hv hu f hf
  have e := Set.mem_image_of_mem (picard K ι) hf
  rw [PicardFinite.image_frobs] at e
  obtain ⟨u,h1,e⟩ := e
  change ordInt (u : v.Comp) = 1 at h1
  have ep : (π.satake v).prod = χ f := by
    change _ = (π.central (picard K ι f) : ℂ)
    rw [π.satake_prod hv, ← e]
    change _ = (π.central.localComponent v u : ℂ)
    rw [hu.apply_eq u,h1,zpow_one]
  have hs : π.satake v = {↑(χ f)} := by
    obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp (π.satake_card hv)
    rw [← ep,hz,Multiset.prod_singleton]
  refine ⟨_,rfl,fun a _ g => ?_⟩
  simp [hs,Multiset.zpowerSum,mul_comm]


end OAI.NumberTheory.Langlands.ArithmeticShtukas
