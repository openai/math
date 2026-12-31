module

public import OAI.NumberTheory.Langlands.Multiplicity

/-!
# The exponent space is the multiplicity space
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands


open scoped _root_.TensorProduct
open TimeGroup

namespace HilbRep

section

variable {G : Type*} [Group G] [TopologicalSpace G]
  (V E : HilbRep G) [FiniteDimensional ℂ E]

/-- `V ⊗ E` as Linear maps from the dual coefficient to `V`. -/
def curry : V.tensorFin E ≃ₗ[ℂ] E.flowRep.dual →ₗ[ℂ] V :=
  TensorProduct.comm ℂ V E ≪≫ₗ
    TensorProduct.congr (Module.evalEquiv ℂ E) (LinearEquiv.refl ℂ V) ≪≫ₗ
      dualTensorHomEquiv ..

lemma curry_tmul (v : V) (w : E) (f : Module.Dual ℂ E) :
    V.curry E (v ⊗ₜ[ℂ] w) f = f w • v := by
  change (dualTensorHom ℂ (Module.Dual ℂ E) V
    (TensorProduct.congr (Module.evalEquiv ℂ E) (LinearEquiv.refl ℂ V)
      (TensorProduct.comm ℂ V E (v ⊗ₜ[ℂ] w)))) f = _
  rw [TensorProduct.comm_tmul, TensorProduct.congr_tmul, dualTensorHom_apply]
  rfl

lemma curry_pull (g : G) (u) (f : E.flowRep.dual) :
    V.curry E ((V.tensorFin E).ρ g⁻¹ u) f =
      V.ρ g⁻¹ (V.curry E u (E.flowRep.dual.ρ g f)) := by
  induction u using TensorProduct.inductionOn with
  | tmul v w =>
    rw [tensorFin_tmul, curry_tmul, curry_tmul, map_smul]
    rfl
  | add x y hx hy =>
    rw [map_add,map_add,LinearMap.add_apply,hx,hy,map_add,LinearMap.add_apply,map_add]

lemma fixed_iff (g : G) (u) :
    (V.tensorFin E).ρ g⁻¹ u = u ↔ ∀ f,
      V.curry E u (E.flowRep.dual.ρ g f) = V.ρ g (V.curry E u f) := by
  rw [← (V.curry E).injective.eq_iff, LinearMap.ext_iff]
  apply forall_congr'
  intro f; rw [curry_pull]
  constructor <;> intro h
  · rw [← h, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  · rw [h, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    rfl

end

variable {K : Type*} [Group K] [TopologicalSpace K]
  (V E : HilbRep (TimeGroup K)) [FiniteDimensional ℂ E]

def subexpEquiv (s : ℂ) : V.flow.exponent s ≃ₗ[ℂ] V.subexp s :=
  Submodule.equivMapOfInjective _ V.field.subtype_injective _

lemma mem_orbifold_tensorFin (u) : u ∈ (V.tensorFin E).orbifold ↔ ∀ z,
    V.curry E u ∘ₗ E.flowRep.dual.ρ z = V.rep z ∘ₗ V.curry E u := by
  simp_rw [orbifold, mem_subexp, timeExp_apply, zero_mul, Complex.exp_zero, one_smul,
    fixed_iff, LinearMap.ext_iff, LinearMap.comp_apply, rep_apply]

def curryOrbifold :
    (V.tensorFin E).orbifold ≃ₗ[ℂ] E.flowRep.dual.ρ.IntertwiningMap V.rep where
  toFun u := ⟨V.curry E u, (V.mem_orbifold_tensorFin E u).mp u.2⟩
  invFun f := ⟨(V.curry E).symm f.toLinearMap, by
    rw [mem_orbifold_tensorFin, LinearEquiv.apply_symm_apply]
    exact f.isIntertwining'⟩
  left_inv u := Subtype.ext ((V.curry E).symm_apply_apply u)
  right_inv f := Representation.IntertwiningMap.ext ((V.curry E).apply_symm_apply f.toLinearMap)
  map_add' u v := Representation.IntertwiningMap.ext (map_add (V.curry E) u.1 v.1)
  map_smul' c u := Representation.IntertwiningMap.ext (map_smul (V.curry E) c u.1)

end HilbRep

namespace Harmonic

open HilbRep Complex

variable {K : Type*} [Group K] [TopologicalSpace K] (H : Harmonic K) (d : Fin 3)
  (B : OpenSubgroup K) (E : HilbRep (TimeGroup B)) [FiniteDimensional ℂ E] (t : ℝ)

lemma line_orbifold :
    (H.coeff d B E).subexp (weight d + I * t) =
      ((((H.base d).timeTwist (I*t)).resTime B).tensorFin E).orbifold := by
  rw [H.exponent_eq_orbifold]
  ext v
  rw [mem_orbifold, mem_orbifold]
  apply forall_congr'
  intro z
  have he : timeExp (weight d + I*t) z.1 *
      timeExp (-(weight d : ℂ)) (incl B z).1 = timeExp (I*t) (incl B z).1 := by
    change timeExp _ z.1 * timeExp _ z.1 = timeExp _ z.1
    simp only [timeExp_apply, ← exp_add]; ring_nf
  have hg : (H.grade d).ρ (incl B z) =
      timeExp (-(weight d : ℂ)) (incl B z).1 • (H.base d).ρ (incl B z) := rfl
  rw [twistCoeff_ρ, coeff_ρ, hg, TensorProduct.mapL_smul_left, smul_smul, he,
    ← TensorProduct.mapL_smul_left]
  rfl

def lineMultiplicity : (H.flow d B E).lineSpace (weight d) t ≃ₗ[ℂ]
    H.M d B E.flowRep.dual t :=
  (H.coeff d B E).subexpEquiv _ ≪≫ₗ
  LinearEquiv.ofEq _ _ (H.line_orbifold d B E t) ≪≫ₗ
  curryOrbifold (((H.base d).timeTwist (I*t)).resTime B) E

theorem lineMultiplicity_apply (v : (H.flow d B E).lineSpace (weight d) t) :
    (H.lineMultiplicity d B E t v).toLinearMap =
      (((H.base d).timeTwist (I*t)).resTime B).curry E v.1.1 := rfl

end Harmonic

end OAI.NumberTheory.Langlands
