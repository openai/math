module

public import OAI.NumberTheory.Langlands.ArtinTwist
import OAI.NumberTheory.Langlands.AverageParam
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-! # Determinant and Euler product for P1 uni:hecke -/

public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open _root_.NumberField Filter WeilDegree

open _root_.Polynomial
private lemma det_roots {G : Type} [Group G] (X : FRep ℂ G) (g : G) (z : ℂ) :
    LinearMap.det (1 - z • X.ρ g) =
      ((X.roots g).map (fun a ↦ 1 - a*z)).prod := by
  obtain rfl|hz := eq_or_ne z 0
  · simp
  let := invertibleOfNonzero hz
  have e := eval₂_reverse_mul_pow (RingHom.id ℂ) z (X.euler g)
  rw [FRep.reverse_euler,FRep.natDegree_euler,invOf_eq_inv] at e
  change (X.ρ g).charpoly.eval z⁻¹ * _ = (X.euler g).eval z at e
  rw [LinearMap.eval_charpoly, Algebra.algebraMap_eq_smul_one,FRep.euler_eq,
    eval_multiset_prod, Multiset.map_map,mul_comm] at e
  rw [show (1 : Module.End ℂ X) - z • X.ρ g = z • (z⁻¹ • (1 : Module.End ℂ X) - X.ρ g) by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ hz,one_smul], LinearMap.det_smul]
  simpa [Function.comp_def,FRep.dim] using e

namespace ArtinTwistConclusion

open Langlands

variable {F : Type} [Field F] [NumberField F] {P : Param (AbsGal F)} {χ : HeckeChar F}
    (h : ArtinTwistConclusion P χ)

include h

theorem product (hχ : χ.IsUnitary) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v ↦ (artinEuler P χ).localFinite v s) ((artinEuler P χ).L s) ∧
      (artinEuler P χ).L s ≠ 0 := by
  have a := (h.laws.tempered hχ).growth
  have c := h.laws.continuation hχ
  exact ⟨c.hasProd a (by simpa), c.L_ne_zero a (by simpa)⟩

/-- The factor in this product is exactly the reciprocal determinant on the actual
inertia-fixed space, for any continuous local representation with the prescribed
twisted character. -/
theorem determinant (v : FinPlace F) (φ : LocalWeil v.Comp) (hφ : deg φ = 1)
    (X : FRep ℂ (LocalWeil v.Comp)) (hx : X.IsContinuous)
    (he : X.char = (artinLocal P χ v.toPlace).char) (s : ℂ) :
    (artinEuler P χ).localFinite v s =
      (LinearMap.det (1 - (v.q : ℂ)^(-s) • (X.fixed (inertia _)).ρ φ))⁻¹ := by
  have e : X.toParam hx = artinLocal P χ v.toPlace := Param.ext he
  rw [EulerData.localFinite_apply,h.laws.roots v φ hφ,artinInv,← e,FRep.fixed_toParam,
    FRep.roots_toParam,det_roots]

end ArtinTwistConclusion
end OAI.NumberTheory.Langlands
