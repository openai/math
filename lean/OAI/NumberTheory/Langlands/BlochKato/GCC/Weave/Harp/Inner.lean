module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Phase
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Resonate

/-!
# Inner criterion
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open LinearAlgebra.Langlands.Complexif

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  {T : SubTor G} {C : T.Chamber}

namespace Harp
variable [RootGeometry.{0}] (p : Harp C)

open LieAlg

variable [ConnectedSpace G]

include p

theorem inner_of_fix (f : G →ₜ* G) (fix : ∀ t : T.S, f t = t) :
    ∃ z : G, ∀ g, f g = z * g * z⁻¹ := by
  have k (x : T.h) : LieAlg.map f x.val = x.val := by
    apply eq_of_exp_smul
    intro t
    rw [← map_smul,exp_map]
    change f (exp (t • x).val) = exp (t • x).val
    rw [← T.coe_exp,fix]
  obtain ⟨t,ht⟩ := p.match_torus _ k
  let S := f.toMonoidHom.eqLocus (MulAut.conj t.val).toMonoidHom
  refine ⟨t.val,fun g => ?_⟩
  change g ∈ S
  have cl : IsClosed (S : Set G) :=
    isClosed_eq f.continuous (show Continuous (fun x => t.val * x * t.val⁻¹) by fun_prop)
  have exp_mem' {x} (hx : LieAlg.map f x = Ad t.val x) (s : ℝ) : exp (s • x) ∈ S := by
    change f (exp (s • x)) = t.val * exp (s • x) * t.val⁻¹
    rw [← exp_map,← exp_Ad,map_smul,map_smul,hx]
  suffices S = ⊤ by rw [this]; trivial
  refine p.generates_group S cl ?_ (fun a => exp_mem' (ht a).1) (fun a => exp_mem' (ht a).2)
  intro x
  rw [← T.coe_exp]
  change f (T.exp x) = t.val * (T.exp x).val * t.val⁻¹
  rw [fix]
  exact congrArg Subtype.val (show T.exp x = t * T.exp x * t⁻¹ by rw [mul_comm t, mul_inv_cancel_right])

theorem inner_of_isConj (f : G →ₜ* G) (h : ∀ g, IsConj g (f g)) :
    ∃ z : G, ∀ g, f g = z * g * z⁻¹ := by
  borelize G
  obtain ⟨t,dense⟩ := T.ae_dense_zpow.exists
  obtain ⟨u,hu⟩ := isConj_iff.mp (h t.val).symm
  let k : G →ₜ* G := {
    (MulAut.conj u).toMonoidHom.comp f.toMonoidHom with
    continuous_toFun := show Continuous (fun g => u * f g * u⁻¹) by fun_prop
  }
  have eq : (fun x : T.S => k x.val) = (fun x => x.val) := by
    refine dense.equalizer (k.continuous.comp continuous_subtype_val) continuous_subtype_val ?_
    funext n
    change k (t.val ^ n) = t.val ^ n
    rw [map_zpow,show k t.val = t.val from hu]
  obtain ⟨z,hz⟩ := p.inner_of_fix k (congrFun eq)
  refine ⟨u⁻¹ * z,fun g => ?_⟩
  specialize hz g
  calc
    f g = u⁻¹ * k g * u := by change _ = _ * (u * f g * u⁻¹) * u; group
    _ = _ := by rw [hz]; group

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
