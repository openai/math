module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp
public import OAI.NumberTheory.Langlands.UDiff

/-!
# Lie algebra action on a unitary representation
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

variable {G : Type} [Group G] [TopologicalSpace G]
  {T : SubTor G} {C : T.Chamber}

variable (X : URep G)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def acts : LieAlg G →ₗ⁅ℝ⁆ Module.End ℂ X.Space where
  toFun x := (X.diffAct x).toLinearMap
  map_add' a b := by rw [map_add]; rfl
  map_smul' r x := by rw [map_smul]; rfl
  map_lie' {a b} := by rw [LieHom.map_lie]; rfl

def ears : Action (Alg G) X.Space where
  toLinearMap := lift (acts X).toLinearMap
  map_lie' {a b} := by
    simp only [LinearMap.toFun_eq_coe]
    rw [lift_apply,lift_apply,lift_apply]
    rw [lie_re,lie_im,map_sub,map_add]
    simp only [LieHom.coe_toLinearMap,LieHom.map_lie]
    rw [add_lie,lie_add,lie_add,smul_lie,smul_lie,lie_smul,lie_smul,
      smul_smul,Complex.I_mul_I,neg_one_smul,smul_add]
    abel

theorem ears_incl (x : LieAlg G) (v : X.Space) : ears X (incl x) v = X.diffAct x v := by
  change lift (acts X).toLinearMap (incl x) v = _
  rw [lift_incl]
  rfl

def listen (p : Harp C) (X : URep G) : Ladder (strings C) T.coroot X.Space :=
  p.toPin.ladder (ears X)

variable (p : Harp C)

theorem hears_h (x : T.h) (v : X.Space) :
    X.diffAct x.val v = I • (listen p X).ht x v := by
  change _ = I • ears X (p.h x) v
  rw [p.h_eq,tone,map_smul,LinearMap.smul_apply,smul_smul,mul_neg,Complex.I_mul_I,
    neg_neg,one_smul,ears_incl]

theorem hears_re (a : strings C) (v : X.Space) :
    X.diffAct (p.e a).re v =
    (2⁻¹ : ℂ) • ((listen p X).up a v - (listen p X).dn a v) := by
  have eq : incl (p.e a).re = (2⁻¹ : ℂ) • (p.e a - p.f a) := by
    rw [p.f_eq]
    ext <;> simp
    module
  rw [← ears_incl,eq,map_smul,map_sub]
  rfl

theorem hears_im (a : strings C) (v : X.Space) :
    X.diffAct (p.e a).im v =
    (2⁻¹ * -I) • ((listen p X).up a v + (listen p X).dn a v) := by
  have eq : incl (p.e a).im = (2⁻¹ * -I) • (p.e a + p.f a) := by
    rw [p.f_eq]
    ext <;> simp
    module
  rw [← ears_incl,eq,map_smul,map_add]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
