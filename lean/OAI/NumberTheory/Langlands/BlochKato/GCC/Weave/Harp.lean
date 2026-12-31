module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Pin
public import OAI.LieTheory.Langlands.SubTor.RootDefs

/-!
# Normalized pinnings
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands LinearAlgebra.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)
open Complexif

variable {G : Type} [Group G] [TopologicalSpace G]
  {T : SubTor G} {C : T.Chamber}

abbrev Alg (G : Type) [Group G] [TopologicalSpace G] := Complexif (LieAlg G)

abbrev strings (C : T.Chamber) : Set T.h := C.simple

def tone (x : T.h) : Alg G := (-I) • incl x.val

theorem mem_via_tone (v : Alg G) (a : T.h) :
    v ∈ T.rootSpace a ↔ ∀ x, ⁅tone x,v⁆ = (⟪a,x⟫ : ℂ) • v := by
  rw [T.mem_rootSpace]
  refine forall_congr' fun x => ?_
  rw [tone,smul_lie]
  conv_rhs => rw [← smul_right_inj Complex.I_ne_zero]
  rw [smul_smul,mul_neg,Complex.I_mul_I,
    neg_neg,one_smul,smul_smul,mul_comm I]

set_option backward.isDefEq.respectTransparency.types false in
structure Harp (C : T.Chamber) extends Pin (strings C) T.coroot (Alg G) where
  max : T.IsMax
  h_eq (x) : h x = tone x
  f_eq (a) : f a = -conj (e a)

namespace Harp
variable (p : Harp C)

theorem e_root (a : strings C) : p.e a ∈ T.rootSpace a :=
  (mem_via_tone ..).mpr fun x => by rw [← p.h_eq,p.toPin.he]

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
