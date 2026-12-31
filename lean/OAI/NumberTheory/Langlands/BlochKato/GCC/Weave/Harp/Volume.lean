module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Harp.Generation
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Listen
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Reach
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Impulse
public import OAI.NumberTheory.Langlands.URep.UDiffBasic

/-!
# Simplicity of the ladder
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

theorem simple [ConnectedSpace G] (σ : UDual G) : (listen p σ.urep).Simple := by
  intro S st
  have inv : Invariant (ears σ.urep) S := p.generates.invariant st
  have hs (g : G) (v) (hv : v ∈ S) : σ.act g v ∈ S := by
    obtain ⟨x,rfl⟩ := reach g
    rw [σ.urep.act_exp]
    exact exp_stable (fun u hu => ears_incl σ.urep x u ▸ inv (incl x) hu) v hv
  let R : σ.rep.Subrep := ⟨S,hs⟩
  have : IsSimpleOrder σ.rep.Subrep := σ.simple
  rcases IsSimpleOrder.eq_bot_or_eq_top R with e|e
  · left
    change R.toSubmodule = _
    rw [e]
    rfl
  · right
    change R.toSubmodule = _
    rw [e]
    rfl

end Harp
end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
