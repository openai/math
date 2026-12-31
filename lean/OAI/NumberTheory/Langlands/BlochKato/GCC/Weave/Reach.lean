module

public import OAI.LieTheory.Langlands.TorusAPI
public import OAI.NumberTheory.Langlands.CompactLieBasic
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Every element an exponential
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open LieAlg

theorem reach {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [ConnectedSpace G] [TorusTheory.{0}] : Surjective (exp (G := G)) := by
  obtain ⟨T,hT⟩ := SubTor.exists_isMax G
  intro g
  obtain ⟨t,ht⟩ := hT.exists_isConj g
  obtain ⟨x,rfl⟩ := T.exp_surjective t
  obtain ⟨u,hu⟩ := isConj_iff.mp ht.symm
  exact ⟨Ad u x.val, by rw [exp_Ad,← T.coe_exp,hu]⟩

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
