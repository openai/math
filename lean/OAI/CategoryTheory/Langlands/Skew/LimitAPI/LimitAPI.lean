module

public import OAI.CategoryTheory.Langlands.Skew.Batch

/-!
# Existence of mixture limits for Skew
-/

@[expose] public section
noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open Depths _root_.MeasureTheory Filter
open scoped Ac Topology

class LimitAPI : Prop where
  exists_limit [Serre.Available.{0}] {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
      {M : ∀ i, J i → Model} (B : Batch M) (U : UFrame I) : Nonempty (B.Limit U)
  shift [Serre.Available.{0}] {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
      {M : ∀ i, J i → Model} {B : Batch M} {U : UFrame I} (L : B.Limit U)
      (g : ∀ i j, Shift (M i j)) :
    ∃ s : Shift L.N, ∀ (X : L.P.cat) i j, (s.F X : L.P.cat).rep i j = (g i j).F (X.rep i j)

end OAI.CategoryTheory.Langlands.Skew
