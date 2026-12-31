module

public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs
public import OAI.NumberTheory.Langlands.AG.WPerfBasic

/-! # Continuity property of weak-perfect K -/

public section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.WK
open Space

/-- Continuity holds in the context `π`, at support `s`. -/
structure Continuous {k : Type} [CommRing k] {ι : Type} [Preorder ι]
    {X : Space k} {S : InvSystem k ι} (π : ∀ i, X ⟶ S.obj i)
    {i} (s : Set (S.obj i).Pt) : Prop where
  lift ⦃t⦄ (h : ptMap (π i) ⁻¹' s = t) (x : WK t) :
    ∃ j, ∃ e : i ≤ j, ∃ y : WK (ptMap (S.map e) ⁻¹' s), ∃ h', pull (π j) h' y = x
  kernel ⦃t⦄ (h : ptMap (π i) ⁻¹' s = t) (x : WK s)
    (h' : pull (π i) h.subset x = 0) :
    ∃ j, ∃ e : i ≤ j, pull (S.map e) Set.Subset.rfl x = 0

/-- Continuity along systems of qcqs schemes with affine transitions. -/
class ContinuityAPI (k : Type) [CommRing k] : Prop where
  continuous {ι : Type} [Preorder ι] [IsDirectedOrder ι]
    {X : Space k} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i}
    (h : S.IsAffineLimit π) ⦃i⦄ ⦃s : Set (S.obj i).Pt⦄
    (hc : IsClosed s) (hk : IsCompact sᶜ) :
    Continuous π s

end OAI.NumberTheory.Langlands.AG.WK
