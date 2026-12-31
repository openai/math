module

public import OAI.NumberTheory.Langlands.AG.GD.Tower.AffineLimit
public import OAI.NumberTheory.Langlands.AG.Groupoid

/-! # Continuity for groupoid WK -/

public section

namespace OAI.NumberTheory.Langlands.AG.WK
open Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]

structure TowerContinuous {X : Space k} {G : GD X} {S : InvSystem k ι}
    {π : ∀ i, X ⟶ S.obj i} (T : G.Tower π)
    {i} (s : Set (S.obj i).Pt) : Prop where
  lift ⦃t⦄ (h : ptMap (π i) ⁻¹' s = t) (x : WK t G.steps) :
    ∃ j, ∃ e : i ≤ j, ∃ y : WK (ptMap (S.map e) ⁻¹' s) (T.stage j).steps,
      ∃ h', pullG (T.proj j) h' y = x
  kernel ⦃t⦄ (h : ptMap (π i) ⁻¹' s = t) (x : WK s (T.stage i).steps)
    (h' : pullG (T.proj i) h.subset x = 0) :
    ∃ j, ∃ e : i ≤ j, pullG (T.map e) Set.Subset.rfl x = 0

variable (k) in
class TowerAPI : Prop where
  continuous {ι : Type} [Preorder ι] [IsDirectedOrder ι]
    {X : Space k} {G : GD X} {S : InvSystem k ι} {π : ∀ i, X ⟶ S.obj i} {T : G.Tower π}
    (h : T.IsAffineLimit) ⦃i⦄ ⦃s : Set (S.obj i).Pt⦄
    (hi : (T.stage i).GoodNet)
    (hc : IsClosed s)
    (hk : ∀ ⦃A⦄ (x : S.obj i A), IsCompact (point x ⁻¹' sᶜ)) :
    TowerContinuous T s

end OAI.NumberTheory.Langlands.AG.WK
